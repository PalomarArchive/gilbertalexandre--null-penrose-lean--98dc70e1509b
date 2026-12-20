module

public import NullPenrose.ShearedComplete.D3JointScale
public import NullPenrose.ShearedComplete.D3Probe

/-!
# Mixed differentiability of the complete normalized moments

The scale and the angular impact vary in the same Fréchet space.  The
integrable majorant controls all first and second parameter derivatives,
so the operator norm estimates also cover variations of the scale.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN

open Filter Topology MeasureTheory Set
open scoped ContDiff

open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open Function

theorem UniformJets.two {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → X → Y} {K : Set X} (hf : UniformJets f K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, 0 < t → ∀ x ∈ K, JetBound (f t) x C := by
  obtain ⟨C,hc,hC⟩ := hf.bound 2
  refine ⟨C,hc,fun t ht x hx => ⟨?_,?_,?_⟩⟩
  · simpa only [norm_iteratedFDeriv_zero] using hC 0 (by norm_num) t ht x hx
  · simpa only [norm_iteratedFDeriv_one] using hC 1 (by norm_num) t ht x hx
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hC 2 le_rfl t ht x hx

namespace InfiniteTerm

open NullPenrose.ShearedFit.RN.Compact

variable {θ : Voltage} (P : InfiniteTerm θ) {a : ℝ} {p : Arg} {K : Set (ℝ × Arg)}

private theorem joint_product (hK : IsCompact K) (hs : ∀ w ∈ K, Sub θ w.1 (impact w.2)) :
    ∃ C : ℝ, ∀ t, 0 < t → ∀ w ∈ K,
      JetBound (fun q => P.G (jointParams θ t q) * P.A t q.2) w C := by
  have ha : Controlled (fun t (w : ℝ × Arg) => P.A t w.2) :=
    P.hA.comp (Controlled.static contDiff_snd)
  obtain ⟨A,_,hA⟩ := ha.bound K hK
  obtain ⟨B,hb,hB⟩ := (jointParams_uniform hK hs).two
  obtain ⟨L,hL,hL',hm⟩ := jointParams_compact hK hs
  let H (q : Triple × ℝ) := P.G q.1 * q.2
  have hH (q : Triple × ℝ) (hq : q ∈ L ×ˢ Metric.closedBall (0:ℝ) A) :
      ContDiffAt ℝ 2 H q :=
    ((P.hG _ (hL' hq.1)).comp q contDiffAt_fst).mul contDiffAt_snd
  obtain ⟨D,hd,hD⟩ := JetBound.on_compactAt (hL.prod (isCompact_closedBall _ _)) hH
  let C := max B A
  have hc : 1 ≤ C := hb.trans (le_max_left _ _)
  refine ⟨D*C+D*C*C,fun t ht w hw => ?_⟩
  have hV : (jointParams θ t w,P.A t w.2) ∈ L ×ˢ Metric.closedBall (0:ℝ) A :=
    ⟨hm _ ht.le hw,by rw [Metric.mem_closedBall,dist_zero_right]; exact (hA _ ht.le w hw).val⟩
  have hJ := (jointParams_smooth (hs w hw) ht.le).of_le (m := 2) (by simp)
  have hU := ((hB t ht w hw).mono (le_max_left _ A)).prod
    ((hA _ ht.le w hw).mono (le_max_right B _)) hJ (ha.fixed t).contDiffAt
  exact (hD _ hV).comp (f := fun r => (jointParams θ t r,P.A t r.2))
    hU hc hd (hJ.prodMk (ha.fixed t).contDiffAt) (hH _ hV)

theorem joint_dominates (h : Sub θ a (impact p)) :
    ∃ K ∈ 𝓝 (a,p), (∀ q ∈ K, Sub θ q.1 (impact q.2)) ∧
      ∃ w : ℝ → ℝ, IntegrableOn w (Ioi 0) ∧ ∀ q ∈ K, ∀ t, 0 < t →
        JetBound (fun r : ℝ × Arg => P.dens r.1 r.2 t) q (w t) := by
  obtain ⟨δ,hδ,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Term.subnear h)
  obtain ⟨C,hC⟩ := P.joint_product (isCompact_closedBall _ _) hK
  refine ⟨_,Metric.closedBall_mem_nhds _ hδ,hK,_,Tail.decay_integrable.mul_const C,?_⟩
  intro q hq t ht
  have he : (fun r : ℝ × Arg => P.dens r.1 r.2 t) =ᶠ[𝓝 q]
      fun r => 1/(1+t)^3 * (P.G (jointParams θ t r) * P.A t r.2) := by
    filter_upwards [Term.subnear (hK hq)] with r hr
    rw [dens,P.compact hr ht.le,mul_assoc]
    rfl
  have hg := (P.hG _ (params_mem (hK hq) ht.le)).comp q
    ((jointParams_smooth (hK hq) ht.le).of_le (m := 2) (by simp))
  have hb := (hC t ht q hq).scale
    (hg.mul ((P.hA.fixed t).contDiffAt.comp q contDiffAt_snd))
    (show (0:ℝ) ≤ 1/(1+t)^3 by positivity)
  exact ⟨by rw [he.eq_of_nhds]; exact hb.val, by rw [he.fderiv_eq]; exact hb.fst,
    by rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]; exact hb.snd⟩

theorem joint_corr (h : Sub θ a (impact p)) : ContDiffAt ℝ 2 P.corr.uncurry (a,p) := by
  obtain ⟨K,hk,hK,w,hw,hB⟩ := P.joint_dominates h
  exact Tail.smooth (f := fun q : ℝ × Arg => P.dens q.1 q.2) hk
    (fun q hq _ ht => P.smooth_dens (hK _ hq) ht.le) hw hB

end InfiniteTerm

namespace Probe

variable (P : Probe) {a : ℝ} {p : Arg}

theorem joint_center (B : Residual) (h : Sub uncharged a (impact p)) :
    ContDiffAt ℝ 2 (P.center B).uncurry (a,p) :=
  ((P.baseI B).joint_corr h).add ((P.baseJ B).joint_corr h)

theorem joint_correction (Q : Shape) (h : Sub uncharged a (impact p)) :
    ContDiffAt ℝ 2 (P.correction Q).uncurry (a,p) :=
  ((P.layerI Q).smooth_corr h).add ((P.layerJ Q).smooth_corr h)

theorem joint_total (A : Layers) (h : Sub uncharged a (impact p)) :
    ContDiffAt ℝ 2 (P.total A).uncurry (a,p) := by
  refine (P.joint_center A.B h).add ?_
  exact ContDiffAt.sum (fun i _ => P.joint_correction (A.P i) h)

end Probe

end NullPenrose.ShearedFit.RN
