module

public import NullPenrose.ShearedComplete.D3Sensitivity
public import NullPenrose.ShearedComplete.D3Differentiation

/-!
# Complete normalized angular moment terms
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


/-- A smooth homogeneous amplitude on the whole ray with uniformly bounded
angular derivatives. The weight is integrable even for a nonzero constant
limit of the amplitude at infinity. -/
structure InfiniteTerm (θ : Voltage := uncharged) where
  A : ℝ → Arg → ℝ
  W : ℝ → ℝ → ℝ → ℝ
  G : Triple → ℝ
  n : ℕ
  hA : Controlled A
  hW : ∀ {a y s}, Sub θ a y → 0 ≤ s →
    ContDiffAt ℝ 2 (fun r : Triple => W r.1 r.2.1 r.2.2) (a,y,s)
  hG : ∀ r ∈ Compact.domain θ, ContDiffAt ℝ 2 G r
  degree : ∀ d p s, A s (dilate d p) = d^n * A s p
  compact : ∀ {a y s}, Sub θ a y → 0 ≤ s →
    W a y s = (1/(1+s)^3) * G (a,y,reciprocal θ a y s)
  bounded : ∃ m : ℝ, 0 ≤ m ∧ ∀ {a y}, Sub θ a y → ∃ k : ℝ → ℝ,
    IntegrableOn k (Ioi 0) ∧ (∫ s in Ioi (0:ℝ), k s) ≤ m ∧
      ∀ s, 0 ≤ s → |W a y s| * (Real.sqrt y)^n ≤ k s

namespace InfiniteTerm

variable {θ : Voltage} (P : InfiniteTerm θ) {a s : ℝ} {p q : Arg}

def dens (a : ℝ) (p : Arg) (s : ℝ) := P.W a (impact p) s * P.A s p
def corr (a : ℝ) (p : Arg) := ∫ s in Ioi (0:ℝ), P.dens a p s


lemma smooth_dens (h : Sub θ a (impact p)) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun z : (ℝ × Arg) × ℝ => P.dens z.1.1 z.1.2 z.2) ((a,p),s) := by
  have hw := (P.hW h hs).comp ((a,p),s)
    (show ContDiffAt ℝ 2 (fun z : (ℝ × Arg) × ℝ => (z.1.1,impact z.1.2,z.2)) ((a,p),s) from
      contDiffAt_fst.fst.prodMk ((smooth_impact.comp
        (contDiff_snd.comp contDiff_fst)).contDiffAt.prodMk contDiffAt_snd))
  exact hw.mul (P.hA.smooth.contDiffAt.comp _ (contDiffAt_snd.prodMk contDiffAt_fst.snd))

lemma smooth_slice (h : Sub θ a (impact p)) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (P.dens a).uncurry (p,s) := by
  have hf := (P.smooth_dens h hs).comp (p,s)
    (show ContDiffAt ℝ 2 (fun z : Arg × ℝ => ((a,z.1),z.2)) (p,s) by fun_prop)
  exact hf


lemma dominates (h : Sub θ a (impact p)) :
    ∃ K ∈ 𝓝 (a,p), (∀ q ∈ K, Sub θ q.1 (impact q.2)) ∧
      ∃ w : ℝ → ℝ, IntegrableOn w (Ioi 0) ∧ ∀ q ∈ K, ∀ t, 0 < t →
        JetBound (fun r => P.dens q.1 r t) q.2 (w t) := by
  obtain ⟨δ,hδ,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Term.subnear h)
  obtain ⟨C,_,hC⟩ := Compact.bounded_product P.hG P.hA (isCompact_closedBall _ _) hK
  refine ⟨_,Metric.closedBall_mem_nhds _ hδ,hK,_,Tail.decay_integrable.mul_const C,?_⟩
  intro q hq t ht
  have he : (fun r => P.dens q.1 r t) =ᶠ[𝓝 q.2]
      fun r => 1/(1+t)^3 * (P.G (Compact.params θ q.1 t r) * P.A t r) := by
    filter_upwards [Term.subnear_fixed (hK hq)] with r hr
    rw [dens,P.compact hr ht.le,mul_assoc]
    rfl
  have hg := (P.hG _ (Compact.params_mem (hK hq) ht.le)).comp q.2
    (Compact.smooth_params (hK hq) ht.le)
  have hb := (hC _ ht.le _ hq).scale (hg.mul (P.hA.fixed t).contDiffAt)
    (show (0:ℝ) ≤ 1/(1+t)^3 by positivity)
  exact ⟨by rw [he.eq_of_nhds]; exact hb.val, by rw [he.fderiv_eq]; exact hb.fst,
    by rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]; exact hb.snd⟩


lemma continuous_corr (h : Sub θ a (impact p)) :
    ContinuousAt P.corr.uncurry (a,p) := by
  obtain ⟨K,hk,hK,w,hw,hB⟩ := P.dominates h
  exact Tail.continuous (f := fun q : ℝ × Arg => P.dens q.1 q.2) hk
    (fun q hq _ ht => (P.smooth_dens (hK q hq) ht.le).continuousAt)
    hw (fun q hq t ht => (hB q hq t ht).val)

lemma smooth_corr (h : Sub θ a (impact p)) : ContDiffAt ℝ 2 (P.corr a) p := by
  obtain ⟨K,hk,hK,w,hw,hB⟩ := P.dominates h
  have hu : (fun q => (a,q)) ⁻¹' K ∈ 𝓝 p := (continuousAt_const.prodMk continuousAt_id) hk
  exact Tail.smooth (f := P.dens a) hu
    (fun q hq _ ht => P.smooth_slice (hK _ hq) ht.le) hw (fun q hq => hB _ hq)

lemma integrable (h : Sub θ a (impact p)) : IntegrableOn (P.dens a p) (Ioi 0) := by
  obtain ⟨K,hk,_,w,hw,hB⟩ := P.dominates h
  exact Tail.integrable (fun _ ht => (P.smooth_slice h ht.le).continuousAt) hw
    (fun t ht => (hB _ (mem_of_mem_nhds hk) t ht).val)


lemma derivative (h : Sub θ a (impact p)) (q : Arg) :
    fderiv ℝ (P.corr a) p q = ∫ t in Ioi (0:ℝ), Tail.angular (P.dens a) p t q := by
  obtain ⟨K,hk,hK,w,hw,hB⟩ := P.dominates h
  have hu : (fun q => (a,q)) ⁻¹' K ∈ 𝓝 p := (continuousAt_const.prodMk continuousAt_id) hk
  have hd := Tail.derivative (f := P.dens a) hu
    (fun r hr _ ht => (P.smooth_slice (hK _ hr) ht.le).of_le (by norm_num)) hw
    fun r hr t ht => ⟨(hB _ hr t ht).val,(hB _ hr t ht).fst⟩
  have hi := Tail.integrable (f := Tail.angular (P.dens a)) (p := p)
    (fun _ ht => (Tail.angular_smooth (n := 1) (P.smooth_slice h ht.le)).continuousAt) hw
    (fun t ht => (hB _ (mem_of_mem_nhds hk) t ht).fst)
  exact (congrArg (fun L : Arg →L[ℝ] ℝ => L q) hd.fderiv).trans
    (ContinuousLinearMap.integral_apply hi q)

lemma diff_dens (h : Sub θ a (impact p)) (hs : 0 ≤ s) (ho : p.2 ⬝ᵥ q.2 = 0) :
    Tail.angular (P.dens a) p s q =
      P.W a (impact p) s * fderiv ℝ (P.A s) p q := by
  have hw := (P.hW h hs).comp (impact p)
    (show ContDiffAt ℝ 2 (fun v => (a,v,s)) (impact p) by fun_prop)
  have hx := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp p
    (smooth_impact.differentiable (by norm_num) p).hasFDerivAt
  have hd := hx.mul ((P.hA.fixed s).differentiable (by norm_num) p).hasFDerivAt
  have he := congrArg (fun L : Arg →L[ℝ] ℝ => L q) hd.fderiv
  refine he.trans ?_
  simp [impact_angular ho]

end InfiniteTerm

end RN


end

end NullPenrose.ShearedFit
