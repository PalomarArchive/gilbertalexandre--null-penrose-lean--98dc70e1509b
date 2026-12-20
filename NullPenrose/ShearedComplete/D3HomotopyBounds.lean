module

public import NullPenrose.ShearedComplete.D3HomotopyFit

/-!
# An impact bound uniform along the actual fitting homotopy

We place a cutoff strictly above the maximum impact of a given
continuous fixed field.  This leaves both equations and the fixed point
unchanged. The interior Bochner estimate is independent of the cutoff.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set
open scoped ContDiff


open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open NullPenrose.SphereGreenOperator NullPenrose.Matrix2x2
open Function

noncomputable section

set_option maxHeartbeats 600000


variable (S : SkyInput)

/-- Both normalized corrections for the homotopy from the round field.
The initial anisotropy is included in the trace component. -/
structure Centered where
  M : ℝ
  pos : 0 ≤ M
  F : Kernel uncharged (mean S.u) M
  G : Kernel uncharged (mean S.u) M
  trace : ∀ a p, p.1 ∈ S2 → F.Q a p = S.u p.1 - mean S.u + Probe.trace.total S.atlas a p
  curl : ∀ a p, p.1 ∈ S2 → G.Q a p = Probe.twist.total S.atlas a p

theorem mean_positive : 0 < mean S.u := mean_pos S.delay.continuous S.upos

theorem exists_centered : Nonempty (Centered S) := by
  obtain ⟨m,hm,F,G,hf,hg⟩ := Probe.both_admit S.atlas (mean_positive S)
  obtain ⟨U,V,hu,hv⟩ := exists_C2_bounds S.delay
  let N := max (U + |mean S.u|) V
  have hN : 0 ≤ N :=
    le_trans ((norm_nonneg _).trans (hv _ north_mem_S2)) (le_max_right _ _)
  let K : Kernel uncharged (mean S.u) N := {
    Q := fun _ p => S.u p.1 - mean S.u
    continuous := fun _ _ _ =>
      (S.delay.continuous.comp continuous_snd.fst).continuousAt.sub continuousAt_const
    smooth := fun _ _ _ =>
      (S.delay.comp contDiff_fst).contDiffAt.sub contDiffAt_const
    size := fun _ p _ _ hp =>
      (abs_sub _ _).trans ((add_le_add_left (hu _ hp) _).trans (le_max_left _ _))
    angular := by
      intro a p _ _ hp q _ hq _
      have hd := S.delay.differentiable (by norm_num) p.1
      change |fderiv ℝ (fun y => (S.u ∘ Prod.fst) y - mean S.u) p q| ≤ N
      rw [fderiv_sub_const, fderiv_comp _ hd differentiableAt_fst, fderiv_fst]
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ S.u p.1).le_opNorm q.1).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hq).trans
          ((hv _ hp).trans (le_max_right _ _)))
  }
  refine ⟨⟨N+m,add_nonneg hN hm,K.add F,G.enlarge (le_add_of_nonneg_left hN),?_,?_⟩⟩
  · intro a p _
    simp only [Kernel.add,K,hf]
  intro a p _
  simp only [Kernel.enlarge,hg]

variable {S} {t : ℝ} {z : State} {m : ℝ}

def round (S : SkyInput) : V3 → ℝ := fun _ => mean S.u

theorem mean_round : mean (round S) = mean S.u := avg_const _

def scaleKernel (S : SkyInput) (F : Kernel uncharged (mean S.u) m) (ht : 0 ≤ t) :
    Kernel uncharged (mean (round S)) (t * m) where
  Q a p := t * F.Q a p
  continuous a p h := continuousAt_const.mul (F.continuous a p h)
  smooth a p h := contDiffAt_const.mul (F.smooth a p h)
  size a p ha h hx := by
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (F.size a p (mean_round ▸ ha) h hx) ht
  angular a p ha h hx q ho hq hv := by
    rw [fderiv_const_mul ((F.smooth a p h).differentiableAt (by norm_num)),
      smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (F.angular a p (mean_round ▸ ha) h hx q ho hq hv) ht

theorem lower_scale (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    mean S.u ≤ z.1 := by
  rw [← scale_of_fixed S t hf]
  apply avg_le_of_le
  intro x
  rw [intercept,(delay uncharged).field.eq _ hz]
  exact (hz x).c_le

structure Above (W : Window uncharged (round S)) (z : State) : Prop where
  scale : z.1 ∈ Icc (mean (round S)) W.A
  threshold : ∀ x, impact (Window.arg z x) / z.1^2 ≤ W.cap.m

theorem exists_above (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    ∃ W : Window uncharged (round S), Above W z := by
  have ha : Continuous (Window.arg z) :=
    Window.arg_cont.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun x => impact (Window.arg z x) / z.1^2) :=
    (smooth_impact.continuous.comp ha).div_const _
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  obtain ⟨m,hm,hm'⟩ := exists_between (hz x).ratio_lt
  obtain ⟨M,hM,hM'⟩ := exists_between hm'
  have hl : mean (round S) ≤ z.1 := mean_round.symm ▸ lower_scale hz hf
  exact ⟨⟨⟨m,M,(hz x).ratio_nonneg.trans_lt hm,hM,hM'⟩,z.1+1,
    lt_add_of_le_of_pos hl one_pos,contDiff_const,fun _ _ => mean_positive S⟩,
    ⟨⟨hl,le_add_of_nonneg_right zero_le_one⟩,fun y => (hx (mem_univ y)).trans hm.le⟩⟩

namespace Above

variable {W : Window uncharged (round S)} (h : Above W z)
include h

theorem a : W.a z = z.1 := W.valid h.scale

theorem damp (x : Sph) : W.cap.damp z.1 (Window.arg z x) = Window.arg z x :=
  W.cap.damp_low (h.threshold x)

theorem time (hz : z ∈ admissible uncharged) : W.time z = intercept z := by
  ext x
  rw [Window.time_apply,h.a,Cap.intercept,h.damp,intercept,(delay uncharged).field.eq _ hz]

theorem inv (hz : z ∈ admissible uncharged) : W.inv z = invLength z := by
  ext x
  rw [Window.inv_apply,h.a,Cap.inverse,h.damp,invLength,(inverse uncharged).field.eq _ hz]

variable (K : Centered S) (ht : 0 ≤ t)

theorem re (hz : z ∈ admissible uncharged) :
    W.start - W.time z + W.values (scaleKernel S K.F ht) z = realPart S t z := by
  ext x
  rw [h.time hz,ContinuousMap.add_apply,ContinuousMap.sub_apply,Window.values_apply,h.a,
    Kernel.capped,h.damp]
  simp only [scaleKernel,K.trace z.1 (Window.arg z x) (pt_dot_self x),Window.start_apply,round]
  simp only [realPart,interpolant,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    term,(normalized Probe.trace S.atlas).field.eq _ hz]
  change mean S.u - intercept z x +
    t * (initial S x - mean S.u + Probe.trace.total S.atlas z.1 (Window.arg z x)) = _
  ring

theorem im (hz : z ∈ admissible uncharged) :
    W.values (scaleKernel S K.G ht) z = imagPart S t z := by
  ext x
  rw [Window.values_apply,h.a,Kernel.capped,h.damp]
  simp only [scaleKernel,K.curl z.1 (Window.arg z x) (pt_dot_self x)]
  rw [imagPart,ContinuousMap.smul_apply,smul_eq_mul,term,
    (normalized Probe.twist S.atlas).field.eq _ hz]

theorem shift_re (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    W.shift (scaleKernel S K.F ht) z = (shift S t z).re := by
  change _ = offset z (realPart S t z)
  rw [Window.shift,offset,← h.re K ht hz,avg_add,avg_sub,Window.start_mean,
    h.time hz,scale_of_fixed S t hf,mean_round,sub_self,zero_add,h.inv hz]

theorem shift_im (hz : z ∈ admissible uncharged) :
    W.shift (scaleKernel S K.G ht) z = (shift S t z).im := by
  change _ = offset z (imagPart S t z)
  rw [Window.shift,offset,h.im K ht hz,h.inv hz]

theorem sources (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    W.sources (scaleKernel S K.F ht) (scaleKernel S K.G ht) z = source S t z := by
  have hc : W.centered z = W.time z - W.start := by
    rw [Window.centered,h.time hz,scale_of_fixed S t hf,mean_round,sub_self]
    exact sub_zero _
  simp only [Window.sources,hc,Window.balance,h.shift_re K ht hz hf,h.shift_im K ht hz,
    h.inv hz,h.im K ht hz,source,balance,shift]
  rw [← h.re K ht hz]
  congr 2
  abel

theorem fixed (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    W.update (scaleKernel S K.F ht) (scaleKernel S K.G ht) z = z := by
  rw [Window.update,h.a,h.time hz,scale_of_fixed S t hf,mean_round,sub_add_cancel,
    W.valid h.scale,h.sources K ht hz hf]
  have hh := congrArg Prod.snd hf
  exact Prod.ext rfl hh


end Above
namespace Centered

variable (K : Centered S)

/-- At a maximum of the impact the Bochner estimate bounds both
the impact and the divergence.  It also bounds the delay from above. -/
theorem maximum (ht : 0 ≤ t) (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    ∃ x : Sph, (∀ y : Sph, impact (Window.arg z y) ≤ impact (Window.arg z x)) ∧
      Real.sqrt (impact (Window.arg z x)) ≤ 24 * (t*K.M) ∧
      |(source S t z).1 x| ≤ 24 * (t*K.M) ∧
      -(26 * (t*K.M)) ≤ intercept z x := by
  obtain ⟨W,h⟩ := exists_above hz hf
  let F := scaleKernel S K.F ht
  let G := scaleKernel S K.G ht
  have hu : ∀ x ∈ S2, ‖fderiv ℝ (round S) x‖ ≤ 0 := by
    change ∀ x ∈ S2, ‖fderiv ℝ (fun _ : V3 => mean S.u) x‖ ≤ 0
    simp
  obtain ⟨x,hm,hd,hb⟩ := W.maximum F G z hu (h.fixed K ht hz hf)
  have hc := W.correction_max F z (mul_nonneg ht K.pos) hm
  have hm' : W.sources F G z = source S t z := h.sources K ht hz hf
  refine ⟨x,hm,by linarith,by rw [← hm']; linarith,?_⟩
  rw [← W.div_eq F G z,Window.divSource,← Window.time_apply,h.time hz,
    scale_of_fixed S t hf,mean_round,round] at hb
  linarith [(abs_le.mp hb).1,(abs_le.mp hc).2,mean_positive S,mul_nonneg ht K.pos]

end Centered

end

end NullPenrose.ShearedFit.RN.BanachFit
