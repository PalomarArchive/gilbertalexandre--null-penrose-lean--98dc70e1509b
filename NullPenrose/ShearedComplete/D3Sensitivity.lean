module

public import NullPenrose.ShearedComplete.D3Reciprocal

/-!
# Two angular derivatives of the scaled comparison weights on compact parameter sets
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


namespace Compact

variable (θ : Voltage)

def scale (a s : ℝ) (p : Arg) := reciprocal θ a (impact p) s
def params (a s : ℝ) (p : Arg) : Triple := (a,impact p,scale θ a s p)

variable {θ} {a s : ℝ} {p : Arg}

lemma params_mem (h : Sub θ a (impact p)) (hs : 0 ≤ s) :
    params θ a s p ∈ domain θ := ⟨h,h.reciprocal_mem hs⟩

lemma smooth_scale (h : Sub θ a (impact p)) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (scale θ a s) p := by
  have hr := (h.smooth_R hs).comp p
    (show ContDiffAt ℝ 2 (fun q => (a,impact q,s)) p from
      contDiffAt_const.prodMk (smooth_impact.contDiffAt.prodMk contDiffAt_const))
  exact contDiffAt_const.div hr (h.pos hs).ne'

lemma smooth_params (h : Sub θ a (impact p)) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (params θ a s) p :=
  contDiffAt_const.prodMk (smooth_impact.contDiffAt.prodMk (smooth_scale h hs))

lemma scale_fderiv (h : Sub θ a (impact p)) (hs : 0 ≤ s) :
    fderiv ℝ (scale θ a s) p = sensitivity θ (params θ a s p) • fderiv ℝ impact p :=
  ((h.reciprocal_diff hs).comp_hasFDerivAt p
    (smooth_impact.differentiable (by norm_num) p).hasFDerivAt).fderiv


lemma scale_second (h : Sub θ a (impact p)) (hs : 0 ≤ s) (u v : Arg) :
    fderiv ℝ (fderiv ℝ (scale θ a s)) p u v =
      sensitivity θ (params θ a s p) * fderiv ℝ (fderiv ℝ impact) p u v +
      fderiv ℝ (sensitivity θ) (params θ a s p) (fderiv ℝ (params θ a s) p u) *
        fderiv ℝ impact p v := by
  have he : fderiv ℝ (scale θ a s) =ᶠ[𝓝 p] (sensitivity θ ∘ params θ a s) • fderiv ℝ impact := by
    filter_upwards [Term.subnear_fixed h] with q hq
    exact scale_fderiv hq hs
  have h₁ := (smooth_sensitivity (params_mem h hs)).differentiableAt (by norm_num)
  have h₂ := (smooth_params h hs).differentiableAt (by norm_num)
  have h₃ := (smooth_impact.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero p
  rw [he.fderiv_eq,((h₁.hasFDerivAt.comp p h₂.hasFDerivAt).smul h₃.hasFDerivAt).fderiv]
  rfl


lemma scale_jet {C : ℝ} (h : Sub θ a (impact p)) (hs : 0 ≤ s) (hc : 1 ≤ C)
    (hi : JetBound impact p C) (hd : JetBound (sensitivity θ) (params θ a s p) C) :
    JetBound (scale θ a s) p (C*C + C*(C*C)*C) := by
  have hc0 := zero_le_one.trans hc
  have hc' : C ≤ C*C := le_mul_of_one_le_right hc0 hc
  have hz : ‖fderiv ℝ (scale θ a s) p‖ ≤ C*C := by
    rw [scale_fderiv h hs,norm_smul]
    exact mul_le_mul hd.val hi.fst (norm_nonneg _) hc0
  have hp : C*C ≤ C*C + C*(C*C)*C := le_add_of_nonneg_right (by positivity)
  apply JetBound.of_apply (by positivity)
  · apply le_trans _ ((hc.trans hc').trans hp)
    rw [scale,Real.norm_eq_abs,abs_of_nonneg (h.reciprocal_mem hs).1]
    exact (h.reciprocal_mem hs).2
  · exact hz.trans hp
  intro u v hu hv
  have hv' : ‖fderiv ℝ (params θ a s) p u‖ ≤ C*C := by
    have h₁ := smooth_impact.differentiable (by norm_num) p
    have h₂ := (smooth_scale h hs).differentiableAt (by norm_num)
    have hf := (hasFDerivAt_const a p (𝕜 := ℝ)).prodMk (h₁.hasFDerivAt.prodMk h₂.hasFDerivAt)
    unfold params
    rw [hf.fderiv]
    refine max_le (by simp; positivity) <| max_le ((hi.apply hu).trans hc') ?_
    exact ((fderiv ℝ (scale θ a s) p).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hz)
  rw [scale_second h hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hd.val (hi.apply₂ hu hv) (norm_nonneg _) hc0)
    (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hd.fst hv' (norm_nonneg _) hc0)) (hi.apply hv) (norm_nonneg _) (by positivity))


variable {K : Set (ℝ × Arg)}

lemma on_params {G : Triple → ℝ} (hG : ∀ r ∈ domain θ, ContDiffAt ℝ 2 G r)
    (hk : IsCompact K) (hK : ∀ q ∈ K, Sub θ q.1 (impact q.2)) :
    ∃ C, 1 ≤ C ∧ ∀ s, 0 ≤ s → ∀ q ∈ K, JetBound G (params θ q.1 s q.2) C := by
  let f (r : (ℝ × Arg) × ℝ) : Triple := (r.1.1,impact r.1.2,r.2)
  have hf : Continuous f := continuous_fst.fst.prodMk
    ((smooth_impact.continuous.comp continuous_fst.snd).prodMk continuous_snd)
  have hc := (hk.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).image hf
  have he : ∀ r ∈ f '' (K ×ˢ Icc (0:ℝ) 1), ContDiffAt ℝ 2 G r := by
    rintro _ ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩
    exact hG _ ⟨hK _ hq,ht⟩
  obtain ⟨C,hc',hC⟩ := JetBound.on_compactAt hc he
  exact ⟨C,hc',fun s hs q hq => hC _ ⟨(q,scale θ q.1 s q.2),
    ⟨hq,(hK _ hq).reciprocal_mem hs⟩,rfl⟩⟩


lemma bounded_params (hk : IsCompact K) (hK : ∀ q ∈ K, Sub θ q.1 (impact q.2)) :
    ∃ C, 1 ≤ C ∧ ∀ s, 0 ≤ s → ∀ q ∈ K, JetBound (params θ q.1 s) q.2 C := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨B,hb,hB⟩ := JetBound.on_compact (hk.image continuous_snd) smooth_impact
  obtain ⟨D,_,hD⟩ := on_params (G := sensitivity θ) (fun _ hr => smooth_sensitivity hr) hk hK
  let C := max B (max A D)
  have hc : 1 ≤ C := hb.trans (le_max_left _ _)
  have hc' := zero_le_one.trans hc
  let M := C*C + C*(C*C)*C
  have hm : C ≤ M := (le_mul_of_one_le_right hc' hc).trans
    (le_add_of_nonneg_right (by positivity))
  refine ⟨M,hc.trans hm,fun s hs q hq => ?_⟩
  have hi := (hB q.2 ⟨q,hq,rfl⟩).mono (show B ≤ C by simp [C])
  have hd := (hD s hs q hq).mono (show D ≤ C by simp [C])
  have hh := scale_jet (hK _ hq) hs hc hi hd
  have hh' : JetBound (fun _ : Arg => q.1) q.2 M := by
    have hp := hc'.trans hm
    refine ⟨(hA q hq).trans ((show A ≤ C by simp [C]).trans hm),by simpa,?_⟩
    rw [show fderiv ℝ (fun _ : Arg => q.1) = fun _ => (0 : Arg →L[ℝ] ℝ) from
      funext fun _ => fderiv_const_apply ..,fderiv_const_apply]
    exact (norm_zero (E := Arg →L[ℝ] Arg →L[ℝ] ℝ)).trans_le hp
  exact hh'.prod ((hi.mono hm).prod hh smooth_impact.contDiffAt (smooth_scale (hK _ hq) hs))
    contDiffAt_const (smooth_impact.contDiffAt.prodMk (smooth_scale (hK _ hq) hs))


lemma bounded_weights {G : Triple → ℝ} (hG : ∀ r ∈ domain θ, ContDiffAt ℝ 2 G r)
    (hk : IsCompact K) (hK : ∀ q ∈ K, Sub θ q.1 (impact q.2)) :
    ∃ C, 1 ≤ C ∧ ∀ s, 0 ≤ s → ∀ q ∈ K,
      JetBound (G ∘ params θ q.1 s) q.2 C := by
  obtain ⟨A,ha,hA⟩ := bounded_params hk hK
  obtain ⟨B,hb,hB⟩ := on_params hG hk hK
  have ha' := zero_le_one.trans ha
  have hb' := zero_le_one.trans hb
  exact ⟨B*A+B*A*A,hb.trans ((le_mul_of_one_le_right hb' ha).trans
    (le_add_of_nonneg_right (by positivity))),fun s hs q hq =>
      (hB s hs q hq).comp (hA s hs q hq) ha hb (smooth_params (hK _ hq) hs)
        (hG _ (params_mem (hK _ hq) hs))⟩


lemma bounded_product {G : Triple → ℝ} {F : ℝ → Arg → ℝ}
    (hG : ∀ r ∈ domain θ, ContDiffAt ℝ 2 G r) (hF : Controlled F)
    (hk : IsCompact K) (hK : ∀ q ∈ K, Sub θ q.1 (impact q.2)) :
    ∃ C, 1 ≤ C ∧ ∀ s, 0 ≤ s → ∀ q ∈ K,
      JetBound (fun r => G (params θ q.1 s r) * F s r) q.2 C := by
  obtain ⟨A,ha,hA⟩ := bounded_weights hG hk hK
  obtain ⟨B,_,hB⟩ := hF.bound _ (hk.image continuous_snd)
  let C := max A B
  have hc : 1 ≤ C := ha.trans (le_max_left _ _)
  have hc' := zero_le_one.trans hc
  have hf : ContDiff ℝ 2 (fun r : ℝ × ℝ => r.1 * r.2) := by fun_prop
  obtain ⟨D,hd,hD⟩ := JetBound.on_compact (isCompact_closedBall (0:ℝ × ℝ) C) hf
  have hd' := zero_le_one.trans hd
  refine ⟨D*C+D*C*C,hd.trans ((le_mul_of_one_le_right hd' hc).trans
    (le_add_of_nonneg_right (by positivity))),fun s hs q hq => ?_⟩
  have hg := (hG _ (params_mem (hK _ hq) hs)).comp q.2 (smooth_params (hK _ hq) hs)
  have H := ((hA s hs q hq).mono (le_max_left _ B)).prod
    ((hB s hs _ ⟨q,hq,rfl⟩).mono (le_max_right A _)) hg (hF.fixed s).contDiffAt
  have hu : (G (params θ q.1 s q.2),F s q.2) ∈ Metric.closedBall (0:ℝ × ℝ) C := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact H.val
  exact (hD _ hu).comp (f := fun t => (G (params θ q.1 s t),F s t)) H hc hd (hg.prodMk (hF.fixed s).contDiffAt) hf.contDiffAt

end Compact

end RN


end

end NullPenrose.ShearedFit
