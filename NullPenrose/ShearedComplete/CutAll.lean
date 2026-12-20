module

public import NullPenrose.ShearedComplete.CutField

/-!
# # Exclusion of critical degeneration on the full sky

The limit profile is continuous in the generator label when expressed
on the tangent plane. The same finite-time delay argument excludes a
critical impact at a limiting label, including either pole.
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


namespace Radiation.Cut

variable {A : Radiation} {S : D3Smooth} {θ : Voltage} {F : Family A S θ}


def candidate (A : Radiation) (S : D3Smooth) (θ : Voltage) (a : ℝ) (x : V3) :=
  (x,if θ.val = 0 then 0 else (a^2/θ.val) • vector A S 0 x)

lemma candidate_eq (A : Radiation) (S : D3Smooth) (θ : Voltage) (a : ℝ) (ω : Angle) :
    impact (candidate A S θ a (sky ω)) = trial A S θ a ω := by
  simp only [candidate,trial,impactValue,impact]
  split
  · simp
  rw [smul_dotProduct,dotProduct_smul,norm_identity A S ω le_rfl]
  simp only [smul_eq_mul]
  ring

lemma project_identify (ω : Angle) {v w : V3} (h : project (axes ω) v = project (axes ω) w) :
    tproj (sky ω) v = tproj (sky ω) w := by
  have F : Frame (axes ω 0) (axes ω 1) (sky ω) := axes_frame ω
  have hv (y : V3) : tproj (sky ω) y =
      (project (axes ω) y 0) • axes ω 0 + (project (axes ω) y 1) • axes ω 1 := by
    have he := F.decomp (tproj (sky ω) y)
    rw [tproj_tangent F.hxx,zero_smul,add_zero,
      tproj_dot_tan F.hux,tproj_dot_tan F.hvx] at he
    exact he
  rw [hv,hv,h]


/-- A pointwise identity forced by zero loss. The free label in the
comparison parameters is the measured bottom coframe covector. -/
structure Profile (A : Radiation) (S : D3Smooth) (θ : Voltage) (a : ℝ) : Prop where
  sub : ∀ x ∈ S2, Sub θ a (impact (candidate A S θ a x))
  wave : ∀ s ≥ 0, ∀ x ∈ S2, tproj x (A.star (s,x)) =
    (a / R θ a (impact (candidate A S θ a x)) s)^3 •
      tproj x (pull S s x (vector A S 0 x))

namespace Limit

variable (L : Limit F) (hG : ∀ᵐ ω ∂skyProb, Good F ω)

include hG

lemma subcritical (ω : Angle) : Sub θ L.a (trial A S θ L.a ω) := by
  obtain ⟨w,hw,hx⟩ := sky_sequence hG ω
  have ht := trial_tends A S ω hx F.h.smooth θ L.a
  have hs (n) := (L.profile _ (hw n)).1
  have hy := ge_of_tendsto ht (Eventually.of_forall (fun n => (hs n).hy))
  refine ⟨L.ha,hy,?_⟩
  by_contra! hc
  have ha := L.ha
  have hv : 0 < ‖field A S ω 0‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hn : 0 < limit2 θ L.a := div_pos (pow_pos L.ha _) (peak_pos θ)
    simp [trial,hz,impactValue] at hc
    linarith
  apply no_floor F.h ω (show 0 < (1/8:ℝ)^3 * ‖field A S ω 0‖ by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hu
  have ht' : 0 ≤ t := le_of_lt hu
  have hb := trapped ht' ha tendsto_const_nhds ht.sqrt
    (fun n => by rw [Real.sq_sqrt (hs n).hy]; exact hs n)
    (by rw [Real.sq_sqrt hy]; exact hc)
  have h₀ := (field_norm_tends A S ω hx F.h.smooth le_rfl).const_mul ((1/8:ℝ)^3)
  have h₁ := field_norm_tends A S ω hx F.h.smooth ht'
  refine le_of_tendsto_of_tendsto h₀ h₁ ?_
  filter_upwards [hb] with n hn
  rw [Real.sq_sqrt (hs n).hy] at hn
  have hr := (hs n).pos ht'
  have hl : 1/8 ≤ L.a/R θ L.a (trial A S θ L.a (w n)) t := by
    rw [le_div_iff₀ hr]
    linarith
  rw [(L.profile _ (hw n)).2 t ht',norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl _) (norm_nonneg _)


lemma vector_formula (ω : Angle) (s : ℝ) (hs : 0 ≤ s) :
    vector A S s (sky ω) =
      ((L.a/R θ L.a (trial A S θ L.a ω) s)^3 : ℝ) • vector A S 0 (sky ω) := by
  obtain ⟨w,hw,hx⟩ := sky_sequence hG ω
  have ht := trial_tends A S ω hx F.h.smooth θ L.a
  have h (t : ℝ) (hu : 0 ≤ t) :=
    (vector_smooth A S (show sky ω ∈ S2 from nVec_dot_self _ _)
      hu F.h.smooth).continuousAt.tendsto.comp hx
  have hr := ((L.subcritical hG ω).smooth_R hs).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds (tendsto_const_nhds (x := s))))
  have hp := (tendsto_const_nhds (x := L.a)).div hr ((L.subcritical hG ω).pos hs).ne'
  refine tendsto_nhds_unique (h s hs) (((hp.pow 3).smul (h 0 le_rfl)).congr ?_)
  intro n
  simp only [Function.comp_apply,Pi.div_apply]
  rw [decomposition A S (w n) hs,(L.profile _ (hw n)).2 s hs,
    decomposition A S (w n) le_rfl]
  simp only [Complex.smul_im,Complex.smul_re,smul_eq_mul]
  module


lemma measured_profile : Profile A S θ L.a where
  sub x hx := by
    obtain ⟨u,v,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    rw [show nVec u v = sky (u,v) from rfl,candidate_eq]
    exact L.subcritical hG _
  wave s hs x hx := by
    obtain ⟨u,v,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    rw [show nVec u v = sky (u,v) from rfl,candidate_eq,
      ← project_identify (u,v) (project_pull A S (u,v) hs),
      L.vector_formula hG (u,v) s hs,map_smul]
    rw [← tangentMap_apply,← tangentMap_apply,map_smul]

end Limit


theorem profile_of_sharp (h : A.FluxData S) (hl : S.toComplete.Laws)
    (hp : S.toComplete.InitialPressure) (he : Sharp A S θ) :
    ∃ a, Profile A S θ a := by
  obtain ⟨F⟩ := Family.exists_family h θ
  obtain ⟨L⟩ := F.limit hl hp he
  exact ⟨L.a,L.measured_profile (F.defect_zero hl hp he)⟩

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
