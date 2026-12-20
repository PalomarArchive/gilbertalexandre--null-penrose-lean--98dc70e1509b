module

public import NullPenrose.Restart.PulseScreen
public import NullPenrose.ShearedComplete.MetricDivergence

/-!
# Curvature and inverse-metric flux computed in the actual screen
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Amplitude

variable (C : Amplitude) {δ T : ℝ} (hδ : 0 < δ) (hT : 2*δ ≤ T)

theorem screen_root_jet {s : ℝ} (hs : s ∈ Icc 0 T) (η : Angle) (i : Fin 2) :
    angularJet (C.screen hδ hT).root η s i =
      (dx C.r (δ,(sky η) 2) (s/δ) * axes η i 2) • (1:M2) := by
  have hj := Angular.congr_cap (T := fun _ => s+1) («ω» := η)
    ((C.screen hδ hT).root_C4.of_le (by norm_num))
    ((tensor_smooth C.r_smooth δ 1).of_le (by norm_num))
    continuous_const (s := s) (fun q _ => by
      rw [C.screen_root hδ hT hs,tensor_block,one_mul]) (lt_add_one s)
  rw [hj,tensor_jet C.r_smooth,one_mul]

theorem screen_column {s : ℝ} (hs : s ∈ Icc 0 T) (η : Angle) :
    Momentum.L (angularJet (C.screen hδ hT).root η s) =
      dx C.r (δ,(sky η) 2) (s/δ) • project (axes η) (tproj (sky η) axis) := by
  erw [project_tangent (axes_frame η)]
  ext i
  fin_cases i <;> simp [Momentum.L,C.screen_root_jet hδ hT hs,project,axis_dot]

theorem screen_spin {s : ℝ} (hs : s ∈ Icc 0 T) (η : Angle) :
    (C.screen hδ hT).rootFlux (s,sky η) = meridianField C.conformal δ (s,sky η) := by
  let S := C.screen hδ hT
  have hv : S.volume (s,sky η) = C.area (δ,(sky η) 2) (s/δ) :=
    (S.rawVolume_eq η hs).symm.trans (C.screen_volume hδ hT s η)
  have hp := C.r_pos (δ,(sky η) 2) (s/δ)
  change S.rootFlux (s,nVec η.1 η.2) = _
  refine Angular.project_ext (axes_frame η) (Screen.flux_tan (nVec_dot_self _ _) _ _ _)
    (Pulse.meridian_tangent _ _ _ (nVec_dot_self _ _)) ?_
  rw [ScreenMetric.rootFlux,Angular.project_flux S.rootAdj_C2 η s,S.root_jet,
    S.rootAdj_block]
  change (1 / S.volume (s,sky η)) •
    (adj (skyBlock (C.screen hδ hT).root η s) *ᵥ
      Momentum.L (angularJet (C.screen hδ hT).root η s)) = _
  rw [hv,C.screen_root hδ hT hs,adj_scalar,C.screen_column hδ hT hs,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,smul_smul,meridianField,
    project_smul,atSheet,conformal,area]
  congr 1
  field_simp

theorem screen_gauss {s : ℝ} (hs : s ∈ Icc 0 T) (θ φ : ℝ) :
    (C.screen hδ hT).intrinsicGauss s θ φ =
      (1-divergence C.conformal (δ,cos θ) (s/δ)) / C.area (δ,cos θ) (s/δ) := by
  let S := C.screen hδ hT
  have hh := S.rawFlux_near (z := (s,nVec θ φ)) ⟨nVec_dot_self _ _,hs⟩
  have he : jdiv S.rawFlux s θ φ = jdiv S.rootFlux s θ φ := by
    rw [jdiv,jdiv,hh.fderiv_eq]
  have hc : ContDiff ℝ 1 (meridianField C.conformal δ) :=
    (Pulse.meridian_smooth C.conformal_smooth δ).of_le (by norm_num)
  have hd : jdiv S.rootFlux s θ φ = jdiv (meridianField C.conformal δ) s θ φ := by
    rw [jdiv_slice S.rootFlux_C1,jdiv_slice hc]
    exact divS_congr_S2 (contDiff_slice S.rootFlux_C1 s) (contDiff_slice hc s)
      (fun u v => C.screen_spin hδ hT hs (u,v)) θ φ
  have hv : S.rawVolume (s,nVec θ φ) = C.area (δ,cos θ) (s/δ) :=
    C.screen_volume hδ hT s (θ,φ)
  rw [ScreenMetric.intrinsicGauss,he,hd,meridian_div C.conformal_smooth,hv]


theorem screen_flux (W : Base → V3) (η : Angle) (s : ℝ)
    (hw : W (s,sky η) ⬝ᵥ sky η = 0) :
    (C.screen hδ hT).rawJ W (s,sky η) = W (s,sky η) := by
  have hp := C.area_pos (δ,(sky η) 2) (s/δ)
  refine Angular.project_ext (axes_frame η) ?_ hw ?_
  · erw [ScreenMetric.rawJ,smul_dotProduct,adj_tangent (nVec_dot_self _ _),smul_zero]
  erw [ScreenMetric.rawJ,project_smul,adj_project (axes_frame η)]
  change (1/(C.screen hδ hT).rawVolume (s,sky η)) •
    (adj (skyBlock (C.screen hδ hT).q η s) *ᵥ project (axes η) (W (s,sky η))) = _
  rw [C.screen_volume,C.screen_block,adj_scalar,Matrix.smul_mulVec,
    Matrix.one_mulVec,smul_smul,one_div,inv_mul_cancel₀ hp.ne',one_smul]

theorem screen_divergence {W : Base → V3} (hW : ContDiff ℝ 1 W)
    (hw : ∀ s (x : V3), x ∈ S2 → W (s,x) ⬝ᵥ x = 0)
    {s : ℝ} (hs : s ∈ Icc 0 T) (θ φ : ℝ) :
    jdiv ((C.screen hδ hT).rawJ W) s θ φ = jdiv W s θ φ := by
  let S := C.screen hδ hT
  obtain ⟨A,hA,hnear⟩ := S.extend_flux W hW
  have hh : jdiv A s θ φ = jdiv (S.rawJ W) s θ φ := by
    rw [jdiv,jdiv,(hnear (s,nVec θ φ) ⟨nVec_dot_self _ _,hs⟩).fderiv_eq (𝕜 := ℝ)]
  rw [← hh,jdiv_slice hA,jdiv_slice hW]
  apply divS_congr_S2 (contDiff_slice hA s) (contDiff_slice hW s)
  intro u v
  exact (hnear (s,nVec u v) ⟨nVec_dot_self _ _,hs⟩).eq_of_nhds.trans
    (C.screen_flux hδ hT W (u,v) s (hw s _ (nVec_dot_self _ _)))

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
