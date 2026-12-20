module

public import NullPenrose.Characteristic.PrescribedMeasure

/-!
# Recovery of all terminal measurements

Matching the prescribed data on the finite sheet suffices to recover
the mass aspect for every coefficient, including those below the
sharp threshold.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Prescription

variable {C : Chart} {ν : ℝ} (R : Prescription C ν)
  (hg : ContDiff ℝ 6 C.M.g) (ht : ContDiff ℝ 6 C.S.T)

local notation "A" => C.sky hg ht R.admissible.initial
local notation "D" => C.data R.convergence

lemma pressure (θ φ : ℝ) : (A).expansion (A).normal θ φ = C.S.rawPg R.W R.p θ φ := by
  let x := nVec θ φ
  have hx : x ∈ S2 := nVec_dot_self _ _
  have hz : (C.S.T x,x) ∈ tube C.S.T := ⟨hx,(C.S.hT x hx).le,le_rfl⟩
  rw [Sky.transverse_expansion,C.sky_pressure hg ht _ R.convergence]
  have he : (D).graphExpansion θ φ = C.S.rawPg C.M.torsion (D).p θ φ :=
    (D).graphExpansion_eq θ φ
  rw [he]
  dsimp only [ScreenMetric.rawPg]
  rw [R.matchP hz,R.matchW hz,dotProduct_comm _ (tproj _ _),
    tproj_dot_tan (tgrad_tan C.S.T x hx),dotProduct_comm _ (tgrad C.S.T x)]

lemma Z (θ φ : ℝ) : (A).Z (nVec θ φ) = C.S.rawZ R.W (nVec θ φ) := by
  let x := nVec θ φ
  have hx : x ∈ S2 := nVec_dot_self _ _
  have hz : (C.S.T x,x) ∈ tube C.S.T := ⟨hx,(C.S.hT x hx).le,le_rfl⟩
  have H := R.admissible.optical
  have hd := (C.S.collar_dominant R.convergence C.M.torsion (C.P R.convergence)
    C.torsion_C2 (C.P_C2 R.convergence) ν).mp H.dominant
  have he : (D).Z x = C.S.rawZ C.M.torsion x :=
    (H.Z_eq θ φ).symm.trans (C.S.graph_connection C.M.torsion ((D).energy ν)
      (D).p (C.torsion_C2.of_le (by norm_num)) ((D).energy_cont ν) (D).p_C2.continuous
      hd H.expansion (θ,φ))
  rw [C.sky_Z hg ht _ R.convergence hx,he]
  dsimp only [ScreenMetric.rawZ]
  rw [R.matchW hz]
  exact congrArg (fun v => v - _ + _) (Screen.proj_eq (tproj_tangent hx _))

lemma divergence_graph (θ φ : ℝ) : divS (A).Z θ φ = divS (C.S.rawZ R.W) θ φ := by
  obtain ⟨B,hB,he⟩ := C.S.extend_Z R.W R.connection
  have hZ (a b : ℝ) : (A).Z (nVec a b) = B (nVec a b) :=
    (R.Z hg ht a b).trans (he _ (nVec_dot_self a b)).eq_of_nhds.symm
  rw [divS_congr_S2 (A).Z_C1 hB hZ,divS,divS,(he _ (nVec_dot_self θ φ)).fderiv_eq (𝕜 := ℝ)]

lemma curvature (θ φ : ℝ) : (A).curvature θ φ = C.S.rawKg θ φ := by
  have hr : ContDiff ℝ 2 (fun x => Real.log ((A).R x)) :=
    ((A).R_C5.of_le (by norm_num)).log (fun x => ((A).R_pos x).ne')
  obtain ⟨r,hs,hp,he⟩ := C.S.radius_near
  have hd := hs.log (fun x => (hp x).ne')
  have hf (a b : ℝ) : Real.log ((A).R (nVec a b)) = Real.log (r (nVec a b)) :=
    congrArg Real.log ((C.sky_radius hg ht _ (nVec_dot_self a b)).trans
      (he _ (nVec_dot_self a b)).eq_of_nhds.symm)
  have hn : (fun x => Real.log (r x)) =ᶠ[𝓝 (nVec θ φ)] fun x => Real.log (C.S.R x) :=
    (he _ (nVec_dot_self θ φ)).mono (fun _ h => congrArg Real.log h)
  rw [Sky.curvature_eq,lapS_sphere hr hd hf,C.sky_radius hg ht _ (nVec_dot_self _ _),
    ScreenMetric.rawKg,lapS_near hn]

theorem aspect (τ θ φ : ℝ) :
    let x := nVec θ φ
    let Z := C.S.rawZ R.W x
    (A).aspect τ ν θ φ = C.S.rawMeasured R.W R.p ν θ φ + (τ-1/3) * C.S.R x * (Z ⬝ᵥ Z) := by
  dsimp only [Sky.aspect,Sky.flux,ScreenMetric.rawMeasured]
  rw [Sky.outgoing_expansion,R.pressure hg ht,R.Z hg ht,R.divergence_graph hg ht,
    R.curvature hg ht,C.sky_radius hg ht _ (nVec_dot_self _ _)]
  field_simp [(C.S.hR _ (nVec_dot_self θ φ)).ne']
  ring

end Prescription

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
