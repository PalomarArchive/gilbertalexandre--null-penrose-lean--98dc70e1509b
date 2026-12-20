module

public import NullPenrose.ShearedComplete.BandLens

/-!
# Optical quantities in coordinates based on the terminal cut

In the affine chart with terminal level v = V, the cut at s has
v = V + s − T(x). Denote its fixed-level gradient by b. Its incoming
normal is N + b + |b|² L/2. The connection and trace formulas below use
this change of null frame, with the Laplacian taken at fixed v.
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open ZonalCaps

namespace Resolution


namespace Band

variable {ν : ℝ} (B : Band ν)

def slope (x : V3) := -tgrad B.S.T x

def raised (z : Base) := (1 / B.S.rawVolume z) • B.S.rawJ (fun y => B.slope y.2) z

def levelFlux (w : RN.Angle) (s : ℝ) (y : V3) :=
  B.S.rawJ (fun z => B.slope z.2) (s - B.S.T (RN.sky w) + B.S.T y,y)

/-- Pairing with the normal connection of the v-constant cuts. -/
def torsion (z : Base) (v : V3) :=
  B.W z ⬝ᵥ v + radial B.S.q z (B.raised z) ⬝ᵥ v / 2

/-- Trace of the incoming second fundamental form on a v-constant cut. -/
def trace (w : RN.Angle) (s : ℝ) :=
  let z := (s,RN.sky w)
  B.p z - divS (B.levelFlux w s) w.1 w.2 / B.S.rawVolume z -
    Matrix.trace (B.S.B w s) / 2 * (B.slope z.2 ⬝ᵥ B.raised z) -
    2 * (B.W z ⬝ᵥ B.raised z)

end Band

namespace Lens

variable (A : Lens)

lemma band_slope (x : V3) : A.band.slope x = tgrad A.u x := by
  change -tgrad A.S.T x = _
  rw [A.slope,neg_neg]

lemma weighted_identity (r : ℝ) (hr : 0 < r) (x : V3) (hx : x ∈ S2) (v : V3)
    (hv : v ⬝ᵥ x = 0) :
    (1 / r^2) • adjugate x (r^2 • ContinuousLinearMap.id ℝ V3) v = v := by
  have ht : Screen.tr x (r^2 • ContinuousLinearMap.id ℝ V3) = 2*r^2 := by
    simp [Screen.tr,smul_dotProduct,show x ⬝ᵥ x = 1 from hx]
    ring
  rw [Tensor.adjugate,ht,tangentPart_apply,show tproj x v = v by simp [tproj,hv]]
  have he : ((2*r^2) • ContinuousLinearMap.id ℝ V3 - r^2 • ContinuousLinearMap.id ℝ V3) v =
      r^2 • v := by simp; module
  rw [he,tproj,smul_dotProduct,hv,smul_zero,zero_smul,sub_zero,smul_smul,one_div,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]

lemma band_flux {s : ℝ} {x : V3} (hx : x ∈ S2) (hr : 0 < s + A.u x) :
    A.band.S.rawJ (fun z => A.band.slope z.2) (s,x) = tgrad A.u x := by
  obtain ⟨u,v,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [ScreenMetric.rawJ,A.band_slope]
  change (1 / A.S.rawVolume (s,nVec u v)) • _ = _
  rw [A.volume (u,v)]
  exact weighted_identity _ hr _ hx _ (tproj_tangent hx _)


lemma band_raised {s : ℝ} {x : V3} (hx : x ∈ S2) (hs : 0 ≤ s) :
    A.band.raised (s,x) = (1 / (s+A.u x)^2) • tgrad A.u x := by
  have hr := add_pos_of_nonneg_of_pos hs (A.positive hx)
  obtain ⟨u,v,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [Band.raised,A.band_flux hx hr]
  change (1 / A.S.rawVolume (s,nVec u v)) • _ = _
  rw [A.volume (u,v)]

lemma band_torsion {s : ℝ} {x : V3} (hx : x ∈ S2) (hs : 0 ≤ s) (v : V3) :
    A.band.torsion (s,x) v = 0 := by
  have hr := add_pos_of_nonneg_of_pos hs (A.positive hx)
  rw [Band.torsion,A.band_raised hx hs]
  change A.W (s,x) ⬝ᵥ v + radial A.family.q (s,x) _ ⬝ᵥ v / 2 = 0
  rw [A.W_value (by linarith [(A.inside_at hx).1]), A.family.radial_q]
  simp only [AffineSphere.Family.vel,AffineSphere.Family.r,family,
    _root_.smul_apply,ContinuousLinearMap.id_apply,smul_dotProduct,smul_eq_mul]
  field_simp
  ring

lemma band_laplacian (w : RN.Angle) {s : ℝ} (hs : 0 ≤ s) :
    divS (A.band.levelFlux w s) w.1 w.2 = divA (tgrad A.u) (RN.sky w) := by
  let x := RN.sky w
  have hx : x ∈ S2 := nVec_unit _ _
  have hr : 0 < s + A.u x := add_pos_of_nonneg_of_pos hs (A.positive hx)
  let F := A.band.levelFlux w s
  have hd : DifferentiableAt ℝ F x := by
    let k (y : V3) := (s - A.S.T x + A.S.T y, y)
    have hk : ContDiff ℝ 1 k :=
      (contDiff_const.add (A.S.time.of_le (by norm_num))).prodMk contDiff_id
    have hkx : k x = (s,x) := by simp [k]
    have hD : 0 < A.S.rawDet (k x) := by
      rw [← Real.sqrt_pos, hkx]
      change 0 < A.S.rawVolume (s,nVec w.1 w.2)
      rw [A.volume w]
      exact sq_pos_of_pos hr
    have hv : ContDiffAt ℝ 1 (fun y => A.S.rawVolume (k y)) x :=
      (((A.S.rawDet_C4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).comp
        hk).contDiffAt.sqrt hD.ne')
    have ha : ContDiff ℝ 1 (fun y => Tensor.adjugate y (A.S.q (k y))) :=
      smooth_adjugate contDiff_id ((A.S.smooth.of_le (by norm_num)).comp hk)
    have hb : ContDiff ℝ 1 A.band.slope := by
      rw [funext A.band_slope]
      exact A.smooth_gradient.of_le (by simp)
    exact ((contDiffAt_const.div hv (Real.sqrt_pos.mpr hD).ne').smul
      (ha.clm_apply hb).contDiffAt).differentiableAt one_ne_zero
  have hd' (v : V3) (hv : v ⬝ᵥ v = 1) (h : x ⬝ᵥ v = 0) :
      fderiv ℝ F x v = fderiv ℝ (tgrad A.u) x v := by
    have he : F ∘ gc x v =ᶠ[𝓝 0] tgrad A.u ∘ gc x v := by
      filter_upwards with t
      apply A.band_flux (gc_unit hx hv h t)
      change 0 < s - (A.R - A.u x) + (A.R - A.u _) + A.u _
      linarith
    have h₀ := hasDerivAt_gc_zero x v
    have hg := A.smooth_gradient.differentiable (by simp) x
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₀ (gc_zero _ _).symm).unique
      ((hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₀ (gc_zero _ _).symm).congr_of_eventuallyEq he)
  dsimp only [x,RN.sky] at hd'
  change divS F w.1 w.2 = divA (tgrad A.u) (nVec w.1 w.2)
  rw [← divS_eq_divA,divS,divS,
    hd' _ (eθ_dot_self _ _) (nVec_dot_eθ _ _), hd' _ (eφ_dot_self _ _) (nVec_dot_eφ _ _)]


open scoped ContDiff

/-- The mass coefficient dictated by the initial marginality equation. -/
def mass (x : V3) :=
  A.u x + A.ν * A.u x ^ 3 - divA (tgrad A.u) x + A.intensity x / A.u x

lemma mass_smooth (x : V3) (hx : x ∈ S2) : ContDiffAt ℝ ∞ A.mass x := by
  have hi : ContDiff ℝ ∞ A.intensity :=
    (A.field.pow 2).add (contDiff_dot A.smooth_gradient A.smooth_gradient)
  have hdiv : ContDiff ℝ ∞ (divA (tgrad A.u)) :=
    Screen.tr_smooth contDiff_id (A.smooth_gradient.fderiv_right (by simp))
  exact ((A.smooth.add (contDiff_const.mul (A.smooth.pow 3))).sub hdiv).contDiffAt.add
    (hi.contDiffAt.div A.smooth.contDiffAt (A.positive hx).ne')

lemma band_trace (w : RN.Angle) {s : ℝ} (hs : 0 ≤ s) :
    A.band.trace w s =
      let r := s + A.u (RN.sky w);
      -(1 - A.mass (RN.sky w) / r + A.G (RN.sky w)^2 / r^2 + A.ν * r^2) / r := by
  have hx : RN.sky w ∈ S2 := nVec_unit _ _
  have hu := A.positive hx
  have hr := add_pos_of_nonneg_of_pos hs hu
  dsimp only [Band.trace]
  rw [A.band_laplacian w hs,A.band_raised hx hs,A.band_slope]
  rw [show A.band.S = A.S from rfl,show A.band.W = A.W from rfl,
    show A.band.p = A.pressure from rfl,A.pressure_value hx hs,
    A.W_value (by linarith [(A.inside_at hx).1]), A.shape w hs,
    show A.S.rawVolume (s,RN.sky w) = (s + A.u (RN.sky w))^2 from A.volume w s,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,Nat.cast_ofNat,mass,intensity]
  change (s + A.u (nVec w.1 w.2)) > 0 at hr
  dsimp only [RN.sky] at hu ⊢
  field_simp
  ring

end Lens

end Resolution


end

end NullPenrose.ShearedFit
