module

public import NullPenrose.ShearedComplete.FiniteCoframe
public import NullPenrose.ShearedComplete.SchwarzschildData

/-!
# Round finite pencils and incoming null energy

A round shell has coframe `(s + a) I` on the physical segment and zero
shear. The commuted coframe, mixed momentum, and null inequalities
hold with vanishing normal connection and any continuous nonnegative
incoming energy density. No optical continuation data is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.SphericalSheet

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit NullPenrose.NullConstraints
open Tensor
open Screen (Base)
open Polar FiniteInequality

variable {a R : ℝ} (ha : 0 < a) (hR : a < R)

lemma det_scalar (r : ℝ) : (r • (1:M2)).det = r ^ 2 := by
  simp [sq]

def pencil : Pencil where
  T := R - a
  R := R
  M s := (s + a) • (1:M2)
  V _ := 1
  A _ := 0
  time := sub_pos.mpr hR
  size := ha.trans hR
  dM s i j := by
    simpa using (((hasDerivAt_id' s).add_const a).mul_const ((1:M2) i j))
  dV s i j := hasDerivAt_const _ _
  cont i j := continuous_const
  orientation s hs := by
    rw [det_scalar]
    exact sq_pos_of_pos (add_pos_of_nonneg_of_pos hs.1 ha)
  gauge := by rw [sub_add_cancel]
  norm := by simp
  parallel s _ := by simp [inverse, adj_scalar]
  nonneg s _ := by simp [focusing]

def polar : Polar where
  T _ := R - a
  D _ _ := 0
  time := contDiff_const
  positive _ _ := sub_pos.mpr hR
  smooth := contDiff_const
  u _ := R - (R - a)
  delay := contDiff_const
  X _ := (pencil ha hR).ray
  hα₂c _ := (cont_plus (pencil ha hR).cont).continuousOn
  hβ₂c _ := (cont_minus (pencil ha hR).cont).continuousOn
  radius _ := rfl
  graph _ := rfl
  realize ω s hs := by
    have F := axes_frame ω
    rw [(pencil ha hR).ray_M hs.2]
    simp only [innerMap, pencil, sub_sub_cancel, smul_zero, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [block_smul, block_identity F, adj_scalar]
    · intro i
      simp [smul_dotProduct, dotProduct_comm (nVec ω.1 ω.2) (axes ω i), Screen.tangent F i]
    · intro i
      simp [smul_dotProduct, Screen.tangent F i]

lemma polar_jet (ω : ℝ × ℝ) (s : ℝ) : (polar ha hR).d ω s = 0 := by
  have hc : innerMap (polar ha hR).u (polar ha hR).T (polar ha hR).D s =
      fun _ => (s + a) • ContinuousLinearMap.id ℝ V3 := by
    funext x
    simp [innerMap, polar]
  rw [Polar.d, hc]
  ext i j k
  fin_cases j <;> fin_cases k <;> simp [Momentum.jet, adj, block]

lemma components_zero (ω : ℝ × ℝ) (s : ℝ) :
    components (fun _ _ => 0) ω s = 0 := by
  ext i
  simp [components, project]

lemma momentum : (polar ha hR).MomentumEquation (fun _ _ => 0) (fun _ _ => 0) := by
  intro ω s _
  refine ⟨0, fun i j k => ?_, fun i => ?_⟩
  · simp only [polar_jet]
    simp [mixed]
    exact hasDerivAt_const _ _
  · simp only [components_zero, polar_jet]
    simp [rhs, betaC, betaF, fder, omF, cdθ]
    exact hasDerivAt_const _ _

variable (e : ℝ → ℝ) (hc : Continuous e) (hn : ∀ s ∈ Icc 0 (R-a), 0 ≤ e s)

def physical : Physical where
  toPolar := polar ha hR
  W _ _ := 0
  Jm _ _ := 0
  e s _ := e s
  p _ := 0
  hW := contDiff_const
  he := hc.comp continuous_fst
  hpc := continuous_const
  hp _ _ := le_rfl
  cone := by
    intro ω s hs
    refine ⟨hn _ hs,?_⟩
    have hj : 0 ≤ ((polar ha hR).X ω).j s :=
      ((polar ha hR).X ω).hj0 s
    simp only [components_zero, evF, Pi.zero_apply, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) hj) (hn _ hs)
  momentum := momentum ha hR

local notation "S" => physical ha hR e hc hn

lemma radius (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (R-a)) :
    ((S).X ω).r s = s + a := by
  have h := (pencil ha hR).ray_det (s := s) hs
  change ((S).X ω).r s ^ 2 = ((s + a) • (1:M2)).det at h
  rw [det_scalar] at h
  exact (sq_eq_sq₀ (((S).X ω).r_pos hs.1).le (add_nonneg hs.1 ha.le)).mp h

lemma area : (S).aC = a := by
  have h (ω : ℝ × ℝ) : ((S).X ω).r 0 = a := by
    rw [radius ha hR e hc hn ω ⟨le_refl _, (sub_pos.mpr hR).le⟩, zero_add]
  simp [Physical.aC, h, Real.sqrt_sq ha.le]

lemma level_radius (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (R-a)) :
    (S).fitted.rad s ω.1 ω.2 = s + a := by
  rw [GraphCoframe.rad, (S).fitted.r_eq ω hs]
  exact ((S).comparison_radius _ ω s).trans (radius ha hR e hc hn ω hs)

lemma terminal_radius (θ φ : ℝ) : (S).fitted.R (nVec θ φ) = R := by
  rw [(S).fitted.R_eq]
  change R - a + (R - (R - a)) = R
  ring

end NullPenrose.Uniformization.Bondi.SphericalSheet
