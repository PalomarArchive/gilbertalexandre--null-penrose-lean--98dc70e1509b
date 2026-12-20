module

public import NullPenrose.Characteristic.CollarCurvature

/-!
# The null Einstein projections

Contract the curvature of the collar metric against the two null normals
and a unit frame of the round sphere. Factors of the radius convert the
screen contractions into those of the physical metric.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus

namespace Collar

namespace Fields

variable (F : Fields)

/-- Screen trace of the two-null-slot curvature. -/
def RicLL (s θ φ : ℝ) : ℝ :=
  let z := (s, nVec θ φ)
  let A e := (F.curv z (horizontal e) ell ell).2.2 ⬝ᵥ e
  A (eθ θ φ) + A (eφ θ φ)

/-- The mixed component of Ricci. Pair interchange places the two
differentiating arguments of the normal term in the hypersurface. -/
def RicLA (s θ φ : ℝ) (a : V3) : ℝ :=
  let z := (s, nVec θ φ)
  let A e := (F.curv z (horizontal e) ell (horizontal a)).2.2 ⬝ᵥ e
  (F.curv z (horizontal a) ell other).2.1 + A (eθ θ φ) + A (eφ θ φ)

/-- The Einstein component `G(ℓ,n)` is half the screen trace of Ricci.
Each mixed curvature appears twice, by pair interchange. -/
def EinsteinLN (s θ φ : ℝ) : ℝ :=
  let z := (s, nVec θ φ)
  let A e := (F.curv z ell (horizontal e) (horizontal e)).1
  let B e f := (F.curv z (horizontal f) (horizontal e) (horizontal e)).2.2 ⬝ᵥ f
  (2 * (A (eθ θ φ) + A (eφ θ φ)) +
    B (eθ θ φ) (eφ θ φ) + B (eφ θ φ) (eθ θ φ)) / (2 * F.q z)

theorem RicLL_eq (s θ φ : ℝ) :
    let z := (s, nVec θ φ)
    F.RicLL s θ φ = -2 * (ds F.rho z + F.rho z ^ 2) := by
  dsimp only [RicLL]
  rw [F.curvature_focus _ _ (eθ_dot_self θ φ), F.curvature_focus _ _ (eφ_dot_self θ φ)]
  ring

theorem RicLA_eq (s θ φ : ℝ) {a : V3} (ha : a ⬝ᵥ nVec θ φ = 0) :
    let z := (s, nVec θ φ)
    F.RicLA s θ φ a = fderiv ℝ F.W z (1, 0) ⬝ᵥ a +
      2 * F.rho z * (F.W z ⬝ᵥ a) - fderiv ℝ F.rho z (0, a) := by
  let z := (s, nVec θ φ)
  have hd : fderiv ℝ F.rho z (0, a) =
      fderiv ℝ F.rho z (0, eθ θ φ) * (a ⬝ᵥ eθ θ φ) +
      fderiv ℝ F.rho z (0, eφ θ φ) * (a ⬝ᵥ eφ θ φ) := by
    rw [← gx_dot, ← gx_dot, ← gx_dot, (frameS θ φ).dot_eq (gx F.rho z) a, ha,
      mul_zero, add_zero]
  have hw := (frameS θ φ).dot_eq (F.W z) a
  rw [ha, mul_zero, add_zero] at hw
  dsimp only [RicLA]
  rw [F.curvature_mixed_normal,
    F.curvature_mixed_screen z a _ ha (eθ_dot_self θ φ) (nVec_dot_eθ θ φ),
    F.curvature_mixed_screen z a _ ha (eφ_dot_self θ φ) (nVec_dot_eφ θ φ)]
  dsimp only [z] at hd hw
  rw [hd, hw]
  ring

lemma cross_trace (s θ φ : ℝ) :
    let z := (s, nVec θ φ)
    let A e := (F.curv z ell (horizontal e) (horizontal e)).1
    A (eθ θ φ) + A (eφ θ φ) =
      F.q z * (ds F.p z + F.rho z * F.p z) - jdiv F.W s θ φ - F.W z ⬝ᵥ F.W z := by
  let z := (s, nVec θ φ)
  have ht := F.tangent z (nVec_unit θ φ)
  have hw := (frameS θ φ).dot_eq (F.W z) (F.W z)
  have hU := (frameS θ φ).dot_eq (F.W z) (F.U z)
  change F.W z ⬝ᵥ nVec θ φ = 0 at ht
  rw [ht, mul_zero, add_zero] at hw
  rw [ht, zero_mul, add_zero] at hU
  dsimp only
  rw [F.curvature_cross z _ (eθ_dot_self θ φ) ht, F.curvature_cross z _ (eφ_dot_self θ φ) ht]
  dsimp only [z] at hw hU
  rw [hU, hw, piN, jdiv]
  ring

lemma screen_trace (s θ φ : ℝ) :
    let z := (s, nVec θ φ)
    let B e f := (F.curv z (horizontal f) (horizontal e) (horizontal e)).2.2 ⬝ᵥ f
    B (eθ θ φ) (eφ θ φ) + B (eφ θ φ) (eθ θ φ) =
      2 * (1 - jdiv F.U s θ φ + F.p z * F.rho z * F.q z) := by
  let z := (s, nVec θ φ)
  have ht := F.U_tan z (nVec_unit θ φ)
  have hu := (frameS θ φ).dot_eq (F.U z) (F.U z)
  change F.U z ⬝ᵥ nVec θ φ = 0 at ht
  rw [ht, mul_zero, add_zero, ← sq, ← sq] at hu
  dsimp only
  rw [F.curvature_screen z _ _ (eθ_dot_self θ φ) (eφ_dot_self θ φ) (eθ_dot_eφ θ φ)
    (nVec_dot_eφ θ φ) ht hu,
    F.curvature_screen z _ _ (eφ_dot_self θ φ) (eθ_dot_self θ φ)
      ((dotProduct_comm _ _).trans (eθ_dot_eφ θ φ)) (nVec_dot_eθ θ φ) ht (hu.trans (add_comm _ _))]
  rw [jdiv, piN]
  ring

/-- The cross-focusing source is a computed curvature of the metric. -/
theorem EinsteinLN_eq (s θ φ : ℝ) :
    let z := (s, nVec θ φ)
    F.EinsteinLN s θ φ =
      ds F.p z + 2 * F.rho z * F.p z +
        (1 - jdiv F.U s θ φ - jdiv F.W s θ φ - F.W z ⬝ᵥ F.W z) / F.q z := by
  dsimp only [EinsteinLN]
  rw [F.cross_trace, add_assoc, F.screen_trace]
  field_simp [(F.q_pos _).ne']
  ring

/-- Angular divergence at fixed affine parameter in a form continuous on
the whole ambient coordinate space. -/
def angularDiv (B : ℝ × V3 → V3) (z : ℝ × V3) : ℝ :=
  (∑ i, fderiv ℝ B z (0, Pi.single i 1) i) - fderiv ℝ B z (0, z.2) ⬝ᵥ z.2

lemma angularDiv_cont {B : ℝ × V3 → V3} (hB : ContDiff ℝ 1 B) :
    Continuous (angularDiv B) := by
  have hd := hB.continuous_fderiv one_ne_zero
  refine Continuous.sub (continuous_finsetSum _ fun i _ => ?_) ?_
  · exact (continuous_apply i).comp (hd.clm_apply continuous_const)
  · exact (hd.clm_apply (continuous_const.prodMk continuous_snd)).dotProduct continuous_snd

lemma angularDiv_eq {B : ℝ × V3 → V3} (hB : ContDiff ℝ 1 B) (s θ φ : ℝ) :
    angularDiv B (s, nVec θ φ) = jdiv B s θ φ := by
  let b := fun y => B (s, y)
  have he := divS_eq_divA b θ φ
  simp only [divS, divA, b, fderiv_slice ((hB.differentiable one_ne_zero) _)] at he
  exact he.symm

/-- The mixed-normal stress, as an ambient function with no choice of
angular frame. The next identity identifies it with the curvature trace. -/
def energy (ν : ℝ) (z : ℝ × V3) : ℝ :=
  ds F.p z + 2 * F.rho z * F.p z +
    (1 - angularDiv F.U z - angularDiv F.W z - F.W z ⬝ᵥ F.W z) / F.q z + 3 * ν

lemma energy_cont (ν : ℝ) : Continuous (F.energy ν) :=
  (((continuous_ds F.hp1).add ((continuous_const.mul F.rho_C1.continuous).mul F.hp.continuous)).add
    ((((continuous_const.sub (angularDiv_cont F.U_C1)).sub (angularDiv_cont F.hW1)).sub
      (F.hW.continuous.dotProduct F.hW.continuous)).div F.hq1.continuous
        (fun z => (F.q_pos z).ne'))).add continuous_const

lemma energy_eq (ν s θ φ : ℝ) :
    F.energy ν (s, nVec θ φ) = F.EinsteinLN s θ φ + 3 * ν := by
  rw [F.EinsteinLN_eq, energy, angularDiv_eq F.U_C1, angularDiv_eq F.hW1]

/-- Second form of an affine level in the direction of a constant-coordinate
null normal. -/
def form (z : ℝ × V3) (n : E) (e f : V3) : ℝ :=
  F.metric (atH z) (F.conn z (horizontal e) n) (horizontal f)

lemma form_ell (z : ℝ × V3) (e f : V3) :
    F.form z ell e f = F.rho z * F.q z * (e ⬝ᵥ f) := by
  rw [form, F.conn_screen_ell, F.metric_atH]
  simp [horizontal, smul_dotProduct]
  ring

lemma form_other (z : ℝ × V3) (e f : V3) :
    F.form z other e f = F.piN z * F.q z * (e ⬝ᵥ f) := by
  rw [form, F.conn_screen_other, F.metric_atH]
  simp [horizontal, smul_dotProduct]
  ring

/-- Screen trace in the physical metric. -/
def expansion (n : E) (s θ φ : ℝ) : ℝ :=
  let z := (s, nVec θ φ)
  (F.form z n (eθ θ φ) (eθ θ φ) + F.form z n (eφ θ φ) (eφ θ φ)) / F.q z

theorem expansion_ell (s θ φ : ℝ) :
    F.expansion ell s θ φ = 2 * F.rho (s, nVec θ φ) := by
  dsimp only [expansion]
  rw [F.form_ell, F.form_ell, eθ_dot_self, eφ_dot_self]
  field_simp [(F.q_pos _).ne']
  ring

theorem expansion_other (s θ φ : ℝ) :
    F.expansion other s θ φ = F.p (s, nVec θ φ) := by
  dsimp only [expansion]
  rw [F.form_other, F.form_other, eθ_dot_self, eφ_dot_self, piN]
  field_simp [(F.q_pos _).ne']
  ring

theorem connection_form (z : ℝ × V3) (e : V3) :
    -F.metric (atH z) other (F.conn z (horizontal e) ell) = F.W z ⬝ᵥ e := by
  rw [F.conn_screen_ell, F.metric_atH]
  simp [other]

end Fields

end Collar

end

end NullPenrose.Characteristic
