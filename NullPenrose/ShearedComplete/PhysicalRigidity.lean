module

public import NullPenrose.ShearedComplete.PhysicalFit

/-!
# Equality on the original finite sheet

The equality criterion involves only the given data between the two cuts.
The angular comparison field, fitted scale and moment shift do not occur in
it. Saturation of focusing fixes the entire coframe. The trace and the
exterior cost then vanish by the graph jump formula and the vacuum solution.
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

namespace Turn

lemma vec_eq_zero (a : ℝ) (v : Plane) : vec a v = 0 ↔ v = 0 := by
  constructor
  · intro hz
    have he := vec_norm a v
    rw [hz, Pi.zero_apply, Pi.zero_apply] at he
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;>
      nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  · intro hz
    simp [hz, vec]

end Turn

namespace Physical

open Polar

variable (S : Physical)

lemma aC_pos : 0 < S.aC :=
  Real.sqrt_pos.mpr (integral_pos_sky (fun ω => pow_pos ((S.X ω).r_pos le_rfl) 2)
    S.area_integrable)

lemma continuous_energy : S.fitted.fields.ContinuousEnergy S.fitted.toGraphCoframe where
  inner := S.he.continuousOn.congr (fun _ hp => ite_eq_left hp.2.2)
  outer := (continuousOn_const (c := (0:ℝ))).congr (fun _ hp => ite_eq_right hp.2.not_ge)

/-- A radial finite datum, expressed just in terms of the two endpoint radii,
initial pressure and the connection and energy on the physical branch.
Focusing and the energy condition recover the other fields. -/
structure Radial : Prop where
  delay : ∀ ω, (S.X ω).u = S.aC
  initial : ∀ ω, (S.X ω).r 0 = S.aC
  pressure : ∀ x ∈ S2, S.p x = 0
  connection : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, components S.W ω s = 0
  energy : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, S.e s (nVec ω.1 ω.2) = 0

theorem radial_of_eq (h : S.Estar2 = S.aC) : S.Radial := by
  have he : S.fitted.Estar2 = S.fitted.aC := by rw [S.fitted_energy, S.fitted_area, h]
  have hr := S.fitted.radial_of_eq S.continuous_energy he
  refine ⟨fun ω => (hr.delay ω).trans S.fitted_area,
    fun ω => (S.comparison_radius S.solution.trial ω 0).symm.trans
      ((S.fitted.ri_all he ω).trans S.fitted_area),hr.pressure,?_,?_⟩
  · intro ω s hs
    apply (Turn.vec_eq_zero (S.solution.trial.angle ω) _).mp
    rw [← S.inner_connection _ ω hs.2]
    exact hr.connection _ _ hs.1
  · intro ω s hs
    have hm : S.fields.energy ω s = S.e s (nVec ω.1 ω.2) :=
      ite_eq_left (hs.2.trans (S.graph ω).le)
    exact hm.symm.trans (hr.energy _ (nVec_dot_self _ _) _ hs.1)

namespace Radial

variable {S} (h : S.Radial)
include h

lemma saturation (ω : ℝ × ℝ) : (S.X ω).r 0 = (S.X ω).u :=
  (h.initial ω).trans (h.delay ω).symm

lemma radius (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : (S.X ω).r s = s + S.aC := by
  rw [Optical.radius (h.saturation ω) hs, h.delay]

lemma coframe (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    E (S.X ω) s = !![s + S.aC, 0; 0, s + S.aC] := by
  rw [E, Optical.conformal (h.saturation ω) hs, Optical.anticonformal (h.saturation ω) hs,
    h.delay]
  simp [ofPM]

lemma velocity (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : E₁ (S.X ω) s = 1 := by
  rw [E₁, Optical.conformal_first (h.saturation ω) hs,
    Optical.anticonformal_first (h.saturation ω) hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma density (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : (S.X ω).j s = 0 :=
  Optical.density (h.saturation ω) hs

lemma grad_zero (θ φ : ℝ) : tgrad S.u (nVec θ φ) = 0 := by
  have he (θ φ : ℝ) : S.u (nVec θ φ) = (fun _ => S.aC) (nVec θ φ) :=
    (S.radius (θ,φ)).symm.trans (h.delay (θ,φ))
  rw [tgrad_congr_S2 (S.delay.of_le (by norm_num)) contDiff_const he, tgrad_const,
    Pi.zero_apply]

lemma zero_jump (Q : Trial) (ω : ℝ × ℝ) : jump ((S.comparison Q).ray ω) = 0 := by
  have he : ((S.comparison Q).ray ω).X.r 0 = ((S.comparison Q).ray ω).X.u :=
    (S.comparison_radius Q ω 0).trans (h.saturation ω)
  have ht := ((S.comparison Q).ray ω).X.hT.le
  rw [jump, Optical.conformal_first he ht, Optical.anticonformal_first he ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma outer_zero (ω : ℝ × ℝ) :
    project (axes ω) (S.outerTrace (nVec ω.1 ω.2)) = 0 := by
  let Q := S.solution.trial
  let G := S.comparison Q
  let t := (G.ray ω).X.T
  have ha : S.fields.angular G ω t = 0 := by
    have hf := S.inner_connection Q ω (s := t) le_rfl
    rw [Fields.w, ite_eq_left le_rfl, h.connection ω t ⟨(S.X ω).hT.le, le_rfl⟩,
      (Turn.vec_eq_zero _ _).mpr rfl] at hf
    exact hf
  apply (Turn.vec_eq_zero (Q.angle ω) _).mp
  rw [← S.trace_projection]
  ext i
  have ht := S.trace Q ω i
  dsimp only at ht
  rw [h.zero_jump, ha] at ht
  simp only [Pi.zero_apply, Matrix.zero_apply, zero_mul, sub_zero, add_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (G.ray ω).X.hTu.ne'

lemma outer_cost (ω : ℝ × ℝ) : S.outerCost ω = 0 := by
  simp only [outerCost, h.outer_zero, h.grad_zero]
  simp [project, tailEnergy]

lemma price (ω : ℝ × ℝ) : S.flatPrice ω = 0 := by
  rw [flatPrice, h.outer_cost, add_zero, intervalIntegral.integral_of_le (S.X ω).hT.le]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  have ht := Ioc_subset_Icc_self hs
  simp [cost, h.connection ω s ht, h.energy ω s ht, P]

theorem equality : S.Estar2 = S.aC := by
  have hp (ω : ℝ × ℝ) := h.pressure _ (nVec_dot_self ω.1 ω.2)
  simp [Estar2, rayEnergy, hp, h.delay, h.price]

lemma current (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    components S.Jm ω s = 0 := by
  have he : S.fitted.Estar2 = S.fitted.aC := by
    rw [S.fitted_energy, S.fitted_area, h.equality]
  apply (Turn.vec_eq_zero (S.solution.trial.angle ω) _).mp
  rw [← S.inner_current _ ω hs.2]
  exact S.fitted.current_zero he ω hs.1

end Radial

theorem equality_iff : S.Estar2 = S.aC ↔ S.Radial :=
  ⟨S.radial_of_eq, Radial.equality⟩

theorem fixed_rigidity {ν : ℝ} (hν : 0 ≤ ν) :
    S.fitted.fixedEnergy ν = FiniteInequality.mν ν S.aC ↔ S.Radial := by
  rw [← S.fitted_area, FittedMomentumCone.fixed_rigidity S.fitted_smooth hν,
    ← S.fitted.equality_iff_radial S.continuous_energy, S.fitted_energy, S.fitted_area,
    S.equality_iff]

end Physical


end

end NullPenrose.ShearedFit
