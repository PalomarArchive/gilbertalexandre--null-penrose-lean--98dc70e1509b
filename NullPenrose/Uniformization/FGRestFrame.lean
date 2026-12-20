module

public import NullPenrose.Uniformization.FGGenerators

/-!
# Exhaustions by physical FG cuts in a single boundary rest frame

The measured energy after a fixed observer change converges by linearity
in the physical charge. A single boost realizes the boundary rest energy
at equality. Its action on each finite segment preserves the initial area
and sends the terminal radius to infinity in every sky direction.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

namespace Rest


/-- Parametrize physical cuts by any sequence approaching the wall. -/
structure Exhaustion {A : Data} (B : A.Atlas) (a : ℝ) where
  z : ℕ → ℝ
  wall_limit : Tendsto z atTop (𝓝[>] 0)
  chart : ∀ n, B.Coordinates (z n)
  sheet : ℕ → Physical
  area : ∀ n, (sheet n).aC = a
  endpoint : ∀ n, Data.Atlas.SameCut (chart n) (sheet n)

variable {A : Data} {B : A.Atlas} {a : ℝ}

theorem exhaustion (h : B.Segments a) : Nonempty (Exhaustion B a) := by
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually h)
  choose C S hs using (fun n => hN (n+N) (Nat.le_add_left _ _))
  exact ⟨⟨fun n => u (n+N),hu.comp (tendsto_add_atTop_nat N),C,S,fun n => (hs n).1,
    fun n => (hs n).2⟩⟩

/-- The time component of the boundary charge seen by O. -/
def observedEnergy (A : Data) (O : Observer) : ℝ :=
  Real.cosh O.t * A.boundaryEnergy +
    Real.sinh O.t * inner ℝ (WithLp.toLp 2 O.v : Fit.E3) A.boundaryDipole

/-- A boost placing the limiting momentum in its rest frame. -/
structure AtRest (A : Data) (a : ℝ) (O : Observer) : Prop where
  axis : inner ℝ (WithLp.toLp 2 O.v : Fit.E3) A.boundaryDipole = -‖A.boundaryDipole‖
  rapidity : Real.sinh O.t = ‖A.boundaryDipole‖ / mν A.nu a

lemma at_rest (A : Data) (a : ℝ) : ∃ O : Observer, AtRest A a O := by
  obtain ⟨v,hv,hd⟩ := SkyMomentum.opposite_axis A.boundaryDipole
  exact ⟨⟨v,Real.arsinh (‖A.boundaryDipole‖ / mν A.nu a),hv⟩,hd,Real.sinh_arsinh _⟩

theorem AtRest.energy {O : Observer} (h : AtRest A a O) (ha : 0 < a)
    (he : A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2)) :
    observedEnergy A O = mν A.nu a := by
  have hν := A.nu_pos
  have hm : 0 < mν A.nu a := by unfold mν; positivity
  have hyp := Real.cosh_sq_sub_sinh_sq O.t
  rw [h.rapidity] at hyp
  field_simp at hyp
  have hc : (Real.cosh O.t * mν A.nu a)^2 = ‖A.boundaryDipole‖^2 + mν A.nu a^2 := by
    nlinarith
  rw [observedEnergy,h.axis,he,← hc,Real.sqrt_sq (mul_pos (Real.cosh_pos _) hm).le,h.rapidity]
  field_simp
  nlinarith

namespace Exhaustion

variable (D : Exhaustion B a)

def boosted (D : Exhaustion B a) (O : Observer) (n : ℕ) : Physical := O.physical (D.sheet n)

lemma boosted_area (O : Observer) (n : ℕ) : (D.boosted O n).aC = a :=
  (O.area_invariant _).trans (D.area n)

lemma energy_limit (hn : A.IsNull) :
    Tendsto (fun n => (D.sheet n).fitted.fixedEnergy A.nu) atTop (𝓝 A.boundaryEnergy) := by
  refine ((B.boundary_charge hn (1/3)).1.comp D.wall_limit).congr' ?_
  filter_upwards [D.wall_limit.eventually (B.continuous_density hn)] with n hc
  exact (D.endpoint n).energy (hc _)

lemma dipole_limit (hn : A.IsNull) :
    Tendsto (fun n => (D.sheet n).dipole A.nu) atTop (𝓝 A.boundaryDipole) := by
  refine ((B.boundary_charge hn (1/3)).2.comp D.wall_limit).congr' ?_
  filter_upwards [D.wall_limit.eventually (B.continuous_density hn)] with n hc
  exact (D.endpoint n).dipole (hc _)

theorem boosted_limit (hn : A.IsNull) (O : Observer) :
    Tendsto (fun n => (D.boosted O n).fitted.fixedEnergy A.nu) atTop
      (𝓝 (observedEnergy A O)) := by
  have hd := (tendsto_const_nhds (x := (WithLp.toLp 2 O.v : Fit.E3))).inner (𝕜 := ℝ) (D.dipole_limit hn)
  refine (((D.energy_limit hn).const_mul (Real.cosh O.t)).add
    (hd.const_mul (Real.sinh O.t))).congr fun n => ?_
  rw [boosted,O.measured_energy,SkyMomentum.pair_eq
    (measured_cont (D.sheet n).fitted_smooth _) O.unit,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem scale_limit (x : Sph) : Tendsto (fun n => B.scale (D.z n) x) atTop (𝓝 1) := by
  obtain ⟨C,_,h⟩ := B.aligned
  have hz : Tendsto D.z atTop (𝓝 0) := D.wall_limit.mono_right nhdsWithin_le_nhds
  have h₁ : Tendsto (fun n => 1 - D.z n ^ 2 / 4) atTop (𝓝 1) := by
    simpa using ((hz.pow 2).div_const 4).const_sub 1
  have h₂ : Tendsto (fun n => C * D.z n ^ 3) atTop (𝓝 0) := by
    simpa using (hz.pow 3).const_mul C
  have hl := h₁.sub h₂
  have hu := h₁.add h₂
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [D.wall_limit.eventually h] with n hn
    linarith [(abs_le.mp (hn.1 x).2).1]
  · filter_upwards [D.wall_limit.eventually h] with n hn
    linarith [(abs_le.mp (hn.1 x).2).2]

theorem radius_limit (x : Sph) : Tendsto (fun n => B.radius (D.z n) x) atTop atTop := by
  have h := (tendsto_inv_nhdsGT_zero.comp D.wall_limit).atTop_mul_pos
    (mul_pos A.length zero_lt_one) ((D.scale_limit x).const_mul A.L)
  refine h.congr fun n => ?_
  rw [Data.Atlas.radius,div_eq_mul_inv,mul_comm]
  rfl

theorem cap_limit (O : Observer) (x : Sph) :
    Tendsto (fun n => time (D.boosted O n) x + intercept (D.boosted O n) x)
      atTop atTop := by
  obtain ⟨w,hw⟩ := represents x
  refine ((D.radius_limit (skyPt (O.source w))).const_mul_atTop (O.pos w)).congr fun n => ?_
  rw [time,intercept,← hw,boosted,O.cut,O.delay,← mul_add,← (D.endpoint n).radius,
    pt_skyPt,GraphCoframe.R_eq]
  rfl

/-- The converse follows by the finite equality statement on any exhaustion,
allowing directions and rapidities of the finite rest observers to vary. -/
theorem equality_of_radial (hn : A.IsNull)
    (hr : ∀ᶠ n in atTop, ∃ O : Observer, (D.boosted O n).SchwarzschildData A.nu) :
    A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2) := by
  apply tendsto_nhds_unique (D.energy_limit hn)
  refine (((D.dipole_limit hn).norm.pow 2).add_const _).sqrt.congr' ?_
  filter_upwards [hr] with n h
  have he := ((D.sheet n).thm_invariant_eq A.nu_pos.le).mpr h
  rw [D.area n] at he
  exact he.symm

theorem time_limit {O : Observer} {x : Sph} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (h : Good (D.boosted O ∘ k) a x) :
    Tendsto (fun n => time (D.boosted O (k n)) x) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [((D.cap_limit O x).comp hk).eventually (eventually_ge_atTop (b + (a+1))),
    h.intercept_limit.eventually (ge_mem_nhds (lt_add_one a))] with n hn hu
  dsimp only [Function.comp_apply] at hn hu
  linarith

/-- Under equality, almost every direction of one rest subsequence
has vanishing deficit and reaches arbitrarily large normalized times. -/
theorem good_rays (hn : A.IsNull) (ha : 0 < a) {O : Observer} (ho : AtRest A a O)
    (he : A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂skyMeasure,
      Good (D.boosted O ∘ k) a x ∧ Tendsto (fun n => time (D.boosted O (k n)) x) atTop atTop := by
  have hb := D.boosted_limit hn O
  rw [ho.energy ha he] at hb
  obtain ⟨k,hk,he'⟩ := error_subsequence ha A.nu_pos (D.boosted_area O) hb
  refine ⟨k,hk,?_⟩
  filter_upwards [he'] with x hx
  exact ⟨hx,D.time_limit hk.tendsto_atTop hx⟩

end Exhaustion

end Rest

end NullPenrose.Uniformization.FG
end
