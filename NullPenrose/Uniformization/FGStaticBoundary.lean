module

public import NullPenrose.Uniformization.FGStaticPhysical
public import NullPenrose.Uniformization.FGStaticAtlas

/-!
# Matched static endpoints and sharp boundary readings

For each positive horizon radius a and AdS length L, choose the mass
M = (a + a³/L²)/2. On the FG collar we realize the finite-strip hypotheses
from the physical endpoint fields. This gives the exact energy and zero
dipole in the boundary limit of every member of the observable family.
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



open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar

open NullPenrose.ShearedFit.Tensor
open Screen (Base)
open NullPenrose.ShearedFit (radial)

namespace Static

def parameter (L a : ℝ) := 2 * mν (1/L^2) a / L

variable {L a : ℝ} (ha : 0 < a) (hL : 0 < L) (U : Solution (parameter L a))

lemma exterior_mass : (U.data hL).boundaryEnergy = mν (U.data hL).nu a := by
  rw [U.mass]
  change L * (2 * mν (1/L^2) a / L) / 2 = mν (1/L^2) a
  field_simp

include hL in
lemma potential_mass (r : ℝ) : Solution.potential (parameter L a) L r =
    1 - 2 * mν (1/L^2) a / r + 1/L^2 * r^2 := by
  unfold Solution.potential parameter
  rw [mul_div_cancel₀ _ hL.ne']
  ring

/-- Positive extension to parameter values away from the collar. Only the
actual FG radius is used on the punctured neighborhood of the wall. -/
def endpoint (z : ℝ) : ℝ := if 0 < z then max (2*a) (U.radius L z) else 2*a

include ha in
lemma endpoint_gt (z : ℝ) : a < endpoint U z := by
  have h : a < 2*a := by linarith
  unfold endpoint
  split
  · exact h.trans_le (le_max_left _ _)
  exact h

include hL in
lemma endpoint_eq : ∀ᶠ z in 𝓝[>] 0, endpoint U z = U.radius L z := by
  filter_upwards [(U.radius_limit hL).eventually (eventually_ge_atTop (2*a)),
    self_mem_nhdsWithin] with z hr hz
  rw [endpoint, ite_eq_left (show 0 < z from hz),max_eq_right hr]

def strip (z : ℝ) : ScreenMetric := Strip.metric ha (endpoint_gt ha U z)
def pressure (z : ℝ) := Strip.pressure ha (endpoint_gt ha U z) (U.data hL).nu
def finite (z : ℝ) := Strip.physical ha (endpoint_gt ha U z) (U.data hL).nu

lemma area (z : ℝ) : (finite ha hL U z).aC = a := Strip.physical_area _ _ _

lemma radial (z : ℝ) : (finite ha hL U z).SchwarzschildData (U.data hL).nu :=
  Strip.equality_data _ _ _

/-- The strip and the graph have the same endpoint, including the normalized
connection and the pressure. There is no assumed charge comparison. -/
theorem matching : ∀ᶠ z in 𝓝[>] 0, ∃ C : (U.atlas hL).Coordinates z,
    Data.Atlas.SameCut C (finite ha hL U z) := by
  filter_upwards [U.classical hL,U.Z_zero hL,U.pressure_eq hL,endpoint_eq hL U]
    with z hc hw hp he
  obtain ⟨C⟩ := hc
  refine ⟨C,fun x => ?_,fun x v _ => ?_,fun θ φ => ?_⟩
  · rw [finite,Strip.graph_radius,he,U.atlas_radius]
  · rw [hw x,finite,Strip.graph_connection,zero_dotProduct,zero_dotProduct]
  · dsimp only
    rw [U.atlas_point, U.atlas_radius,hp,finite,Strip.graph_pressure,he,potential_mass hL]
    rfl

theorem compatible : ∀ᶠ z in 𝓝[>] 0,
    LastCut.Compatible (U.atlas hL) z a (strip ha U z) 0 0 (pressure ha hL U z) := by
  filter_upwards [matching ha hL U] with z hz
  exact ⟨contDiff_const, continuous_const, Strip.pressure_cont _ _ _, Strip.dominant _ _,
    Strip.pressure_nonneg _ _ _, Strip.cross _ _ _, Strip.area _ _, hz⟩

theorem exhaustion : ∃ D : Rest.Exhaustion (U.atlas hL) a,
    ∀ n, D.sheet n = finite ha hL U (D.z n) := by
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (matching ha hL U))
  choose C hc using fun n : ℕ => hN (n+N) (Nat.le_add_left N n)
  exact ⟨⟨fun n => u (n+N),hu.comp (tendsto_add_atTop_nat N), C,
    fun n => finite ha hL U (u (n+N)),fun _ => area ha hL U _,hc⟩,fun _ => rfl⟩

include ha in
theorem dipole_eq : (U.data hL).boundaryDipole = 0 := by
  have hi := (LastCut.geometric_boundary (U.null hL) ha
    (W := fun _ => 0) (e := fun _ => 0) (compatible ha hL U)).2.2.2.1
  rw [exterior_mass] at hi
  have hsq := Real.sq_sqrt (by positivity :
    0 ≤ ‖(U.data hL).boundaryDipole‖ ^ 2 + mν (U.data hL).nu a ^ 2)
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
  rw [hsq] at h
  exact norm_eq_zero.mp (by nlinarith)

include ha in
theorem saturates : (U.data hL).boundaryEnergy =
    Real.sqrt (‖(U.data hL).boundaryDipole‖ ^ 2 + mν (U.data hL).nu a ^ 2) := by
  have h := (U.data hL).nu_pos
  rw [exterior_mass,dipole_eq ha,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  exact (Real.sqrt_sq (by unfold mν; positivity)).symm

theorem reading_limit (τ : ℝ) :
    let F := fun z => LastCut.observable (strip ha U z) 0 (pressure ha hL U z) L τ
    (∀ᶠ z in 𝓝[>] 0, Integrable (F z) skyProb ∧
      Integrable (fun w => F z w • LastCut.dir w) skyProb) ∧
    Tendsto (fun z => (∫ w, F z w ∂skyProb) / 2) (𝓝[>] 0) (𝓝 (mν (1/L^2) a)) ∧
    Tendsto (fun z => (1/2 : ℝ) • ∫ w, F z w • LastCut.dir w ∂skyProb) (𝓝[>] 0) (𝓝 0) := by
  have h := (LastCut.geometric_boundary (U.null hL) ha
    (W := fun _ => 0) (e := fun _ => 0) (compatible ha hL U)).2.2.2.2 τ
  rw [LastCut.atCoefficient, LastCut.energy, LastCut.dipole, exterior_mass, dipole_eq ha] at h
  exact h

end Static

end NullPenrose.Uniformization.FG
end
