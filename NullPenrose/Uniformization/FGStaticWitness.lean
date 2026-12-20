module

public import NullPenrose.Uniformization.FGStaticBoundary

/-!
# Realization of the AdS limiting rigidity theorem

The solutions of the static radial and time equations give a nondegenerate
example at every positive pair of scales. A single affine clock and identity
labels realize the comparison of finite strips required by the equality
argument, including the initial normal pair and the mixed matter field.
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

open Rest

/-- An exhaustion with fixed horizon and exact radial data uses a single
affine parameter on each generator. -/
def clock {S : ℕ → Physical} {a ν : ℝ} (h : ∀ n, (S n).SchwarzschildData ν)
    (ha : ∀ n, (S n).aC = a) : Clock S where
  v _ s := s+a
  continuous := by unfold Function.uncurry; fun_prop
  normalized _ := (hasDerivAt_id' 0).add_const a
  label _ := id
  aligned _ := tendsto_const_nhds
  jac _ _ := 1
  positive _ _ := one_pos
  measure_limit _ := tendsto_const_nhds
  scale _ _ := 1
  expanding _ _ := one_pos
  area n x s hs := by
    obtain ⟨w,hw⟩ := represents x
    rw [ray_eq (S n) hw hs]
    rw [time_eq (S n) hw] at hs
    rw [(h n).radius w s hs, ha, div_one, one_mul]

def gauge {S : ℕ → Physical} {a ν : ℝ} (h : ∀ n, (S n).SchwarzschildData ν)
    (ha : ∀ n, (S n).aC = a) : Gauge (clock h ha) where
  label _ := id
  labels _ _ := rfl
  derivative _ _ _ := by simp
  measureScale _ _ := 1
  affineScale _ _ := 1
  measure_C1 _ := contDiff_const
  affine_C1 _ := contDiff_const
  measure_eq _ _ := rfl
  affine_eq _ _ := rfl
  jacobian n w := by
    simp only [fderiv_id,ContinuousLinearMap.id_apply,id_eq,one_pow]
    change (eθ w.1 w.2 ⨯₃ eφ w.1 w.2) ⬝ᵥ nVec w.1 w.2 = 1
    rw [eθ_cross_eφ,nVec_dot_self]
  grad_limit _ := by simp [tgrad_const]
  bounded := Eventually.of_forall (fun _ _ => by norm_num [clock,tgrad_const])
  w₀ _ := 0
  p₀ _ := 0
  e _ _ := 0
  w_cont := continuous_const
  p_cont := continuous_const
  e_cont := continuous_const
  tangent _ := zero_dotProduct _
  pressure n x := by
    rw [((S n).schwarzschild_iff ν |>.mpr (h n)).pressure _ (pt_dot_self x),mul_zero]
  torsion n x v _ := by
    obtain ⟨w,hw⟩ := represents x
    have hw₀ := (h n).connection w 0 ⟨le_rfl,((S n).X w).hT.le⟩
    have hc : connection (S n) x 0 = 0 := by
      rw [connection,← hw]
      exact tproj_zero (axes_frame w) hw₀
    simp [hc,backShift,tgrad_const]
  matter n x s hs := by
    obtain ⟨w,hw⟩ := represents x
    rw [time_eq (S n) hw] at hs
    have he : (S n).e s (pt x) = 0 := hw ▸ (h n).energy w s hs
    simp [Physical.shiftE,Physical.pairing,backShift,tgrad_const,he]

lemma observed_radial {S : Physical} {ν : ℝ} (hν : 0 ≤ ν)
    (h : S.SchwarzschildData ν) {O : Observer} (ht : O.t = 0) :
    (O.physical S).SchwarzschildData ν := by
  rw [← (O.physical S).fixed_equality hν,O.measured_energy,O.area_invariant,
    SkyMomentum.pair_eq (measured_cont S.fitted_smooth _) O.unit,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),ht,Real.sinh_zero,Real.cosh_zero,
    one_mul,zero_mul, add_zero]
  exact (S.fixed_equality hν).mpr h

/-- A sharp family for every positive pair of scales. The witness includes
the smooth solution defining the FG metric, the physical finite strips,
and one common affine gauge for the limiting rigidity theorem. -/
theorem witness {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ∃ (U : Solution (parameter L a)) (D : Exhaustion (U.atlas hL) a) (O : Observer),
      (U.data hL).IsNull ∧
      (∀ᶠ z in 𝓝[>] 0, LastCut.Compatible (U.atlas hL) z a
        (strip ha U z) 0 0 (pressure ha hL U z)) ∧
      (∀ n, D.sheet n = finite ha hL U (D.z n)) ∧
      AtRest (U.data hL) a O ∧
      (∃ C : Clock (D.boosted O), Nonempty (Gauge C)) ∧
      0 < (U.data hL).boundaryEnergy ∧
      (U.data hL).boundaryEnergy = mν (1/L^2) a ∧ (U.data hL).boundaryDipole = 0 ∧
      (U.data hL).boundaryEnergy =
        Real.sqrt (‖(U.data hL).boundaryDipole‖ ^ 2 + mν (1/L^2) a ^ 2) ∧
      SchwarzschildLimit (D.boosted O) a (1/L^2) := by
  obtain ⟨U⟩ := solution (parameter L a)
  obtain ⟨D,hD⟩ := exhaustion ha hL U
  obtain ⟨O,hO⟩ := at_rest (U.data hL) a
  have ht : O.t = 0 := Real.sinh_eq_zero.mp (by
    rw [hO.rapidity,dipole_eq ha,norm_zero,zero_div])
  have h (n : ℕ) : (D.boosted O n).SchwarzschildData (U.data hL).nu := by
    rw [Exhaustion.boosted,hD]
    exact observed_radial (U.data hL).nu_pos.le (radial ha hL U _) ht
  let G := gauge h (D.boosted_area O)
  have hE := saturates ha hL U
  have hd := D.boundary (U.null hL) ha hO G
  exact ⟨U,D,O,U.null hL,compatible ha hL U,hD,hO,⟨_,⟨G⟩⟩,
    (norm_nonneg _).trans_lt hd.2.1, exterior_mass hL U,dipole_eq ha hL U,hE,
    hd.2.2.2.mp hE⟩

end Static

end NullPenrose.Uniformization.FG
end
