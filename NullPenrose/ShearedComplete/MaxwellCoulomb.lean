module

public import NullPenrose.ShearedComplete.MaxwellField
public import NullPenrose.Restart.Discard

/-!
# The Coulomb tail determined by the two pullbacks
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

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Field

variable (D : Field) (S : Physical)

/-- Pull back an incoming density to the terminal graph. -/
def trace (p : Screen.Base → ℝ) (v : Screen.Base → V3) (x : V3) :=
  density S p (S.T x) x + fderiv ℝ S.T x (current v (S.T x) x)

theorem trace_eq (p : Screen.Base → ℝ) (v : Screen.Base → V3) (ω : Angle) :
    trace S p v (sky ω) = onGraph S.T (density S p) (current v) ω := by
  unfold trace onGraph
  rw [← angular_tangent _ _ (current_tan ..)]
  rfl

def ge : V3 → ℝ := trace S D.p (D.star S)
def gm : V3 → ℝ := trace S D.b D.t
def H (x : V3) := D.ge S x ^ 2 + D.gm S x ^ 2

theorem continuous_trace {p : Screen.Base → ℝ} {v : Screen.Base → V3}
    (hp : Continuous p) (hv : ContDiff ℝ 2 v) : Continuous (trace S p v) := by
  have hT := S.time.continuous.prodMk continuous_id'
  have hc : ContDiff ℝ 2 (uncurry (current v)) := Horizon.cross_smooth hv contDiff_snd
  exact ((S.q_C2.continuous.mul hp).comp hT).add
    ((S.time.continuous_fderiv (by norm_num)).clm_apply (hc.continuous.comp hT))

def A : Current where
  star := D.star S
  outside z := D.H S z.2 / (z.1+S.u z.2)^4
  electric z := if z.1 < S.T z.2 then D.p z else D.ge S z.2 / (z.1+S.u z.2)^2
  smooth := D.smooth_star S

theorem coulomb : (D.A S).Coulomb S (D.H S) := by
  refine ⟨?_,fun ω => add_nonneg (sq_nonneg _) (sq_nonneg _),fun ω s _ => ?_⟩
  · exact ((continuous_trace S D.hp (D.smooth_star S)).pow 2).add
      ((continuous_trace S D.hb D.ht).pow 2)
  · rw [S.radius ω]
    rfl

def Q := ∫ ω, density S D.p 0 (sky ω) ∂skyProb
def magneticCharge := ∫ ω, density S D.b 0 (sky ω) ∂skyProb

theorem level_eq (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    (S.X ω).r s ^ 2 * (D.A S).electric (s,sky ω) =
      closedLevel S.T (density S D.p) (current (D.star S)) s ω := by
  simp only [A,closedLevel,← show (S.X ω).T = S.T (sky ω) from S.graph ω]
  split
  next h => exact congrArg (· * D.p (s,sky ω)) (S.q_eq ω ⟨hs,h.le⟩).symm
  next h =>
    have ht := le_of_not_gt h
    have hr := (S.X ω).r_pos hs
    rw [ge,trace_eq,← show (S.X ω).u = S.u (sky ω) from S.radius ω,
      ← (S.X ω).r_tail ht]
    field_simp

theorem measurable_electric (s : ℝ) :
    Measurable fun ω => (D.A S).electric (s,sky ω) := by
  have hg := continuous_trace S D.hp (D.smooth_star S)
  have ht := S.time.continuous.comp continuous_nVec
  exact Measurable.ite (measurableSet_lt measurable_const ht.measurable)
    (D.hp.comp (continuous_const.prodMk continuous_nVec)).measurable
    ((hg.comp continuous_nVec).measurable.div
      ((continuous_const.add (S.delay.continuous.comp continuous_nVec)).pow 2).measurable)

theorem conserved (h : D.Equations S) (s : ℝ) (hs : 0 ≤ s) :
    (∫ ω, (S.X ω).r s ^ 2 * (D.A S).electric (s,sky ω) ∂skyProb) = D.Q S := by
  simp only [D.level_eq S _ hs]
  exact (D.electric_flux S h).level hs

def B (z : Screen.Base) :=
  if z.1 < S.T z.2 then D.b z else D.gm S z.2 / (z.1+S.u z.2)^2

theorem magnetic_level_eq (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    (S.X ω).r s ^ 2 * D.B S (s,sky ω) =
      closedLevel S.T (density S D.b) (current D.t) s ω := by
  simp only [B,closedLevel,← show (S.X ω).T = S.T (sky ω) from S.graph ω]
  split
  next h => exact congrArg (· * D.b (s,sky ω)) (S.q_eq ω ⟨hs,h.le⟩).symm
  next h =>
    have ht := le_of_not_gt h
    have hr := (S.X ω).r_pos hs
    rw [gm,trace_eq,← show (S.X ω).u = S.u (sky ω) from S.radius ω,
      ← (S.X ω).r_tail ht]
    field_simp

theorem conserved_magnetic (h : D.Equations S) (s : ℝ) (hs : 0 ≤ s) :
    (∫ ω, (S.X ω).r s ^ 2 * D.B S (s,sky ω) ∂skyProb) = D.magneticCharge S := by
  simp only [D.magnetic_level_eq S _ hs]
  exact (D.magnetic_flux S h).level hs

theorem outside_energy (ω : Angle) (s : ℝ) (hs : (S.X ω).T ≤ s) :
    (D.A S).outside (s,sky ω) =
      (D.A S).electric (s,sky ω)^2 + D.B S (s,sky ω)^2 := by
  simp only [A,H,B,← show (S.X ω).T = S.T (sky ω) from S.graph ω,
    ite_eq_right hs.not_gt]
  rw [div_pow,div_pow,← pow_mul,← add_div]

theorem electric_le (h : D.Equations S) (ω : Angle) (s : ℝ) (hs : 0 ≤ s) :
    (D.A S).electric (s,sky ω)^2 ≤ (D.A S).e S 0 ω s := by
  rw [Current.e,zero_add]
  split
  next ht =>
    have he : (D.A S).electric (s,sky ω) = D.p (s,sky ω) := by
      simp only [A,← show (S.X ω).T = S.T (sky ω) from S.graph ω,ite_eq_left ht]
    rw [he]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (sub_nonneg.mp (h.dec ω s ⟨hs,ht.le⟩).2.1)
  next ht =>
    rw [outside_energy _ _ _ _ (le_of_not_gt ht)]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem electric (h : D.Equations S) : (D.A S).Electric S (D.Q S) :=
  ⟨fun s _ => D.measurable_electric S s,D.electric_le S h,D.conserved S h⟩

end Field

end Maxwell

end RN


end

end NullPenrose.ShearedFit
