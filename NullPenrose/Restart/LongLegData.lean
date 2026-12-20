module

public import NullPenrose.Restart.LongLegCurvature
public import NullPenrose.Restart.CornerStereoCross

/-!
# The smooth radial data of (E1) in both null charts
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

/-- One smooth function of angle, represented in both charts. -/
structure Angular where
  val : Bool → Coord → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (val i)
  fixed : ∀ i p q, p 2 = q 2 → p 3 = q 3 → val i p = val i q
  overlap : ∀ {i j p}, p ∈ Stereo.domain i j → val j (Φ i j p) = val i p

instance : CoeFun Angular fun _ => Bool → Coord → ℝ := ⟨Angular.val⟩

theorem Angular.radial (F : Angular) (i : Bool) (p : Coord) (t : ℝ) :
    F i (update p 0 t) = F i p := F.fixed _ _ _ (by simp) (by simp)

/-- Ambient smoothness is used only on the unit sphere. -/
def Angular.ofSphere (f : Direction → ℝ) (hf : ∀ n, n ⬝ᵥ n = 1 → ContDiffAt ℝ ∞ f n) :
    Angular where
  val i p := f (chart (pole i) p).2.2
  smooth i := contDiff_iff_contDiffAt.mpr fun p =>
    (hf _ (stereo_unit (pole_sq i) (p 2) (p 3))).comp p
      (chart_smooth (pole i)).snd.snd.contDiffAt
  fixed i p q h k := by simp [chart,h,k]
  overlap h := by rw [same_event h]

/-- The auxiliary lower corner has radius r₀. The cut with vanishing
transverse radiation is at R. -/
structure Data where
  r₀ : ℝ
  positive : 0 < r₀
  R : ℝ
  ν : ℝ
  G : Angular
  M : Angular

namespace Data

variable (D : Data)

/-- An extension away from the initial strip avoids poles at the affine
origin. Throughout the strip the radial variable is exactly r₀ + v. -/
def r (v : ℝ) := D.r₀ + Real.smoothTransition ((4*v+3*D.r₀)/D.r₀)*v

def interval : Set ℝ := Ioi (-D.r₀/2)

theorem zero : 0 ∈ D.interval := by
  have := D.positive
  exact show -D.r₀/2 < 0 by linarith

theorem r_pos (v : ℝ) : 0 < D.r v := by
  have hp := D.positive
  unfold r
  by_cases hn : 4*v+3*D.r₀ ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hn hp.le),zero_mul,add_zero]
    exact hp
  rcases le_total 0 v with hv|hv
  · exact add_pos_of_pos_of_nonneg hp (mul_nonneg (Real.smoothTransition.nonneg _) hv)
  have h := mul_le_mul_of_nonpos_right
    (Real.smoothTransition.le_one ((4*v+3*D.r₀)/D.r₀)) hv
  linarith

theorem r_smooth : ContDiff ℝ ∞ D.r :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).div_const _)).mul contDiff_id)

theorem r_eq {v : ℝ} (hv : v ∈ D.interval) : D.r v = D.r₀ + v := by
  change -D.r₀/2 < v at hv
  rw [r,Real.smoothTransition.one_of_one_le ((one_le_div D.positive).mpr (by linarith)),one_mul]

theorem r_zero : D.r 0 = D.r₀ := by rw [D.r_eq D.zero,add_zero]

theorem r_deriv {v : ℝ} (hv : v ∈ D.interval) : HasDerivAt D.r 1 v := by
  apply ((hasDerivAt_id' v).const_add D.r₀).congr_of_eventuallyEq
  exact (isOpen_Ioi.eventually_mem hv).mono fun _ hx => D.r_eq hx

def A (i : Bool) (p : Coord) :=
  1 - D.M i p / D.r (p 0) + (D.G i p)^2 / D.r (p 0)^2 + D.ν * D.r (p 0)^2

def trace (i : Bool) (p : Coord) := -D.A i p / D.r (p 0)
def P (i : Bool) (p : Coord) := D.G i p / D.r (p 0)^2
def η (i : Bool) (p : Coord) (k : Index) :=
  (1 / D.r (p 0) - 1 / D.R) * pd k (D.G i) p / 2

def transverse (i : Bool) (p : Coord) :=
  -D.r (p 0) + D.M i p - (D.G i p)^2 / D.r (p 0) - D.ν * D.r (p 0)^3

def height (i : Bool) (p : Coord) :=
  (D.r (p 0)^2 + p 1 * D.transverse i p) * σ (p 2) (p 3)^2

def metric (i : Bool) (p : Coord) : Mat := metricTable 0 (D.height i p)

def normal (i : Bool) (p : Coord) : Coord :=
  ![-D.P i p,0,D.η i p 2,D.η i p 3]

def potential (i : Bool) (p : Coord) : Coord := p 1 • D.normal i p

theorem transverse_eq (i : Bool) (p : Coord) :
    D.transverse i p = D.trace i p * D.r (p 0)^2 := by
  have hr := D.r_pos (p 0)
  rw [transverse,trace,A]
  field_simp
  ring

variable (i : Bool)

theorem radius_smooth : ContDiff ℝ ∞ (fun p : Coord => D.r (p 0)) :=
  D.r_smooth.comp (contDiff_apply ℝ (fun _ : Index => ℝ) (0 : Index))

theorem transverse_smooth : ContDiff ℝ ∞ (D.transverse i) := by
  have h := D.radius_smooth
  exact ((h.neg.add (D.M.smooth i)).sub
    (((D.G.smooth i).pow 2).div h (fun p => (D.r_pos _).ne'))).sub
    (contDiff_const.mul (h.pow 3))

theorem height_smooth : ContDiff ℝ ∞ (D.height i) :=
  ((D.radius_smooth.pow 2).add
    ((contDiff_apply ℝ (fun _ : Index => ℝ) (1 : Index)).mul (D.transverse_smooth i))).mul
    (Stereo.scale_smooth.pow 2)

theorem metric_smooth : matrixSmooth (D.metric i) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [metric,metricTable] <;>
    first | exact contDiff_const | exact D.height_smooth i

theorem symmetric (p : Coord) : (D.metric i p).IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [metric,metricTable]

theorem P_smooth : ContDiff ℝ ∞ (D.P i) :=
  (D.G.smooth i).div (D.radius_smooth.pow 2) fun _ => pow_ne_zero 2 (D.r_pos _).ne'

theorem eta_smooth (k : Index) : ContDiff ℝ ∞ (fun p => D.η i p k) :=
  (((contDiff_const.div D.radius_smooth (fun _ => (D.r_pos _).ne')).sub contDiff_const).mul
    (pd_smooth (D.G.smooth i) k)).div_const 2

theorem normal_smooth : ContDiff ℝ ∞ (D.normal i) := by
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact (D.P_smooth i).neg
  · exact contDiff_const
  · exact D.eta_smooth i 2
  · exact D.eta_smooth i 3

theorem potential_smooth : ContDiff ℝ ∞ (D.potential i) :=
  (contDiff_apply ℝ (fun _ : Index => ℝ) (1 : Index)).fun_smul (D.normal_smooth i)

end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
