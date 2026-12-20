module

public import NullPenrose.ShearedComplete.PolarLaw
public import NullPenrose.Characteristic.ShearedSeam

/-!
# Attaching the vacuum end

The graph determines the connection jump and the vacuum momentum equation
determines every later value. A constant continuation below the graph gives
the right trace a global continuous representative with positive denominator.
The only matter fields occur on the original compact segment.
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

namespace Polar

variable (S : Polar)

/-- A positive extension of the graph radius constructed independently of the fit. -/
def radiusShape : Shape where
  T x := S.T x + S.u x
  D := S.D
  time := S.time.add S.delay
  positive _ hx := add_pos (S.positive _ hx) (S.upos _ hx)
  smooth := S.smooth

def capRadius : V3 → ℝ := S.radiusShape.τ

lemma cap_C2 : ContDiff ℝ 2 S.capRadius := S.radiusShape.smooth_τ

lemma cap_pos (x : V3) : 0 < S.capRadius x := S.radiusShape.τ_pos x

lemma cap_eq {x : V3} (hx : x ∈ S2) : S.capRadius x = S.T x + S.u x :=
  S.radiusShape.τ_eq hx

end Polar

namespace Physical

variable (S : Physical)

/-- Outer connection at the graph. -/
def outerTrace (x : V3) : V3 :=
  S.W (S.T x) x - (1 / S.capRadius x) • Screen.trans (S.D (S.T x) x) (tgrad S.T x)

/-- Vacuum solution, continued below the graph by its right trace. -/
def tail (s : ℝ) (x : V3) : V3 :=
  let d := max (s - S.T x) 0
  (1 / (d + S.capRadius x)^2) •
    (S.capRadius x ^ 2 • S.outerTrace x - d • tgrad S.u x)

/-- Finite fields completed by the graph jump and the round vacuum solution. -/
def fields : Fields where
  W := S.W
  Wout := S.tail
  Jm s x := if s ≤ S.T x then S.Jm s x else 0
  e s x := if s ≤ S.T x then S.e s x else 0

lemma trace_C1 : ContDiff ℝ 1 S.outerTrace := by
  have hc := (S.time.prodMk contDiff_id).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  exact (S.hW.comp hc).sub
    ((contDiff_const.div (S.cap_C2.of_le (by norm_num)) (fun x => (S.cap_pos x).ne')).smul
    (Screen.trans_smooth ((S.smooth.of_le (by norm_num)).comp hc) (contDiff_tgrad S.time)))

lemma tail_at_graph (x : V3) : S.tail (S.T x) x = S.outerTrace x := by
  simp only [tail, sub_self, max_self, zero_add, zero_smul, sub_zero, smul_smul]
  rw [one_div, inv_mul_cancel₀ (pow_ne_zero 2 (S.cap_pos x).ne'), one_smul]

lemma tail_cont : Continuous S.tail.uncurry := by
  have hd : Continuous (fun p : Base => max (p.1 - S.T p.2) 0) :=
    (continuous_fst.sub (S.time.continuous.comp continuous_snd)).max continuous_const
  have hr : Continuous (fun p : Base => S.capRadius p.2) :=
    S.cap_C2.continuous.comp continuous_snd
  have hp (z : Base) : 0 < max (z.1 - S.T z.2) 0 + S.capRadius z.2 :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) (S.cap_pos _)
  exact (continuous_const.div ((hd.add hr).pow 2) (fun z => pow_ne_zero 2 (hp z).ne')).smul
    (((hr.pow 2).smul (S.trace_C1.continuous.comp continuous_snd)).sub
      (hd.smul ((contDiff_tgrad S.delay).continuous.comp continuous_snd)))

theorem smooth_fields : Smooth S.T S.u S.D S.fields where
  time := S.time
  delay := S.delay
  coframe := S.smooth
  torsion := S.hW
  trace := by
    change ContDiff ℝ 1 (fun x => S.tail (S.T x) x)
    simp_rw [S.tail_at_graph]
    exact S.trace_C1
  matter := by
    have hc : Continuous (fun p : ℝ × ℝ × ℝ => S.e p.1 (nVec p.2.1 p.2.2)) :=
      S.he.comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))
    exact hc.continuousOn.congr (fun _ hp => ite_eq_left hp.2)
  vacuum _ _ _ hs := ite_eq_right hs.not_ge

lemma energy_measurable : Measurable S.fields.e.uncurry :=
  Measurable.ite (measurableSet_le measurable_fst (S.time.continuous.measurable.comp
    measurable_snd)) S.he.measurable measurable_const

lemma compact_bound : ∃ H C : ℝ, 0 ≤ C ∧ (∀ x ∈ S2, S.T x ≤ H) ∧
    ∀ z ∈ Icc 0 H ×ˢ S2, S.q z * S.e z.1 z.2 ≤ C := by
  obtain ⟨H,hH⟩ := isCompact_S2.exists_bound_of_continuousOn S.time.continuous.continuousOn
  have hc : Continuous (fun z : Base => S.q z * S.e z.1 z.2) := S.q_C2.continuous.mul S.he
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := H)).prod isCompact_S2
    |>.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨H,max C 0,le_max_right _ _,fun x hx => (le_abs_self _).trans (hH _ hx),
    fun z hz => (le_abs_self _).trans ((hC z hz).trans (le_max_left _ _))⟩

variable (Q : Trial)

lemma density_inner (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    S.fields.energyDensity (S.comparison Q) ω s =
    S.q (s,nVec ω.1 ω.2) * S.e s (nVec ω.1 ω.2) := by
  have ht := hs.2
  rw [S.graph] at ht
  rw [Fields.energyDensity, Dt_eq, ← ((S.comparison Q).ray ω).X.r_sq hs.1,
    S.comparison_radius, S.q_eq ω hs]
  exact congrArg (_ * ·) (ite_eq_left ht)

lemma energy_outer (ω : ℝ × ℝ) {s : ℝ} (hs : (S.X ω).T < s) :
    S.fields.energy ω s = 0 := by
  rw [S.graph] at hs
  exact ite_eq_right hs.not_ge

theorem end_bound :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ s, 0 < s → ∀ ω, S.fields.energyDensity (S.comparison Q) ω s ≤ g s := by
  obtain ⟨H,C,hC,hH,h⟩ := S.compact_bound
  let g := (Icc (0:ℝ) H).indicator fun _ => C
  have hi : Integrable g :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine ⟨g,hi.integrableOn,?_⟩
  intro s hs ω
  have hx : nVec ω.1 ω.2 ∈ S2 := nVec_dot_self _ _
  by_cases ht : s ≤ (S.X ω).T
  · have hm : s ∈ Icc 0 H := ⟨hs.le,ht.trans ((S.graph ω).le.trans (hH _ hx))⟩
    rw [S.density_inner Q ω ⟨hs.le,ht⟩, show g s = C from indicator_of_mem hm _]
    exact h (s,_) ⟨hm,hx⟩
  · rw [Fields.energyDensity, S.energy_outer ω (lt_of_not_ge ht), mul_zero]
    exact indicator_nonneg (fun _ _ => hC) _

lemma tail_eq {s : ℝ} {x : V3} (hx : x ∈ S2) (hs : S.T x ≤ s) :
    S.tail s x = (1 / (s + S.u x)^2) •
      ((S.T x + S.u x)^2 • S.outerTrace x - (s - S.T x) • tgrad S.u x) := by
  simp only [tail, max_eq_left (sub_nonneg.mpr hs), S.cap_eq hx,
    show s - S.T x + (S.T x + S.u x) = s + S.u x by ring]

lemma outer_eq (ω : ℝ × ℝ) {s : ℝ} (hs : (S.X ω).T ≤ s) (i : Fin 2) :
    let G := S.comparison Q
    S.fields.outer G ω s i =
      (((S.X ω).T + (S.X ω).u)^2 * S.fields.outer G ω (S.X ω).T i -
        (s - (S.X ω).T) * G.slopeU ω i) / (s + (S.X ω).u)^2 := by
  let x := nVec ω.1 ω.2
  let G := S.comparison Q
  dsimp only
  rw [S.graph] at hs ⊢
  rw [S.radius]
  change S.tail s x ⬝ᵥ G.Uhat ω i =
    ((S.T x + S.u x)^2 * (S.tail (S.T x) x ⬝ᵥ G.Uhat ω i) -
      (s - S.T x) * fderiv ℝ S.u x (G.Uhat ω i)) / (s + S.u x)^2
  rw [S.tail_eq (nVec_dot_self _ _) hs, S.tail_at_graph, smul_dotProduct, sub_dotProduct,
    smul_dotProduct, smul_dotProduct, tgrad_dot_tan (Screen.tangent (G.basis ω) i)]
  simp only [smul_eq_mul]
  ring

lemma trace (ω : ℝ × ℝ) (i : Fin 2) :
    let G := S.comparison Q
    ((G.ray ω).X.T + (G.ray ω).X.u) *
      (S.fields.outer G ω (G.ray ω).X.T i - S.fields.angular G ω (G.ray ω).X.T i) =
    jump (G.ray ω) 0 i * G.slopeT ω 0 + jump (G.ray ω) 1 i * G.slopeT ω 1 := by
  let x := nVec ω.1 ω.2
  let G := S.comparison Q
  dsimp only
  rw [G.jump_applied, G.graph, G.radius]
  change (S.T x + S.u x) *
    (S.tail (S.T x) x ⬝ᵥ G.Uhat ω i - S.W (S.T x) x ⬝ᵥ G.Uhat ω i) =
    -(tgrad S.T x ⬝ᵥ S.D (S.T x) x (G.Uhat ω i))
  rw [← S.cap_eq (nVec_dot_self _ _), S.tail_at_graph, outerTrace, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, Screen.trans_dot, dotProduct_comm (tgrad S.T x)]
  field_simp [(S.cap_pos x).ne']
  ring

end Physical


end

end NullPenrose.ShearedFit
