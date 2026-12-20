module

public import NullPenrose.Characteristic.SpinGraphJet

/-!
# Transverse expansion of the terminal graph

For a round unit vector, lift the corresponding great circle on the
graph. The normal contraction of its covariant acceleration is the
second form. Summing in the two angular directions introduces the
fixed-sky Laplacian.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

open Collar (cutDir cutCurve cutVelocity)

namespace Data

variable (D : Data)

def liftedCurve (x a : V3) (t : ℝ) :=
  D.lift (cutCurve D.T x a t) (cutVelocity D.T x a t)

def acceleration (x a : V3) : Spin :=
  proj x (deriv (D.liftedCurve x a) 0) +
    D.spin (D.graph x) (cutDir D.T x a) (D.liftedCurve x a 0)

def graphForm (x a : V3) : ℝ := -flat (D.acceleration x a) (D.N x)

def graphExpansion (θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  (D.graphForm x (eθ θ φ) + D.graphForm x (eφ θ φ)) / D.R x ^ 2

lemma lifted_zero {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) :
    D.liftedCurve x a 0 = (D.slope x ⬝ᵥ a, 0, D.R x • a) := by
  rw [liftedCurve, Collar.cutVelocity_zero, cutCurve, gc_zero]
  exact D.graph_lift hx ha

lemma lifted_curve {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1)
    (t : ℝ) :
    D.liftedCurve x a t =
      let y := gc x a t
      let b := -sin t • x + cos t • a
      (D.slope y ⬝ᵥ b, 0, D.R y • b) := by
  have hxx : x ⬝ᵥ x = 1 := hx
  have hxa := (dotProduct_comm x a).trans ha
  have ht : (-sin t • x + cos t • a) ⬝ᵥ gc x a t = 0 := by
    simp only [gc, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hxx, ha, hxa, hu]
    ring
  exact D.graph_lift (gc_unit hx hu hxa t) ht

lemma lifted_deriv {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    deriv (D.liftedCurve x a) 0 =
      (fderiv ℝ D.slope x a ⬝ᵥ a, 0,
        D.R x • (-x) + (tgrad D.R x ⬝ᵥ a) • a) := by
  have hk := (D.slope_C1.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x a) (gc_zero x a).symm
  have hr := ((D.size.differentiable (by norm_num)) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x a) (gc_zero x a).symm
  have ht := hasDerivAt_gc' x a 0
  have h := (hasDerivAt_dot hk ht).prodMk
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hr.smul ht))
  rw [tgrad_dot_tan ha]
  exact ((h.congr_of_eventuallyEq (Eventually.of_forall (D.lifted_curve hx ha hu))).congr_deriv
    (by simp [gc_zero, dotProduct_neg, D.slope_tan hx])).deriv

lemma derivative_projection {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0)
    (hu : a ⬝ᵥ a = 1) :
    proj x (deriv (D.liftedCurve x a) 0) =
      (fderiv ℝ D.slope x a ⬝ᵥ a, 0, (tgrad D.R x ⬝ᵥ a) • a) := by
  have hxx : tangentMap x x = 0 := by
    simp [tangentMap_apply, tproj, show x ⬝ᵥ x = 1 from hx]
  have ha' : tangentMap x a = a := (tangentMap_apply _ _).trans (Screen.proj_eq ha)
  simp only [D.lifted_deriv hx ha hu, proj, ← tangentMap_apply, map_add, map_smul, map_neg,
    ha', hxx, neg_zero, smul_zero, zero_add]

lemma acceleration_eq {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0)
    (hu : a ⬝ᵥ a = 1) :
    let z := D.graph x
    let k := D.slope x
    let r := D.R x
    D.acceleration x a =
      (fderiv ℝ D.slope x a ⬝ᵥ a + 2 * (D.W z ⬝ᵥ a) * (k ⬝ᵥ a) +
        r ^ 2 * (D.transShape z a ⬝ᵥ a),
       r * (D.V z a ⬝ᵥ a),
       (tgrad D.R x ⬝ᵥ a) • a + (k ⬝ᵥ a) • D.V z a +
        (r * D.eta z a) • crossProduct x a) := by
  have hw : D.w (D.graph x) ⬝ᵥ D.R x • a = D.W (D.graph x) ⬝ᵥ a :=
    (D.graph_frame hx ha) ▸ D.w_dot (D.graph_point hx) (v := a) ha
  rw [dotProduct_smul, smul_eq_mul] at hw
  have ht : D.twist (D.graph x) ⬝ᵥ a = D.W (D.graph x) ⬝ᵥ a := tproj_dot_tan ha _
  rw [acceleration, D.derivative_projection hx ha hu, D.lifted_zero hx ha]
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [spin, Prod.fst_add, h, G, cutDir, D.graph_frame hx ha, map_smul, ht,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, slope]
    linear_combination (tgrad D.T x ⬝ᵥ a) * hw
  · simp only [spin, Prod.fst_add, Prod.snd_add, F, cutDir, zero_smul, sub_zero,
      dotProduct_smul, smul_eq_mul]
    ring
  · simp only [spin, Prod.snd_add, F, cutDir, zero_smul, sub_zero, add_zero,
      show (D.graph x).2 = x from rfl, map_smul, slope]
    module

lemma graphForm_eq {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    let z := D.graph x
    let k := D.slope x
    let r := D.R x
    D.graphForm x a =
      fderiv ℝ D.slope x a ⬝ᵥ a + 2 * (D.W z ⬝ᵥ a) * (k ⬝ᵥ a) +
        r ^ 2 * (D.transShape z a ⬝ᵥ a) +
        (k ⬝ᵥ k) / (2 * r) * (D.V z a ⬝ᵥ a) -
        (tgrad D.R x ⬝ᵥ a) * (k ⬝ᵥ a) / r -
        (k ⬝ᵥ a) * (D.V z a ⬝ᵥ k) / r +
        D.eta z a * (crossProduct x k ⬝ᵥ a) := by
  rw [graphForm, D.acceleration_eq hx ha hu]
  simp only [Collar.Fields.flat, N, dotProduct_smul, add_dotProduct,
    smul_dotProduct, smul_eq_mul, turn_skew x a, dotProduct_comm a]
  field_simp [(D.hR _ hx).ne']
  ring

lemma spin_trace {x u v : V3} (F : Frame u v x) :
    D.eta (D.graph x) u * (crossProduct x (D.slope x) ⬝ᵥ u) +
    D.eta (D.graph x) v * (crossProduct x (D.slope x) ⬝ᵥ v) =
      D.H (D.graph x) ⬝ᵥ D.slope x := by
  rw [eta, eta, show (D.graph x).2 = x from rfl, turn_left F, turn_left F,
    turn_right F, turn_right F, F.dot_eq (D.H _) (D.slope _), D.slope_tan F.hxx]
  ring

lemma V_trace {x u v : V3} (F : Frame u v x) :
    (D.slope x ⬝ᵥ u) * (D.V (D.graph x) u ⬝ᵥ D.slope x) +
    (D.slope x ⬝ᵥ v) * (D.V (D.graph x) v ⬝ᵥ D.slope x) =
    D.V (D.graph x) (D.slope x) ⬝ᵥ D.slope x := by
  conv_rhs =>
    lhs
    rw [decompose F (D.slope_tan F.hxx)]
  simp only [map_add, map_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem form_pair {x u v : V3} (F : Frame u v x) :
    D.graphForm x u + D.graphForm x v =
      D.R x ^ 2 * D.p (D.graph x) +
      (fderiv ℝ D.slope x u ⬝ᵥ u + fderiv ℝ D.slope x v ⬝ᵥ v +
        2 * (D.slope x ⬝ᵥ D.W (D.graph x)) - D.slope x ⬝ᵥ D.slope x / D.R x) := by
  rw [D.graphForm_eq F.hxx F.hux F.hu, D.graphForm_eq F.hxx F.hvx F.hv]
  have ht := D.graph_trace F.hxx
  rw [Screen.tr_eq F] at ht
  have hp : D.p (D.graph x) =
      D.transShape (D.graph x) u ⬝ᵥ u + D.transShape (D.graph x) v ⬝ᵥ v := Screen.tr_eq F _
  have h := D.graph_flux_dot F (D.slope x)
  rw [F.dot_eq (tgrad D.R x) (D.slope x), D.slope_tan F.hxx] at h
  rw [hp, F.dot_eq (D.slope x) (D.W _), D.slope_tan F.hxx]
  have hr := (D.hR x F.hxx).ne'
  linear_combination (norm := (field_simp; ring))
    (D.slope x ⬝ᵥ D.slope x) / (2 * D.R x) * ht -
    (1 / D.R x) * D.V_trace F + D.spin_trace F + (1 / D.R x) * h

theorem graphExpansion_eq (θ φ : ℝ) :
    let x := nVec θ φ
    D.graphExpansion θ φ = D.p (D.graph x) +
      (lapS D.T θ φ + 2 * (D.slope x ⬝ᵥ D.W (D.graph x)) -
        D.slope x ⬝ᵥ D.slope x / D.R x) / D.R x ^ 2 := by
  dsimp only [graphExpansion]
  rw [D.form_pair (frameS θ φ), lapS_div D.time, add_div,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (D.hR _ (nVec_dot_self _ _)).ne')]
  rfl

namespace Admissible

variable {D} {ν : ℝ} (h : D.Admissible ν)

lemma pg_eq (θ φ : ℝ) :
    h.physical.fitted.pg ν θ φ = D.graphExpansion θ φ := by
  let K := h.physical.fitted
  let x := nVec θ φ
  have hr : K.R x = D.R x := D.radius_eq (nVec_dot_self _ _)
  have hp : K.levelP ν (K.T x) θ φ = D.p (D.graph x) :=
    h.levelP θ φ ⟨(D.hT x (nVec_dot_self _ _)).le,le_rfl⟩
  rw [D.graphExpansion_eq]
  dsimp only [FittedMomentumCone.pg, FittedMomentumCone.wk, GraphCoframe.k2]
  erw [hp, hr]
  change D.p (D.graph x) + (lapS D.T θ φ +
    2 * D.R x ^ 2 * (D.slope x ⬝ᵥ D.W (D.graph x) / D.R x ^ 2) -
    D.slope x ⬝ᵥ D.slope x / D.R x) / D.R x ^ 2 = _
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (D.hR x (nVec_dot_self _ _)).ne')]

end Admissible

end Data

end Horizon

end

end NullPenrose.ShearedFit
