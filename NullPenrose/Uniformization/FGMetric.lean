module

public import NullPenrose.Uniformization.FGMatrix

/-!
# The graph metric in Fefferman–Graham gauge

The free data are the smooth coefficients of the compact metric and the
arriving graph. Nullity is the existence of a nonzero radical of the actual
pullback metric. The physical metric has exactly the same condition.
The angular extension includes a decoupled round radial direction so that
one nonsingular matrix inverse covers the sphere.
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

open Matrix

/-- Compact cylinder coordinates (z,t,x), with physical angles restricted to
the unit sphere. -/
abbrev Cyl := ℝ × ℝ × V3

/-- The free coefficient of z³ includes its smooth higher-order remainder.
On the wall it is the manuscript's H. Only the trace relation at t₀ is
needed. Tangency imposes the intrinsic sphere components in ambient axes. -/
structure Data where
  L : ℝ
  t₀ : ℝ
  φ : Scalar
  tt : Cyl → ℝ
  ta : Cyl → V3
  aa : Cyl → Mat
  length : 0 < L
  graph : Regular φ
  arrival : ∀ x, φ (wall x) = t₀
  tt_smooth : ∀ x : Sph, ContDiffAt ℝ ∞ tt (0,t₀,pt x)
  ta_smooth : ∀ i (x : Sph), ContDiffAt ℝ ∞ (fun c => ta c i) (0,t₀,pt x)
  aa_smooth : ∀ i j (x : Sph), ContDiffAt ℝ ∞ (fun c => aa c i j) (0,t₀,pt x)
  mixed_tan : ∀ z t (x : Sph), pt x ⬝ᵥ ta (z,t,pt x) = 0
  angular_tan : ∀ z t (x : Sph), aa (z,t,pt x) *ᵥ pt x = 0
  symm : ∀ z t (x : Sph), (aa (z,t,pt x)).IsSymm
  trace : ∀ x : Sph, Matrix.trace (aa (0,t₀,pt x)) = tt (0,t₀,pt x)

def minus (z : ℝ) : ℝ := 1 - z ^ 2 / 4
def plus (z : ℝ) : ℝ := 1 + z ^ 2 / 4

lemma regular_minus : Regular (fun p => minus p.1) := Regular.smooth (by unfold minus; fun_prop)
lemma regular_plus : Regular (fun p => plus p.1) := Regular.smooth (by unfold plus; fun_prop)

lemma minus_at_wall (x : Sph) : minus (wall x).1 = 1 := by simp [wall,cut,minus]
lemma plus_at_wall (x : Sph) : plus (wall x).1 = 1 := by simp [wall,cut,plus]

namespace Data

variable (A : Data)

/-- The embedding of the graph into the cylinder variables. -/
def atGraph (p : X) : Cyl := (p.1, A.φ p, p.2)

/-- Tangential differential of the graph function. -/
def tilt (p : X) : V3 := fun i => da i A.φ p

/-- Coefficients of g_z, with a round auxiliary radial eigenvalue in the
ambient angular matrix. -/
def gtt (c : Cyl) : ℝ := -(plus c.1)^2 + c.1 ^ 3 * A.tt c
def gta (c : Cyl) : V3 := c.1 ^ 3 • A.ta c
def gaa (c : Cyl) : Mat := (minus c.1)^2 • (1 : Mat) + c.1 ^ 3 • A.aa c

/-- Compact Lorentzian metric dz² + g_z. Ambient vectors represent actual
tangent vectors when their angular parts are perpendicular to x. -/
def metric (c v w : Cyl) : ℝ :=
  v.1 * w.1 + A.gtt c * v.2.1 * w.2.1 +
    v.2.1 * (A.gta c ⬝ᵥ w.2.2) + w.2.1 * (A.gta c ⬝ᵥ v.2.2) +
    v.2.2 ⬝ᵥ A.gaa c *ᵥ w.2.2

/-- The physical metric in the FG gauge. -/
def physical (c v w : Cyl) : ℝ := A.L ^ 2 / c.1 ^ 2 * A.metric c v w

/-- Differential of the graph embedding. -/
def liftGraph (p : X) (u : X) : Cyl :=
  (u.1, dz A.φ p * u.1 + (A.tilt p ⬝ᵥ u.2), u.2)

/-- Degeneracy of the actual pullback metric on tangent directions. -/
def IsNull : Prop :=
  ∀ᶠ p in collar, ∃ u : X, u ≠ 0 ∧ p.2 ⬝ᵥ u.2 = 0 ∧
    ∀ v : X, p.2 ⬝ᵥ v.2 = 0 →
      A.metric (A.atGraph p) (A.liftGraph p v) (A.liftGraph p u) = 0

/-- Mixed coefficient and the compact angular metric on the graph,
in the frame ∂t and Eᵢ = ∂ᵢ + (∂ᵢφ)∂t. -/
def mixed (p : X) : V3 :=
  A.gta (A.atGraph p) + A.gtt (A.atGraph p) • A.tilt p

def Q (p : X) : Mat :=
  A.gaa (A.atGraph p) + vecMulVec (A.tilt p) (A.gta (A.atGraph p)) +
    vecMulVec (A.gta (A.atGraph p)) (A.tilt p) +
    A.gtt (A.atGraph p) • vecMulVec (A.tilt p) (A.tilt p)

/-- Inverse of the compact angular metric with the same radial extension. -/
def inverse (p : X) : Mat := (A.Q p)⁻¹

def shift (p : X) : V3 := A.inverse p *ᵥ A.mixed p
def lapseSq (p : X) : ℝ := A.mixed p ⬝ᵥ A.shift p - A.gtt (A.atGraph p)

def Htt (v : V3) := A.tt (0,A.t₀,v)
def H (p : X) : Mat := A.aa (0,A.t₀,p.2)

lemma atGraph_wall (x : Sph) : A.atGraph (wall x) = (0,A.t₀,pt x) := by
  rw [atGraph, A.arrival]
  rfl

lemma atGraph_smooth (x : Sph) : ContDiffAt ℝ ∞ A.atGraph (wall x) :=
  contDiffAt_fst.prodMk ((A.graph x).prodMk contDiffAt_snd)

lemma on_graph_regular {f : Cyl → ℝ}
    (hf : ∀ x : Sph, ContDiffAt ℝ ∞ f (0,A.t₀,pt x)) :
    Regular (fun p => f (A.atGraph p)) := by
  intro x
  exact (show ContDiffAt ℝ ∞ f (A.atGraph (wall x)) by rw [A.atGraph_wall]; exact hf x).comp
    _ (A.atGraph_smooth x)

lemma boundary_regular {f : Cyl → ℝ}
    (hf : ∀ x : Sph, ContDiffAt ℝ ∞ f (0,A.t₀,pt x)) :
    Regular (fun p => f (0,A.t₀,p.2)) :=
  fun x => (hf x).comp (f := fun p : X => (0,A.t₀,p.2)) (wall x) (by fun_prop)

lemma smooth_H : SmoothTensor A.H := fun i j => A.boundary_regular (A.aa_smooth i j)

lemma smooth_tilt : SmoothVector A.tilt := fun i => A.graph.da i

lemma smooth_gtt : Regular (fun p => A.gtt (A.atGraph p)) :=
  (regular_plus.pow 2).neg.add ((Regular.z.pow 3).mul (A.on_graph_regular A.tt_smooth))

lemma smooth_gta : SmoothVector (fun p => A.gta (A.atGraph p)) :=
  fun i => (Regular.z.pow 3).mul (A.on_graph_regular (A.ta_smooth i))

lemma smooth_gaa : SmoothTensor (fun p => A.gaa (A.atGraph p)) :=
  fun i j => ((regular_minus.pow 2).mul (Regular.const _)).add
    ((Regular.z.pow 3).mul (A.on_graph_regular (A.aa_smooth i j)))

lemma smooth_mixed : SmoothVector A.mixed :=
  fun i => (A.smooth_gta i).add (A.smooth_gtt.mul (A.smooth_tilt i))

lemma smooth_Q : SmoothTensor A.Q := fun i j =>
  (((A.smooth_gaa i j).add ((A.smooth_tilt i).mul (A.smooth_gta j))).add
    ((A.smooth_gta i).mul (A.smooth_tilt j))).add
    (A.smooth_gtt.mul ((A.smooth_tilt i).mul (A.smooth_tilt j)))

lemma tilt_wall (x : Sph) : A.tilt (wall x) = 0 := by
  ext i
  exact da_const_on_sphere ((A.graph x).differentiableAt (by simp))
    (fun y => (A.arrival y).trans (A.arrival x).symm) i

lemma mixed_wall (x : Sph) : A.mixed (wall x) = 0 := by
  simp [mixed, tilt_wall, atGraph_wall, gta]

lemma Q_wall (x : Sph) : A.Q (wall x) = 1 := by
  simp [Q, tilt_wall, atGraph_wall, gta, gaa, minus]

lemma smooth_inverse : SmoothTensor A.inverse := A.smooth_Q.inv A.Q_wall
lemma smooth_shift : SmoothVector A.shift := A.smooth_inverse.mulVec A.smooth_mixed
lemma smooth_lapseSq : Regular A.lapseSq :=
  (A.smooth_mixed.dot A.smooth_shift).sub A.smooth_gtt

lemma gtt_wall (x : Sph) : A.gtt (A.atGraph (wall x)) = -1 := by
  simp [atGraph_wall, gtt, plus]

lemma lapseSq_wall (x : Sph) : A.lapseSq (wall x) = 1 := by
  simp [lapseSq, mixed_wall, gtt_wall]

lemma inverse_wall (x : Sph) : A.inverse (wall x) = 1 := by
  simp [inverse, Q_wall]

lemma Q_positive : ∀ᶠ p in collar, ∀ v : V3, v ≠ 0 → 0 < v ⬝ᵥ A.Q p *ᵥ v :=
  A.smooth_Q.positive A.Q_wall

lemma inverse_positive : ∀ᶠ p in collar, ∀ v : V3, v ≠ 0 → 0 < v ⬝ᵥ A.inverse p *ᵥ v :=
  A.smooth_inverse.positive A.inverse_wall

lemma Q_unit : ∀ᶠ p in collar, IsUnit (A.Q p).det :=
  A.smooth_Q.det_unit A.Q_wall

lemma da_dot {f : Scalar} {p : X} {v : V3} (hv : p.2 ⬝ᵥ v = 0) :
    (fun i => da i f p) ⬝ᵥ v = fderiv ℝ f p (0,v) := by
  have h : ∑ i, v i • ((0,project p.2 (axis i)) : X) = (0,v) := by
    have ha : ∑ i, v i • axis i = v := by
      ext j
      simp [axis, Pi.single_apply, Finset.sum_apply]
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd, ← map_smul]
      rw [← map_sum, ha, project_eq hv]
  rw [dotProduct_comm]
  exact (show ∑ i, v i * da i f p = _ from by
    rw [← h,map_sum]; simp only [map_smul, smul_eq_mul, da])

lemma liftGraph_eq_fderiv {p : X} (hd : DifferentiableAt ℝ A.φ p)
    {u : X} (hu : p.2 ⬝ᵥ u.2 = 0) :
    A.liftGraph p u = fderiv ℝ A.atGraph p u := by
  have h : HasFDerivAt A.atGraph
      ((ContinuousLinearMap.fst ℝ ℝ V3).prod
        ((fderiv ℝ A.φ p).prod (ContinuousLinearMap.snd ℝ ℝ V3))) p :=
    hasFDerivAt_fst.prodMk (hd.hasFDerivAt.prodMk hasFDerivAt_snd)
  rw [h.fderiv]
  have he : u.1 • ((1,0) : X) + (0,u.2) = u := by
    ext <;> simp
  have hd' := congrArg (fderiv ℝ A.φ p) he
  rw [map_add, map_smul, smul_eq_mul, mul_comm] at hd'
  have hv : A.tilt p ⬝ᵥ u.2 = fderiv ℝ A.φ p (0,u.2) := da_dot hu
  rw [liftGraph, hv]
  exact congrArg (fun r => (u.1,r,u.2)) hd'

lemma null_iff_physical : A.IsNull ↔ ∀ᶠ p in collar,
    ∃ u : X, u ≠ 0 ∧ p.2 ⬝ᵥ u.2 = 0 ∧ ∀ v : X, p.2 ⬝ᵥ v.2 = 0 →
      A.physical (A.atGraph p) (fderiv ℝ A.atGraph p v) (fderiv ℝ A.atGraph p u) = 0 := by
  unfold IsNull
  refine eventually_congr ?_
  filter_upwards [collar_pos, A.graph.differentiable] with p hp hd
  have hL := A.length
  have hn : A.L ^ 2 / (A.atGraph p).1 ^ 2 ≠ 0 :=
    ne_of_gt (show 0 < A.L ^ 2 / p.1 ^ 2 by positivity)
  refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun hu =>
    forall_congr' fun v => imp_congr_right fun hv => ?_
  rw [physical, ← A.liftGraph_eq_fderiv hd hu, ← A.liftGraph_eq_fderiv hd hv, mul_eq_zero,
    or_iff_right hn]

lemma Q_symm (z : ℝ) (x : Sph) : (A.Q (cut z x)).IsSymm := by
  have hs : (A.aa (A.atGraph (cut z x))).IsSymm := A.symm _ _ x
  have eg : (A.gaa (A.atGraph (cut z x))).IsSymm :=
    ((show (1 : Mat).IsSymm from Matrix.transpose_one).smul _).add (hs.smul _)
  ext i j
  simp only [Q, transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, eg.apply i j]
  ring

lemma tilt_tangent : ∀ᶠ p in collar, p.2 ⬝ᵥ A.tilt p = 0 := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.graph.differentiable] with z hz
  exact fun x => tangent_gradient (hz x)

lemma mixed_tangent : ∀ᶠ p in collar, p.2 ⬝ᵥ A.mixed p = 0 := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.tilt_tangent] with z hz
  intro x
  rw [mixed, dotProduct_add, dotProduct_smul, hz x, smul_zero, add_zero,
    gta, dotProduct_smul, show (cut z x).2 ⬝ᵥ A.ta (A.atGraph (cut z x)) = 0
      from A.mixed_tan _ _ x, smul_zero]

lemma Q_radial : ∀ᶠ p in collar, A.Q p *ᵥ p.2 = minus p.1 ^ 2 • p.2 := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.tilt_tangent] with z hz
  intro x
  have ht : A.tilt (cut z x) ⬝ᵥ (cut z x).2 = 0 := (dotProduct_comm _ _).trans (hz x)
  have hg : A.gta (A.atGraph (cut z x)) ⬝ᵥ (cut z x).2 = 0 := by
    rw [dotProduct_comm,gta,dotProduct_smul, show (cut z x).2 ⬝ᵥ A.ta (A.atGraph (cut z x)) = 0
      from A.mixed_tan _ _ x, smul_zero]
  have ha : A.aa (A.atGraph (cut z x)) *ᵥ (cut z x).2 = 0 := A.angular_tan _ _ x
  simp only [Q, gaa, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, ht, hg, ha, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
  rfl

lemma outer_apply (v w u : V3) :
    vecMulVec v w *ᵥ u = (w ⬝ᵥ u) • v := by
  rw [vecMulVec_mulVec]
  ext i
  simp [mul_comm]

lemma metric_graph (p v u : X) :
    A.metric (A.atGraph p) (A.liftGraph p v) (A.liftGraph p u) =
      v.1 * (u.1 * (1 + A.gtt (A.atGraph p) * (dz A.φ p)^2) +
        dz A.φ p * (A.mixed p ⬝ᵥ u.2)) +
      v.2 ⬝ᵥ ((dz A.φ p * u.1) • A.mixed p + A.Q p *ᵥ u.2) := by
  simp only [metric, liftGraph, mixed, Q, Matrix.add_mulVec, Matrix.smul_mulVec,
    outer_apply, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v.2 (A.tilt p), dotProduct_comm v.2 (A.gta (A.atGraph p))]
  ring

lemma angular_metric (p : X) (v w : V3) :
    A.metric (A.atGraph p) (A.liftGraph p (0,v)) (A.liftGraph p (0,w)) =
      v ⬝ᵥ A.Q p *ᵥ w := by
  simp [metric_graph]

lemma Q_move (z : ℝ) (x : Sph) (v w : V3) :
    v ⬝ᵥ A.Q (cut z x) *ᵥ w = (A.Q (cut z x) *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, (A.Q_symm z x).eq]

lemma shift_eq : ∀ᶠ p in collar, A.Q p *ᵥ A.shift p = A.mixed p := by
  filter_upwards [A.Q_unit] with p hp
  rw [shift, inverse, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hp, Matrix.one_mulVec]

lemma shift_tangent : ∀ᶠ p in collar, p.2 ⬝ᵥ A.shift p = 0 := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.Q_radial, eventually_collar.mp A.shift_eq,
    eventually_collar.mp A.mixed_tangent, eventually_collar.mp
      (regular_minus.ne fun x => by rw [minus_at_wall]; norm_num)] with z hr he ht hn
  intro x
  have h := A.Q_move z x (cut z x).2 (A.shift (cut z x))
  rw [he x,ht x, hr x,smul_dotProduct,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (hn x))

end Data

end NullPenrose.Uniformization.FG
end
