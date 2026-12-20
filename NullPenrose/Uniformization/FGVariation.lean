module

public import NullPenrose.Uniformization.FGNormals

/-!
# Differentiating the metric of the FG cylinder

All derivatives are taken at fixed tangent vectors, including the two
graph directions in the formula for the outward second fundamental form.
The off-diagonal variation against the timelike normal gives the normal
connection. The physical conformal term drops out of that variation.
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
namespace Data
variable {A : Data}

def dmetric (A : Data) (d : Cyl) (p : X) (u v : Cyl) : ℝ :=
  A.dtt d p * u.2.1 * v.2.1 +
    u.2.1 * (A.dta d p ⬝ᵥ v.2.2) + v.2.1 * (A.dta d p ⬝ᵥ u.2.2) +
    u.2.2 ⬝ᵥ A.daa d p *ᵥ v.2.2

lemma metric_deriv (A : Data) :
    ∀ᶠ p in collar, ∀ d u v : Cyl,
      HasDerivAt (fun t : ℝ => A.metric (A.atGraph p + t • d) u v)
        (A.dmetric d p u v) 0 := by
  have hv : ∀ᶠ p in collar, ∀ i, DifferentiableAt ℝ (fun c => A.gta c i) (A.atGraph p) :=
    eventually_all.mpr fun i => A.cylinder_diff (A.gta_regular i)
  have hq : ∀ᶠ p in collar, ∀ i j, DifferentiableAt ℝ (fun c => A.gaa c i j) (A.atGraph p) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => A.cylinder_diff (A.gaa_regular i j)
  filter_upwards [A.cylinder_diff A.gtt_regular,hv,hq] with p ht hb hc
  intro d u v
  let c (t : ℝ) := A.atGraph p + t • d
  have hd : HasDerivAt (fun t => A.gtt (c t)) (A.dtt d p) 0 :=
    ht.hasFDerivAt.hasLineDerivAt d
  have hg (i : J) : HasDerivAt (fun t => A.gta (c t) i) (A.dta d p i) 0 :=
    (hb i).hasFDerivAt.hasLineDerivAt d
  have hh (i j : J) : HasDerivAt (fun t => A.gaa (c t) i j) (A.daa d p i j) 0 :=
    (hc i j).hasFDerivAt.hasLineDerivAt d
  have hdg (w : V3) : HasDerivAt (fun t => A.gta (c t) ⬝ᵥ w) (A.dta d p ⬝ᵥ w) 0 :=
    HasDerivAt.fun_sum fun i _ => (hg i).mul_const (w i)
  have hdq : HasDerivAt (fun t => u.2.2 ⬝ᵥ A.gaa (c t) *ᵥ v.2.2)
      (u.2.2 ⬝ᵥ A.daa d p *ᵥ v.2.2) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (u.2.2 i)
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hh i j).mul_const (v.2.2 j))
  exact (((((hd.mul_const u.2.1).mul_const v.2.1).const_add (u.1 * v.1)).add
    ((hdg v.2.2).const_mul u.2.1)).add ((hdg u.2.2).const_mul v.2.1)).add hdq

/-- Variation of the physical metric at fixed vectors. -/
def dphysical (A : Data) (d : Cyl) (p : X) (u v : Cyl) : ℝ :=
  A.L ^ 2 / p.1 ^ 2 * (A.dmetric d p u v -
    (2 * d.1 / p.1) * A.metric (A.atGraph p) u v)

lemma physical_deriv (A : Data) :
    ∀ᶠ p in collar, ∀ d u v : Cyl,
      HasDerivAt (fun t : ℝ => A.physical (A.atGraph p + t • d) u v)
        (A.dphysical d p u v) 0 := by
  filter_upwards [A.metric_deriv,collar_pos] with p h hz
  intro d u v
  have hd : HasDerivAt (fun t : ℝ => (A.atGraph p + t • d).1) d.1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const d.1).const_add p.1
  have hn : (fun t : ℝ => (A.atGraph p + t • d).1 ^ 2) 0 ≠ 0 := by
    simp [atGraph,hz.ne']
  have he := ((hasDerivAt_const (0:ℝ) (A.L^2)).div (hd.pow 2) hn).mul (h d u v)
  convert he using 1
  · rfl
  simp only [dphysical, Pi.div_apply, Pi.pow_apply, zero_smul, add_zero, atGraph]
  push_cast
  field_simp
  ring

lemma dmetric_graph (A : Data) (p : X) (d : Cyl) (u v : V3) :
    A.dmetric d p (A.E p u) (A.E p v) = u ⬝ᵥ A.fixed d p *ᵥ v := by
  simp only [dmetric,E,frame,fixed,zero_add,Matrix.add_mulVec,Matrix.smul_mulVec,
    outer_apply,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm u (A.tilt p),
    dotProduct_comm u (A.dta d p)]
  ring

/-- The mixed z derivative, paired against a graph tangent vector. -/
def normalCross (A : Data) (p : X) : V3 :=
  A.dta radialDir p + A.dtt radialDir p • A.tilt p

/-- The normal connection one-form on the sky. -/
def w (A : Data) (p : X) : V3 :=
  (-dz A.φ p / 2) • (P p *ᵥ A.normalCross p - A.slice radialDir p *ᵥ A.shift p)

lemma dmetric_timelike (A : Data) (p : X) (v : V3) :
    A.dmetric radialDir p (A.E p v) (A.timelike p) =
      -dz A.φ p * (v ⬝ᵥ A.normalCross p - v ⬝ᵥ A.fixed radialDir p *ᵥ A.shift p) := by
  simp only [dmetric, E, timelike, frame, zero_add, fixed, normalCross, Matrix.add_mulVec,
    Matrix.smul_mulVec, outer_apply, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v (A.tilt p), dotProduct_comm v (A.dta radialDir p)]
  ring

lemma w_formula (A : Data) :
    ∀ᶠ p in collar, ∀ v : V3, p.2 ⬝ᵥ v = 0 →
      v ⬝ᵥ A.w p = (1 / 2 : ℝ) * A.dmetric radialDir p (A.E p v) (A.timelike p) := by
  filter_upwards [A.shift_tangent] with p ht
  intro v hv
  have he : v ⬝ᵥ P p *ᵥ A.normalCross p = v ⬝ᵥ A.normalCross p := by
    rw [dotProduct_mulVec,← mulVec_transpose,(P_symm p).eq,P_mulVec,project_eq hv]
  rw [w,dotProduct_smul,dotProduct_sub,he,slice,squash_tangent hv ht,smul_eq_mul,
    dmetric_timelike]
  ring

/-- Lowered Christoffel term of the physical metric in the ambient chart.
The order of the arguments is derivative, vector, pairing. -/
def christoffel (A : Data) (p : X) (u v w : Cyl) : ℝ :=
  (A.dphysical u p v w + A.dphysical v p u w - A.dphysical w p u v) / 2

def fieldN (A : Data) (c : Cyl) : Cyl := (-c.1 / A.L) • radialDir

lemma N_graph (A : Data) (p : X) : A.N p = A.fieldN (A.atGraph p) := by
  rw [N, fieldN, neg_div, neg_smul, ← smul_neg]
  simp [atGraph,outside,radialDir]

lemma N_field_deriv (A : Data) (p : X) (v : V3) :
    HasDerivAt (fun t : ℝ => A.fieldN (A.atGraph p + t • A.E p v)) 0 0 := by
  simpa [fieldN,E,frame] using hasDerivAt_const (0:ℝ) (A.fieldN (A.atGraph p))

/-- g(∇ₑN,W) in fixed ambient coordinates. -/
def radialPair (A : Data) (p : X) (v : V3) (w : Cyl) : ℝ :=
  A.physical (A.atGraph p)
    (deriv (fun t : ℝ => A.fieldN (A.atGraph p + t • A.E p v)) 0) w +
    (-p.1 / A.L) * A.christoffel p (A.E p v) radialDir w

lemma radialPair_eq (A : Data) (p : X) (v : V3) (w : Cyl) (hw : w.1 = 0) :
    A.radialPair p v w = (-p.1 / A.L) * A.dphysical radialDir p (A.E p v) w / 2 := by
  have h₁ : A.dphysical (A.E p v) p radialDir w = 0 := by
    simp [dphysical,dmetric,metric,radialDir,hw]
  have h₂ : A.dphysical w p (A.E p v) radialDir = 0 := by
    simp [dphysical,dmetric,metric,radialDir,E,frame]
  rw [radialPair,(A.N_field_deriv p v).deriv,christoffel,h₁,h₂,
    show A.physical (A.atGraph p) 0 w = 0 by simp [physical,metric]]
  ring

lemma w_geometric (hn : A.IsNull) :
    ∀ᶠ p in collar, ∀ v : V3, p.2 ⬝ᵥ v = 0 →
      v ⬝ᵥ A.w p = -A.radialPair p v (A.U p) := by
  filter_upwards [A.w_formula,orthonormal hn,collar_pos] with p he h hz
  intro v hv
  have hU : (A.U p).1 = 0 := by simp [U,timelike,frame]
  have hL := A.length
  have hm : A.metric (A.atGraph p) (A.E p v) (A.U p) = 0 := by
    have h' := (h.2.2.2.2 v).1
    rw [U]
    simp only [metric, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul] at h' ⊢
    linear_combination (p.1 / A.L) * h'
  have hu : A.dmetric radialDir p (A.E p v) (A.U p) =
      p.1 / A.L * A.dmetric radialDir p (A.E p v) (A.timelike p) := by
    simp only [dmetric,U, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  rw [he v hv,A.radialPair_eq p v (A.U p) hU,dphysical,hm,hu]
  field_simp
  ring

lemma w_order (hn : A.IsNull) (i : J) : Flat 2 (fun p => A.w p i) := by
  have h (j : J) : Flat 2 (fun p => A.normalCross p j) :=
    (A.partial_gta_z j).add (((tilt_order hn j).lower (by decide)).mul_left (A.smooth_dtt _))
  exact ((Flat.sum (fun j => (h j).mul_left (smooth_P i j))).sub
    (Flat.sum fun j => ((shift_order hn j).lower (by decide)).mul_left
      (A.smooth_slice _ i j))).mul_left (A.graph.dz.neg.div_const 2)

lemma w_tangent (A : Data) : ∀ᶠ p in collar, p.2 ⬝ᵥ A.w p = 0 := by
  refine forall_sky fun z x => ?_
  simp only [w, slice, squash, ← Matrix.mulVec_mulVec, P_mulVec, dotProduct_smul,
    dotProduct_sub, cut, project_tan, sub_zero, smul_zero]

/-- Inverse physical cut metric. The radial extension drops out on tangent tensors. -/
def qInv (A : Data) (p : X) : Mat := (p.1 ^ 2 / A.L ^ 2) • A.inverse p

def secondN (A : Data) (p : X) : Mat :=
  (A.L / p.1 ^ 2) • (squash A.Q p - (p.1 / 2) • A.slice radialDir p)

lemma radial_second (A : Data) :
    ∀ᶠ p in collar, ∀ u v : V3, p.2 ⬝ᵥ u = 0 → p.2 ⬝ᵥ v = 0 →
      u ⬝ᵥ A.secondN p *ᵥ v = A.radialPair p u (A.E p v) := by
  filter_upwards [collar_pos] with p hz
  intro u v hu hv
  have hL := A.length
  have he : A.metric (A.atGraph p) (A.E p u) (A.E p v) = u ⬝ᵥ A.Q p *ᵥ v := by
    simp [E,frame_metric]
  rw [radialPair_eq A p u (A.E p v) rfl,dphysical,he,dmetric_graph,
    secondN, Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_smul,dotProduct_sub,dotProduct_smul,slice,
    squash_tangent hu hv,squash_tangent hu hv]
  simp only [radialDir, smul_eq_mul]
  field_simp
  ring

lemma inverse_squash (A : Data) : ∀ᶠ p in collar, A.inverse p * squash A.Q p = P p := by
  filter_upwards [A.Q_unit,A.squash_Q_eq,A.Q_radial] with p hp h hr
  have he : A.Q p * P p = squash A.Q p := by
    rw [h,P,mul_sub,mul_one, Matrix.mul_vecMulVec, hr]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [← he,← mul_assoc,inverse,Matrix.nonsing_inv_mul _ hp,one_mul]

/-- The scalar input of the normal expansion is the actual physical trace. -/
theorem radial_trace (A : Data) :
    ∀ᶠ p in collar, A.L * contract A.qInv A.secondN p = A.normal p := by
  filter_upwards [A.inverse_squash,(show ∀ᶠ p in collar, Matrix.trace (P p) = 2 from forall_sky P_trace),collar_pos] with p he ht hz
  have hL := A.length
  rw [contract,qInv,secondN,Matrix.smul_mul,Matrix.mul_smul,mul_sub,
    he,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,
    Matrix.trace_smul,ht,normal,T,contract]
  simp only [smul_eq_mul]
  field_simp

end Data

end NullPenrose.Uniformization.FG
end
