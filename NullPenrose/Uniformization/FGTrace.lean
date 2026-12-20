module

public import NullPenrose.Uniformization.FGMetricJets

/-!
# Outward mean curvature of a graph cut

The graph tangent vectors are held fixed when differentiating the
cylinder metric. Project both angular slots before taking the trace.
The cubic coefficient comes from the Fefferman–Graham trace constraint.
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

/-- The three blocks of a fixed cylinder derivative. -/
def dtt (A : Data) (d : Cyl) : Scalar := A.partialAt d A.gtt
def dta (A : Data) (d : Cyl) (p : X) : V3 := fun i =>
  A.partialAt d (fun c => A.gta c i) p
def daa (A : Data) (d : Cyl) (p : X) : Mat := Matrix.of fun i j =>
  A.partialAt d (fun c => A.gaa c i j) p

lemma smooth_dtt (A : Data) (d : Cyl) : Regular (A.dtt d) :=
  A.regular_partial d A.gtt_regular
lemma smooth_dta (A : Data) (d : Cyl) : SmoothVector (A.dta d) :=
  fun i => A.regular_partial d (A.gta_regular i)
lemma smooth_daa (A : Data) (d : Cyl) : SmoothTensor (A.daa d) :=
  fun i j => A.regular_partial d (A.gaa_regular i j)

/-- Differentiate g_z at fixed angular graph tangent vectors. This is
distinct from differentiating the pullback as the graph moves. -/
def fixed (A : Data) (d : Cyl) (p : X) : Mat :=
  A.daa d p + vecMulVec (A.tilt p) (A.dta d p) +
    vecMulVec (A.dta d p) (A.tilt p) +
    A.dtt d p • vecMulVec (A.tilt p) (A.tilt p)

def slice (A : Data) (d : Cyl) : Tensor := squash (A.fixed d)

lemma smooth_fixed (A : Data) (d : Cyl) : SmoothTensor (A.fixed d) := fun i j =>
  (((A.smooth_daa d i j).add ((A.smooth_tilt i).mul (A.smooth_dta d j))).add
    ((A.smooth_dta d i).mul (A.smooth_tilt j))).add
    ((A.smooth_dtt d).mul ((A.smooth_tilt i).mul (A.smooth_tilt j)))

lemma smooth_slice (A : Data) (d : Cyl) : SmoothTensor (A.slice d) :=
  smooth_squash (A.smooth_fixed d)

lemma fixed_order (hn : A.IsNull) (d : Cyl) (i j : J) :
    Agree 4 (fun p => A.fixed d p i j) (fun p => A.daa d p i j) := by
  have h := (((tilt_order hn i).mul_right (A.smooth_dta d j)).add
    ((tilt_order hn j).mul_left (A.smooth_dta d i))).add
    (((tilt_order hn i).mul_right (A.smooth_tilt j)).mul_left (A.smooth_dtt d))
  refine ⟨A.smooth_fixed d i j,A.smooth_daa d i j,
    h.congr ((A.smooth_fixed d i j).sub (A.smooth_daa d i j)) ?_⟩
  refine Eventually.of_forall fun p => ?_
  simp only [fixed, Matrix.add_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma slice_time (hn : A.IsNull) (i j : J) :
    Flat 3 (fun p => A.slice timeDir p i j) := by
  have h (a b : J) : Flat 3 (fun p => A.fixed timeDir p a b) := by
    have h' : Flat 3 (fun p => A.daa timeDir p a b) := A.partial_gaa_t a b
    simpa using ((fixed_order hn timeDir a b).err.lower (by decide : 3 ≤ 4)).add h'
  exact Flat.sum fun k =>
    (Flat.sum fun l => (h l k).mul_left (smooth_P i l)).mul_right (smooth_P k j)

def rawLeading (A : Data) (p : X) : Mat :=
  (-p.1) • (1 : Mat) + (3 * p.1 ^ 2) • A.H p

def leading (A : Data) (p : X) : Mat :=
  (-p.1) • P p + (3 * p.1 ^ 2) • A.H p

lemma squash_raw (A : Data) (z : ℝ) (x : Sph) :
    squash A.rawLeading (cut z x) = A.leading (cut z x) := by
  have ha : A.H (cut z x) *ᵥ (cut z x).2 = 0 := A.angular_tan _ _ x
  have hs : (A.H (cut z x)).IsSymm := A.symm _ _ x
  rw [squash, rawLeading, mul_add, Matrix.mul_smul, Matrix.mul_smul,
    mul_one, add_mul, Matrix.smul_mul, Matrix.smul_mul,
    P_idem, P_left hs ha, P_right ha]
  rfl

lemma slice_radial (hn : A.IsNull) (i j : J) :
    Agree 3 (fun p => A.slice radialDir p i j) (fun p => A.leading p i j) := by
  have he (a b : J) :
      Agree 3 (fun p => A.fixed radialDir p a b) (fun p => A.rawLeading p a b) :=
    ((fixed_order hn radialDir a b).lower (by decide)).trans (A.partial_gaa_z a b)
  have hr := (Regular.z.neg.mul (smooth_P i j)).add
    (((Regular.const 3).mul (Regular.z.pow 2)).mul (A.smooth_H i j))
  have h := squash_agree (Q := A.fixed radialDir) (B := A.rawLeading) he i j
  exact h.trans (Agree.of_eq h.right hr (forall_sky fun z x =>
    congrArg (fun M : Mat => M i j) (A.squash_raw z x)))

lemma slice_radial_small (hn : A.IsNull) (i j : J) :
    Flat 1 (fun p => A.slice radialDir p i j) := by
  refine Flat.of_vanish (A.smooth_slice _ i j) (fun x => ?_)
  rw [(slice_radial hn i j).boundary (by decide)]
  simp [leading,wall,cut]

/-- Angular trace of the fixed radial derivative. -/
def T (A : Data) : Scalar := contract A.inverse (A.slice radialDir)

lemma smooth_T (A : Data) : Regular A.T :=
  regular_contract A.smooth_inverse (A.smooth_slice radialDir)

theorem trace_expansion (hn : A.IsNull) :
    Agree 3 A.T (fun p => -2 * p.1 + 3 * p.1 ^ 2 * A.Htt p.2) := by
  have h := contract_estimate (Q := A.inverse) (B := A.slice radialDir) (B₀ := A.leading)
    (inverse_round hn) (slice_radial_small hn) (slice_radial hn)
  have hr := ((Regular.const (-2)).mul Regular.z).add
    (((Regular.const 3).mul (Regular.z.pow 2)).mul (A.boundary_regular A.tt_smooth))
  refine h.trans (Agree.of_eq h.right hr (forall_sky fun z x => ?_))
  rw [leading,Matrix.trace_add,trace_scalar_project,Matrix.trace_smul,
    smul_eq_mul,show Matrix.trace (A.H (cut z x)) = A.Htt (cut z x).2 from A.trace x]
  ring

/-- The dimensionless outward mean curvature L H_N. -/
def normal (A : Data) (p : X) : ℝ := 2 - p.1 / 2 * A.T p

lemma smooth_normal (A : Data) : Regular A.normal :=
  (Regular.const _).sub ((Regular.z.div_const _).mul A.smooth_T)

theorem normal_expansion (hn : A.IsNull) :
    Agree 4 A.normal (fun p => 2 + p.1 ^ 2 - 3/2 * p.1 ^ 3 * A.Htt p.2) := by
  have hg := ((Regular.const 2).add (Regular.z.pow 2)).sub
    (((Regular.const (3/2)).mul (Regular.z.pow 3)).mul (A.boundary_regular A.tt_smooth))
  refine ⟨A.smooth_normal, hg, ?_⟩
  have g := (Flat.z.div_const 2).mul (trace_expansion hn).err
  exact g.neg.congr (A.smooth_normal.sub hg) (Eventually.of_forall fun p => by unfold normal; ring)

end Data

end NullPenrose.Uniformization.FG
end
