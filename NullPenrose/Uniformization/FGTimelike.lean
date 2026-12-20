module

public import NullPenrose.Uniformization.FGFirstVariation

/-!
# Timelike first variation of the angular graph metric

The graph tilt costs four powers of the defining function. The angular
part of the compact timelike normal and its angular derivatives cost three.
The time and angular variations of the compact angular metric each cost
three. This gives the stronger estimate L H_U = O(z⁴).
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

def RegularField (W : X → Cyl) : Prop :=
  ∀ x, ContDiffAt ℝ ∞ W (wall x)

lemma RegularField.of_components {W : X → Cyl}
    (hz : Regular (fun p => (W p).1)) (ht : Regular (fun p => (W p).2.1))
    (ha : SmoothVector (fun p => (W p).2.2)) : RegularField W :=
  fun x => (hz x).prodMk ((ht x).prodMk (contDiffAt_pi.mpr fun i => ha i x))

lemma RegularField.differentiable {W : X → Cyl} (h : RegularField W) :
    ∀ᶠ p in collar, DifferentiableAt ℝ W p :=
  collar_of_near fun x => (((h x).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
    (by simp)).mono fun _ hp => hp.differentiableAt one_ne_zero

lemma dfield_time {W : X → Cyl} {p : X} (hd : DifferentiableAt ℝ W p) (i : J) :
    (dfield W i p).2.1 = da i (fun a => (W a).2.1) p :=
  congrArg (fun L : X →L[ℝ] ℝ => L (direction i p)) hd.hasFDerivAt.snd.fst.fderiv.symm

lemma dfield_angular {W : X → Cyl} {p : X} (hd : DifferentiableAt ℝ W p) (i j : J) :
    (dfield W i p).2.2 j = da i (fun a => (W a).2.2 j) p :=
  by
    let L : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have he := (L.hasFDerivAt.comp p hd.hasFDerivAt.snd.snd).fderiv
    exact congrArg (fun M : X →L[ℝ] ℝ => M (direction i p)) he.symm

lemma RegularField.dfield {W : X → Cyl} (h : RegularField W) (i : J) :
    RegularField (FG.dfield W i) := by
  intro x
  have he : ContDiffAt ℝ ∞ (dir i) (wall x) := contDiffAt_pi.mpr fun j => smooth_dir i j x
  exact ((h x).fderiv_right (by simp)).clm_apply (contDiffAt_const.prodMk he)

lemma RegularField.time {W : X → Cyl} (h : RegularField W) :
    Regular (fun p => (W p).2.1) := fun x => (h x).snd.fst

lemma RegularField.angular {W : X → Cyl} (h : RegularField W) :
    SmoothVector (fun p => (W p).2.2) := fun i x => contDiffAt_pi.mp (h x).snd.snd i

namespace Data
variable {A : Data}

lemma smooth_timelike (A : Data) : RegularField A.timelike := by
  have ha : SmoothVector (fun p => dz A.φ p • A.shift p) :=
    fun i => A.graph.dz.mul (A.smooth_shift i)
  exact RegularField.of_components (Regular.const 0)
    (A.graph.dz.neg.add (A.smooth_tilt.dot ha)) ha

lemma timelike_order (hn : A.IsNull) (i : J) :
    Flat 3 (fun p => (A.timelike p).2.2 i) :=
  (shift_order hn i).mul_left A.graph.dz

lemma frame_order (hn : A.IsNull) (i j : J) :
    Flat 3 (fun p => (dfield A.timelike i p).2.2 j) :=
  ((timelike_order hn j).da i).congr ((A.smooth_timelike.dfield i).angular j)
    (A.smooth_timelike.differentiable.mono fun _ hp => (dfield_angular hp i j).symm)

lemma test_time_order (hn : A.IsNull) (i : J) :
    Flat 4 (fun p => (A.test i p).2.1) :=
  (Flat.zero 4).add (Flat.sum fun j => (tilt_order hn j).mul_right (smooth_dir i j))

lemma smooth_U (A : Data) : RegularField A.U := fun x =>
  ((Regular.z.div_const A.L) x).smul (A.smooth_timelike x)

lemma dfield_U (A : Data) :
    ∀ᶠ p in collar, ∀ i, dfield A.U i p = (p.1 / A.L) • dfield A.timelike i p := by
  filter_upwards [A.smooth_timelike.differentiable,A.smooth_U.differentiable] with p ht hu
  intro i
  have hd : HasDerivAt (fun t : ℝ => A.U (p + t • direction i p)) (dfield A.U i p) 0 :=
    hu.hasFDerivAt.hasLineDerivAt _
  have hg : HasDerivAt (fun t : ℝ => A.timelike (p + t • direction i p))
      (dfield A.timelike i p) 0 := ht.hasFDerivAt.hasLineDerivAt _
  apply hd.unique
  apply (hg.const_smul (p.1 / A.L)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by simp [U,direction]

lemma moving_regular (A : Data) {f : Cyl → ℝ}
    (hf : ∀ x : Sph, ContDiffAt ℝ ∞ f (0,A.t₀,pt x)) :
    Regular (fun p => A.partialAt (A.timelike p) f p) := by
  intro x
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) (A.atGraph (wall x)) := by
    rw [A.atGraph_wall]
    exact (hf x).fderiv_right (by simp)
  exact (h.comp (wall x) (A.atGraph_smooth x)).clm_apply (A.smooth_timelike x)

lemma daa_timelike (A : Data) (i j : J) :
    Flat 3 (fun p => A.daa (A.timelike p) p i j) := by
  refine ⟨A.moving_regular (A.gaa_regular i j),
    fun p => A.partialAt (A.timelike p) (fun c => A.aa c i j) p,
    A.moving_regular (A.aa_smooth i j),?_⟩
  filter_upwards [A.cylinder_diff (A.aa_smooth i j),A.cylinder_diff (A.gaa_regular i j)]
    with p ha hg
  have he : HasDerivAt (fun t : ℝ => A.aa (A.atGraph p + t • A.timelike p) i j)
      (A.partialAt (A.timelike p) (fun c => A.aa c i j) p) 0 :=
    ha.hasFDerivAt.hasLineDerivAt _
  have hd : HasDerivAt (fun t : ℝ => A.gaa (A.atGraph p + t • A.timelike p) i j)
      (A.daa (A.timelike p) p i j) 0 := hg.hasFDerivAt.hasLineDerivAt _
  apply hd.unique
  simpa [gaa,atGraph,timelike,frame] using
    (he.const_mul (p.1 ^ 3)).const_add (minus p.1 ^ 2 * (1:Mat) i j)

lemma dmetric_timelike_order (hn : A.IsNull) (i j : J) :
    Flat 3 (fun p => A.dmetric (A.timelike p) p (A.test i p) (A.test j p)) := by
  have ht (k : J) := (test_time_order hn k).lower (by decide : 3 ≤ 4)
  have hta : SmoothVector (fun p => A.dta (A.timelike p) p) :=
    fun k => A.moving_regular (A.gta_regular k)
  exact ((((ht i).mul_left (A.moving_regular A.gtt_regular)).mul_right (ht j).reg).add
    ((ht i).mul_right (hta.dot (smooth_dir j)))).add
      ((ht j).mul_right (hta.dot (smooth_dir i))) |>.add
        (Flat.sum fun k => (Flat.sum fun l =>
          (A.daa_timelike k l).mul_right (smooth_dir j l)).mul_left (smooth_dir i k))

lemma mixed_order' (A : Data) (i : J) : Flat 3 (fun p => A.gta (A.atGraph p) i) :=
  (Flat.zpow 3).mul_right (A.on_graph_regular (A.ta_smooth i))

lemma metric_frame_order (hn : A.IsNull) (i j : J) :
    Flat 3 (fun p => A.metric (A.atGraph p) (A.test i p) (dfield A.timelike j p)) := by
  have hd := A.smooth_timelike.dfield j
  have ht := (test_time_order hn i).lower (by decide : 3 ≤ 4)
  have hzero : Flat 3 (fun p => (A.test i p).1 * (dfield A.timelike j p).1) := by
    simpa [test,E,frame] using Flat.zero 3
  exact (((hzero.add (((ht.mul_left A.smooth_gtt)).mul_right hd.time)).add
    (ht.mul_right (A.smooth_gta.dot hd.angular))).add
      ((Flat.sum fun k => (A.mixed_order' k).mul_right (smooth_dir i k)).mul_left hd.time)).add
        (Flat.sum fun k => (Flat.sum fun l =>
          (frame_order hn j l).mul_left (A.smooth_gaa k l)).mul_left (smooth_dir i k))

lemma metric_frame_order' (hn : A.IsNull) (i j : J) :
    Flat 3 (fun p => A.metric (A.atGraph p) (dfield A.timelike i p) (A.test j p)) := by
  have hd := A.smooth_timelike.dfield i
  have ht := (test_time_order hn j).lower (by decide : 3 ≤ 4)
  have hzero : Flat 3 (fun p => (dfield A.timelike i p).1 * (A.test j p).1) := by
    simpa [test,E,frame] using Flat.zero 3
  exact (((hzero.add (ht.mul_left (A.smooth_gtt.mul hd.time))).add
    ((Flat.sum fun k => (A.mixed_order' k).mul_right (smooth_dir j k)).mul_left hd.time)).add
      (ht.mul_right (A.smooth_gta.dot hd.angular))).add
        (Flat.sum fun k => (frame_order hn i k).mul_right
          ((A.smooth_gaa.mulVec (smooth_dir j)) k))

/-- First variation in compact coordinates. -/
def timeShape (A : Data) (p : X) : Mat := Matrix.of fun i j =>
  A.dmetric (A.timelike p) p (A.test i p) (A.test j p) +
    A.metric (A.atGraph p) (A.test i p) (dfield A.timelike j p) +
    A.metric (A.atGraph p) (dfield A.timelike i p) (A.test j p)

lemma timeShape_order (hn : A.IsNull) (i j : J) :
    Flat 3 (fun p => A.timeShape p i j) :=
  ((dmetric_timelike_order hn i j).add (metric_frame_order hn i j)).add
    (metric_frame_order' hn i j)

/-- Smooth extension of L H_U. -/
def timeTrace (A : Data) (p : X) : ℝ :=
  (p.1 / 2) * contract A.inverse A.timeShape p

theorem timeTrace_order (hn : A.IsNull) : Flat 4 A.timeTrace :=
  (Flat.z.div_const 2).mul (flat_contract A.smooth_inverse (timeShape_order hn))

lemma second_U (A : Data) :
    ∀ᶠ p in collar, A.second A.U p = (A.L / (2 * p.1)) • A.timeShape p := by
  filter_upwards [A.second_eq,A.smooth_U.differentiable,A.dfield_U,collar_pos] with p h hd he hz
  ext i j
  have hL := A.length
  rw [h _ hd,he,he,variation,U,dphysical_smul,physical_scale_left,physical_scale]
  simp only [dphysical,physical,show (A.timelike p).1 = 0 from rfl,zero_mul,mul_zero,
    zero_div,sub_zero,atGraph,Matrix.smul_apply,smul_eq_mul,timeShape,Matrix.of_apply]
  field_simp

theorem mean_U (A : Data) :
    ∀ᶠ p in collar, A.L * A.mean A.U p = A.timeTrace p := by
  filter_upwards [A.second_U,collar_pos] with p he hz
  have hL := A.length
  rw [mean,contract,he,qInv,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.trace_smul,smul_eq_mul,smul_eq_mul,timeTrace,contract]
  field_simp

/-- Smooth extension of the physical outgoing expansion. -/
def theta (A : Data) (p : X) : ℝ := (A.normal p + A.timeTrace p) / A.L

/-- Both null expansions computed using actual variations of the pullback. -/
theorem mean_null (A : Data) :
    ∀ᶠ p in collar, A.mean A.ell p = A.theta p ∧
      A.mean A.inward p = (A.timeTrace p - A.normal p) / (2 * A.L) := by
  have hd : ∀ᶠ p in collar, DifferentiableAt ℝ (-A.N) p :=
    A.diff_N.mono fun _ hp => hp.neg
  have hs : ∀ᶠ p in collar, DifferentiableAt ℝ (A.U - A.N) p := by
    filter_upwards [A.smooth_U.differentiable,A.diff_N] with p hu hn
    exact hu.sub hn
  have he : ∀ᶠ p in collar, A.mean (-A.N) p = -A.mean A.N p := by
    simpa using A.mean_smul A.diff_N (-1)
  filter_upwards [A.mean_N,A.mean_U,he,A.mean_add A.smooth_U.differentiable A.diff_N,
    A.mean_add A.smooth_U.differentiable hd,A.mean_smul hs (1/2)] with p hn hu hneg h₁ h₂ h₃
  have hL := A.length
  change A.mean (A.U + A.N) p = _ ∧ A.mean ((1/2:ℝ) • (A.U - A.N)) p = _
  rw [h₁,h₃,sub_eq_add_neg A.U,h₂,hneg,theta,← hn,← hu]
  constructor <;> field_simp <;> ring

theorem expansion_product (A : Data) :
    ∀ᶠ p in collar, A.L ^ 2 * (A.mean A.ell p * A.mean A.inward p / 2) =
      (A.timeTrace p ^ 2 - A.normal p ^ 2) / 4 := by
  filter_upwards [A.mean_null] with p h
  have hL := A.length
  rw [h.1,h.2,theta]
  field_simp
  ring

lemma theta_order (hn : A.IsNull) :
    Agree 3 A.theta (fun p => (2 + p.1 ^ 2) / A.L) := by
  have hr := ((Regular.const 2).add (Regular.z.pow 2)).div_const A.L
  have hu := (timeTrace_order hn).lower (by decide : 3 ≤ 4)
  have hne := (normal_expansion hn).err.lower (by decide : 3 ≤ 4)
  have hg := (A.smooth_normal.add hu.reg).div_const A.L
  refine ⟨hg,hr,?_⟩
  have h := (hne.sub (((Flat.zpow 3).mul_left (Regular.const (3/2))).mul_right
    (A.boundary_regular A.tt_smooth))).add hu
  exact (h.div_const A.L).congr (hg.sub hr) (Eventually.of_forall fun p => by
    unfold Htt theta
    ring)

lemma theta_wall (hn : A.IsNull) (x : Sph) : A.theta (wall x) = 2 / A.L := by
  rw [(theta_order hn).boundary (by decide)]
  simp [wall,cut]

lemma theta_positive (hn : A.IsNull) : ∀ᶠ p in collar, 0 < A.theta p := by
  refine collar_of_near fun x => ?_
  have hL := A.length
  exact ((theta_order hn).left x).continuousAt.eventually
    (lt_mem_nhds (by rw [theta_wall hn]; positivity))

lemma logtheta_order (hn : A.IsNull) (i : J) :
    Flat 3 (da i (fun p => Real.log (A.theta p))) := by
  have hL := A.length
  exact Flat.da_log i (theta_order hn).left (fun x => by rw [theta_wall hn]; positivity)
    ((theta_order hn).da_flat (fun _ _ _ => rfl) i)

/-- The connection one-form in expansion gauge. -/
def Z (A : Data) (p : X) : V3 := A.w p - fun i => da i (fun q => Real.log (A.theta q)) p

theorem Z_order (hn : A.IsNull) (i : J) : Flat 2 (fun p => A.Z p i) :=
  (w_order hn i).sub ((logtheta_order hn i).lower (by decide))

lemma Z_tangent (hn : A.IsNull) : ∀ᶠ p in collar, p.2 ⬝ᵥ A.Z p = 0 := by
  have hL := A.length
  have hg := (theta_order hn).left.log (fun x => by rw [theta_wall hn]; positivity)
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp hg.differentiable,eventually_collar.mp A.w_tangent]
    with z hd hw
  exact fun x => by rw [Z,dotProduct_sub,hw x,sub_eq_zero]; exact (tangent_gradient (hd x)).symm

end Data

end NullPenrose.Uniformization.FG
end
