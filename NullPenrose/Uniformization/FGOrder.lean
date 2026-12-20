module

public import NullPenrose.Uniformization.RadialJets
public import NullPenrose.Uniformization.FeffermanGraham

/-!
# Smooth errors at a compact conformal boundary

An error of order z^k has a smooth factor after division by z^k. Equality
with that factor is imposed only along the actual, one-sided spherical
collar. Compactness makes the resulting bounds uniform in the angle.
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

/-- Compactified radial coordinate and an ambient extension of the unit sky. -/
abbrev X := ℝ × V3
abbrev Scalar := X → ℝ

def cut (z : ℝ) (x : Sph) : X := (z, pt x)
def wall (x : Sph) : X := cut 0 x

/-- All directions, uniformly as the positive defining function goes to zero. -/
def collar : Filter X :=
  Filter.map (fun p : ℝ × Sph => cut p.1 p.2) ((𝓝[>] (0:ℝ)).curry ⊤)

theorem eventually_collar {p : X → Prop} :
    (∀ᶠ y in collar, p y) ↔ ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph, p (cut z x) := by
  simp only [collar, eventually_map, eventually_curry_iff, eventually_top]

lemma collar_of_near {p : X → Prop} (h : ∀ x : Sph, ∀ᶠ y in 𝓝 (wall x), p y) :
    ∀ᶠ y in collar, p y := by
  have h' := (isCompact_range continuous_pt).eventually_forall_of_forall_eventually
    (x₀ := (0:ℝ)) (P := fun z v => p (z,v)) (by
      rintro _ ⟨x,rfl⟩
      exact h x)
  exact eventually_collar.mpr ((h'.filter_mono nhdsWithin_le_nhds).mono
    (fun _ hz x => hz _ (mem_range_self x)))

lemma collar_pos : ∀ᶠ y in collar, 0 < y.1 :=
  eventually_collar.mpr ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).mono fun _ h _ => h)

lemma forall_sky {p : X → Prop} (h : ∀ z, ∀ x : Sph, p (cut z x)) : ∀ᶠ y in collar, p y :=
  eventually_collar.mpr (Eventually.of_forall h)

theorem collar_Ioo {p : X → Prop} (h : ∀ᶠ y in collar, p y) :
    ∃ a > (0:ℝ), ∀ z ∈ Ioo 0 a, ∀ x : Sph, p (cut z x) := by
  obtain ⟨a,ha,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_collar.mp h)
  exact ⟨a,ha,fun _ hz => h' hz⟩

/-- Smooth ambient germs are needed only at the compact boundary sphere. -/
def Regular (f : Scalar) : Prop := ∀ x : Sph, ContDiffAt ℝ ∞ f (wall x)

namespace Regular
variable {f g : Scalar}

lemma smooth (h : ContDiff ℝ ∞ f) : Regular f := fun _ => h.contDiffAt

lemma const (a : ℝ) : Regular (fun _ => a) := smooth contDiff_const
lemma z : Regular Prod.fst := smooth contDiff_fst
lemma coord (i : Fin 3) : Regular (fun p => p.2 i) := smooth (by fun_prop)

lemma add (hf : Regular f) (hg : Regular g) : Regular (fun p => f p + g p) :=
  fun x => (hf x).add (hg x)
lemma sub (hf : Regular f) (hg : Regular g) : Regular (fun p => f p - g p) :=
  fun x => (hf x).sub (hg x)
lemma neg (hf : Regular f) : Regular (fun p => -f p) := fun x => (hf x).neg
lemma mul (hf : Regular f) (hg : Regular g) : Regular (fun p => f p * g p) :=
  fun x => (hf x).mul (hg x)
lemma pow (hf : Regular f) (k : ℕ) : Regular (fun p => f p ^ k) := fun x => (hf x).pow _
lemma div (hf : Regular f) (hg : Regular g) (hn : ∀ x, g (wall x) ≠ 0) :
    Regular (fun p => f p / g p) := fun x => (hf x).div (hg x) (hn x)
lemma div_const (hf : Regular f) (a : ℝ) : Regular (fun p => f p / a) :=
  fun x => (hf x).div_const a
lemma inv (hf : Regular f) (hn : ∀ x, f (wall x) ≠ 0) :
    Regular (fun p => (f p)⁻¹) := fun x => (hf x).inv (hn x)
lemma log (hf : Regular f) (hn : ∀ x, f (wall x) ≠ 0) :
    Regular (fun p => Real.log (f p)) := fun x => (hf x).log (hn x)
lemma sum {ι : Type*} [Fintype ι] {a : ι → Scalar} (ha : ∀ i, Regular (a i)) :
    Regular (fun p => ∑ i, a i p) :=
  fun x => ContDiffAt.sum fun i _ => ha i x

lemma differentiable (hf : Regular f) : ∀ᶠ y in collar, DifferentiableAt ℝ f y := by
  refine collar_of_near fun x => ?_
  have h : ContDiffAt ℝ 1 f (wall x) := (hf x).of_le (by simp)
  exact (h.eventually (by simp)).mono (fun _ hy => hy.differentiableAt one_ne_zero)

lemma continuous (hf : Regular f) : Continuous (fun x => f (wall x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hf x).continuousAt.comp (continuous_const.prodMk continuous_pt).continuousAt

lemma coe_cut (hf : Regular f) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Continuous (fun x => f (cut z x)) := by
  filter_upwards [eventually_collar.mp hf.differentiable] with z hz
  exact continuous_iff_continuousAt.mpr fun x =>
    (hz x).continuousAt.comp (continuous_const.prodMk continuous_pt).continuousAt

lemma bounded (hf : Regular f) : ∃ C > (0:ℝ), ∀ᶠ y in collar, |f y| ≤ C := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max B 0 + 1, by positivity, collar_of_near fun x => ?_⟩
  have hb : |f (wall x)| ≤ max B 0 := (hB x (mem_univ x)).trans (le_max_left _ _)
  exact (((hf x).continuousAt.abs.eventually_lt continuousAt_const (by linarith :
    |f (wall x)| < max B 0 + 1))).mono fun _ h => h.le

lemma ne (hf : Regular f) (hn : ∀ x, f (wall x) ≠ 0) : ∀ᶠ y in collar, f y ≠ 0 :=
  collar_of_near fun x => (hf x).continuousAt.eventually_ne (hn x)

end Regular


/-- An error of order z^k, with a smooth remainder up to the wall.
The factorization itself is required only on the positive collar. -/
structure Flat (k : ℕ) (f : Scalar) : Prop where
  reg : Regular f
  factor : ∃ a : Scalar, Regular a ∧ ∀ᶠ p in collar, f p = p.1 ^ k * a p

namespace Flat

variable {k j : ℕ} {f g : Scalar}

lemma zero (k : ℕ) : Flat k (fun _ => 0) :=
  ⟨Regular.const _, fun _ => 0, Regular.const _, by simp⟩

lemma of_eq (hf : Regular f) (h : ∀ᶠ p in collar, f p = 0) : Flat k f :=
  ⟨hf, fun _ => 0, Regular.const _, by simpa using h⟩

lemma zpow (k : ℕ) : Flat k (fun p => p.1 ^ k) :=
  ⟨Regular.z.pow _, fun _ => 1, Regular.const _, by simp⟩

lemma z : Flat 1 Prod.fst := by simpa using zpow 1

lemma of_regular (hf : Regular f) : Flat 0 f :=
  ⟨hf, f, hf, by simp⟩

lemma congr (hf : Flat k f) (hg : Regular g) (he : ∀ᶠ p in collar, f p = g p) :
    Flat k g := by
  obtain ⟨a, ha, he'⟩ := hf.factor
  exact ⟨hg,a,ha, (he.and he').mono fun _ hy => hy.1.symm.trans hy.2⟩

lemma add (hf : Flat k f) (hg : Flat k g) : Flat k (fun p => f p + g p) := by
  obtain ⟨a, ha, he⟩ := hf.factor
  obtain ⟨b, hb, he'⟩ := hg.factor
  refine ⟨hf.reg.add hg.reg, _, ha.add hb, ?_⟩
  filter_upwards [he, he'] with p hp hp'
  rw [hp, hp', mul_add]

lemma neg (hf : Flat k f) : Flat k (fun p => -f p) := by
  obtain ⟨a,ha,he⟩ := hf.factor
  refine ⟨hf.reg.neg, _, ha.neg, ?_⟩
  filter_upwards [he] with p hp
  rw [hp, mul_neg]

lemma sub (hf : Flat k f) (hg : Flat k g) : Flat k (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : Flat k f) (hg : Flat j g) : Flat (k+j) (fun p => f p * g p) := by
  obtain ⟨a,ha,he⟩ := hf.factor
  obtain ⟨b,hb,he'⟩ := hg.factor
  refine ⟨hf.reg.mul hg.reg, _, ha.mul hb, ?_⟩
  filter_upwards [he,he'] with p hp hp'
  rw [hp,hp',pow_add,mul_mul_mul_comm]

lemma mul_right (hf : Flat k f) (hg : Regular g) : Flat k (fun p => f p * g p) :=
  hf.mul (of_regular hg)

lemma mul_left (hf : Flat k f) (hg : Regular g) : Flat k (fun p => g p * f p) := by
  simpa only [zero_add] using (of_regular hg).mul hf

lemma div_const (hf : Flat k f) (r : ℝ) : Flat k (fun p => f p / r) := by
  simpa only [div_eq_mul_inv] using hf.mul_right (Regular.const r⁻¹)

lemma lower (hf : Flat k f) (hj : j ≤ k) : Flat j f := by
  obtain ⟨a, ha, he⟩ := hf.factor
  refine ⟨hf.reg, _, (Regular.z.pow (k - j)).mul ha, ?_⟩
  filter_upwards [he] with p hp
  rw [hp, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]

lemma sum {ι : Type*} [Fintype ι] {a : ι → Scalar} (ha : ∀ i, Flat k (a i)) :
    Flat k (fun p => ∑ i, a i p) := by
  choose b hb he using fun i => (ha i).factor
  refine ⟨Regular.sum (fun i => (ha i).reg), _, Regular.sum hb, ?_⟩
  filter_upwards [eventually_all.mpr he] with p hp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hp i

lemma bound (hf : Flat k f) : ∃ C > (0:ℝ), ∀ᶠ p in collar, |f p| ≤ C * p.1 ^ k := by
  obtain ⟨a,ha,he⟩ := hf.factor
  obtain ⟨C,hC,hb⟩ := ha.bounded
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hb,collar_pos] with p hp hb' hz
  rw [hp, abs_mul, abs_of_pos (pow_pos hz _), mul_comm]
  exact mul_le_mul_of_nonneg_right hb' (pow_pos hz _).le

lemma vanish (hf : Flat k f) (hk : 0 < k) (x : Sph) : f (wall x) = 0 := by
  obtain ⟨a,ha,he⟩ := hf.factor
  have hc : Tendsto (fun z => cut z x) (𝓝[>] (0:ℝ)) (𝓝 (wall x)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hf' := (hf.reg x).continuousAt.tendsto.comp hc
  have h' := (((Regular.z.pow k).mul ha x).continuousAt.tendsto.comp hc).congr'
    ((eventually_collar.mp he).mono fun _ h => (h x).symm)
  simpa only [wall, cut, zero_pow hk.ne', zero_mul] using tendsto_nhds_unique hf' h'

end Flat

namespace Flat

variable {k j : ℕ} {f g : Scalar}

lemma div (hf : Flat k f) (hg : Regular g) (hn : ∀ x, g (wall x) ≠ 0) :
    Flat k (fun p => f p / g p) := by
  simpa only [div_eq_mul_inv] using hf.mul_right (hg.inv hn)

/-- Cancellation by a coefficient nonvanishing on the boundary. -/
lemma cancel_right (h : Flat k (fun p => f p * g p)) (hf : Regular f) (hg : Regular g)
    (hn : ∀ x, g (wall x) ≠ 0) : Flat k f := by
  refine (h.div hg hn).congr hf ?_
  filter_upwards [hg.ne hn] with p hp
  exact mul_div_cancel_right₀ _ hp

lemma sub_zero (hf : Flat k f) : Flat k (fun p => f p - 0) := by simpa using hf

end Flat

/-- Agreement modulo a smooth error of order z^k. -/
structure Agree (k : ℕ) (f g : Scalar) : Prop where
  left : Regular f
  right : Regular g
  err : Flat k (fun p => f p - g p)

namespace Agree

variable {k j : ℕ} {f g a b : Scalar}

lemma refl (k : ℕ) (hf : Regular f) : Agree k f f :=
  ⟨hf, hf, by simpa using Flat.zero k⟩

lemma of_eq (hf : Regular f) (hg : Regular g) (h : ∀ᶠ p in collar, f p = g p) :
    Agree k f g :=
  ⟨hf,hg,Flat.of_eq (hf.sub hg) (h.mono fun _ hp => sub_eq_zero.mpr hp)⟩

lemma of_flat (hf : Flat k f) : Agree k f (fun _ => 0) :=
  ⟨hf.reg,Regular.const _,hf.sub_zero⟩

lemma of_add (hf : Regular f) (hg : Flat k g) : Agree k (fun p => f p + g p) f :=
  ⟨hf.add hg.reg, hf, by simpa using hg⟩

lemma lower (h : Agree k f g) (hj : j ≤ k) : Agree j f g :=
  ⟨h.left,h.right,h.err.lower hj⟩

lemma symm (h : Agree k f g) : Agree k g f :=
  ⟨h.right,h.left,by simpa only [neg_sub] using h.err.neg⟩

lemma trans (h : Agree k f g) (h' : Agree k g a) : Agree k f a := by
  refine ⟨h.left,h'.right, (h.err.add h'.err).congr (h.left.sub h'.right) ?_⟩
  exact Eventually.of_forall fun _ => by ring

lemma add (h : Agree k f g) (h' : Agree k a b) :
    Agree k (fun p => f p + a p) (fun p => g p + b p) := by
  refine ⟨h.left.add h'.left,h.right.add h'.right,
    (h.err.add h'.err).congr ((h.left.add h'.left).sub (h.right.add h'.right)) ?_⟩
  exact Eventually.of_forall fun _ => by ring

lemma neg (h : Agree k f g) : Agree k (fun p => -f p) (fun p => -g p) := by
  refine ⟨h.left.neg,h.right.neg,h.err.neg.congr (h.left.neg.sub h.right.neg) ?_⟩
  exact Eventually.of_forall fun _ => by ring

lemma sub (h : Agree k f g) (h' : Agree k a b) :
    Agree k (fun p => f p - a p) (fun p => g p - b p) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma mul (h : Agree k f g) (h' : Agree k a b) :
    Agree k (fun p => f p * a p) (fun p => g p * b p) := by
  refine ⟨h.left.mul h'.left,h.right.mul h'.right,
    ((h.err.mul_right h'.left).add (h'.err.mul_left h.right)).congr
      ((h.left.mul h'.left).sub (h.right.mul h'.right)) ?_⟩
  exact Eventually.of_forall fun _ => by ring

lemma mul_left (h : Agree k f g) (ha : Flat j a) :
    Agree (j+k) (fun p => a p * f p) (fun p => a p * g p) := by
  refine ⟨ha.reg.mul h.left, ha.reg.mul h.right, ?_⟩
  simpa only [mul_sub] using ha.mul h.err

lemma sum {ι : Type*} [Fintype ι] {u v : ι → Scalar} (h : ∀ i, Agree k (u i) (v i)) :
    Agree k (fun p => ∑ i, u i p) (fun p => ∑ i, v i p) := by
  refine ⟨Regular.sum (fun i => (h i).left), Regular.sum (fun i => (h i).right), ?_⟩
  simpa only [Finset.sum_sub_distrib] using Flat.sum (fun i => (h i).err)

lemma boundary (h : Agree k f g) (hk : 0 < k) (x : Sph) : f (wall x) = g (wall x) :=
  sub_eq_zero.mp (h.err.vanish hk x)

end Agree

end NullPenrose.Uniformization.FG
end
