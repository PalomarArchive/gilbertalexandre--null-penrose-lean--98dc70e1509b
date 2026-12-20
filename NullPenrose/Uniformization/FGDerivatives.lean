module

public import NullPenrose.Uniformization.FGOrder

/-!
# Differentiating the one-sided angular expansion

Angular derivatives are along projections of the ambient coordinate axes.
Agreement on the unit sphere suffices to identify these derivatives, even
if the ambient extensions differ away from the sphere. Radial integration
uses the smooth divided difference on the closed parameter interval.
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

abbrev J := Fin 3

def axis (i : J) : V3 := Pi.single i 1

/-- Radial partial derivative, before imposing the null graph. -/
def dz (f : Scalar) (p : X) : ℝ := fderiv ℝ f p (1,0)

/-- The three projected angular derivatives avoid a singular polar frame. -/
def da (i : J) (f : Scalar) (p : X) : ℝ :=
  fderiv ℝ f p (0, project p.2 (axis i))

variable {f g : Scalar} {k : ℕ}

lemma Regular.dz (hf : Regular f) : Regular (FG.dz f) := by
  intro x
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) (wall x) := (hf x).fderiv_right (by simp)
  exact hd.clm_apply contDiffAt_const

lemma Regular.da (hf : Regular f) (i : J) : Regular (FG.da i f) := by
  intro x
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) (wall x) := (hf x).fderiv_right (by simp)
  have h : ContDiff ℝ ∞ (fun p : X => project p.2 (axis i)) := by
    simp only [project_apply, dotProduct]
    fun_prop
  exact hd.clm_apply (contDiffAt_const.prodMk h.contDiffAt)

lemma hasDerivAt_radial_slice {z : ℝ} {v : V3} (h : DifferentiableAt ℝ f (z,v)) :
    HasDerivAt (fun t => f (t,v)) (dz f (z,v)) z :=
  h.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const _ v))

lemma hasDerivAt_angular_slice {z : ℝ} {x : Sph} (h : DifferentiableAt ℝ f (cut z x)) (i : J) :
    HasDerivAt (fun t : ℝ => f (z, radial (pt x + t • axis i))) (da i f (cut z x)) 0 := by
  let c := fun t : ℝ => pt x + t • axis i
  have hc : HasDerivAt c (axis i) 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add (pt x)
  have hc0 : c 0 = pt x := by simp [c]
  have hr : HasFDerivAt radial (project (pt x)) (c 0) := by
    rw [hc0, ← fderiv_radial_pt]
    exact ((radial_smooth (show lift (pt x) ≠ 0 from Schauder.sph_ne_zero x)).differentiableAt
      one_ne_zero).hasFDerivAt
  have ha := (hasDerivAt_const (0:ℝ) z).prodMk (hr.comp_hasDerivAt 0 hc)
  have he : (z, radial (c 0)) = cut z x := by simp [hc0, cut]
  have h' := h
  rw [← he] at h'
  have hh := h'.hasFDerivAt.comp_hasDerivAt 0 ha
  simp only [Function.comp_def, he] at hh
  exact hh

lemma da_const_on_sphere {z : ℝ} {x : Sph} (h : DifferentiableAt ℝ f (cut z x))
    (he : ∀ y, f (cut z y) = f (cut z x)) (i : J) : da i f (cut z x) = 0 := by
  have h' := hasDerivAt_angular_slice h i
  have hc : (fun t : ℝ => f (z, radial (pt x + t • axis i))) =
      fun _ => f (cut z x) := funext fun t => he (pole (pt x + t • axis i))
  rw [hc] at h'
  exact h'.unique (hasDerivAt_const _ _)

lemma Flat.da (hf : Flat k f) (i : J) : Flat k (FG.da i f) := by
  obtain ⟨a,ha,he⟩ := hf.factor
  refine ⟨hf.reg.da i, _, ha.da i, eventually_collar.mpr ?_⟩
  filter_upwards [eventually_collar.mp he, eventually_collar.mp hf.reg.differentiable,
    eventually_collar.mp ha.differentiable] with z hz hF hA
  intro x
  have hh := hasDerivAt_angular_slice (hF x) i
  have h' := (hasDerivAt_angular_slice (hA x) i).const_mul (z ^ k)
  have hc : (fun t : ℝ => f (z, radial (pt x + t • axis i))) =
      fun t => z ^ k * a (z, radial (pt x + t • axis i)) :=
    funext fun t => hz (pole (pt x + t • axis i))
  rw [hc] at hh
  exact hh.unique h'

lemma Agree.da (h : Agree k f g) (i : J) : Agree k (FG.da i f) (FG.da i g) := by
  refine ⟨h.left.da i,h.right.da i,
    (h.err.da i).congr ((h.left.da i).sub (h.right.da i)) ?_⟩
  filter_upwards [h.left.differentiable, h.right.differentiable] with p hp hq
  unfold FG.da
  exact congrArg (fun L : X →L[ℝ] ℝ => L (0,project p.2 (axis i)))
    (hp.hasFDerivAt.sub hq.hasFDerivAt).fderiv

/-- The integral formula for the divided remainder, also defined at z = 0. -/
def primitive (k : ℕ) (a : Scalar) (p : X) : ℝ :=
  ∫ u in Ioc (0:ℝ) 1, u ^ k * a (u * p.1, p.2)

lemma Regular.primitive (ha : Regular f) (k : ℕ) : Regular (FG.primitive k f) := by
  intro x
  apply contDiffAt_infty.mpr
  intro n
  let G := fun (p : X) (u : ℝ) => u ^ k * f (u * p.1, p.2)
  have h : ∀ᶠ p in 𝓝 (wall x), ∀ u ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ n (Function.uncurry G) (p,u) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro u _
    have hh : ContDiffAt ℝ n f (u * (wall x).1,(wall x).2) := by
      rw [show (u * (wall x).1,(wall x).2) = wall x by simp [wall,cut]]
      exact (ha x).of_le (by simp)
    have hG : ContDiffAt ℝ n (Function.uncurry G) (wall x,u) :=
      (contDiffAt_snd.pow _).mul (hh.comp (f := fun p : X × ℝ =>
        (p.2 * p.1.1, p.1.2)) _ (by fun_prop))
    exact hG.eventually (by simp)
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp h
  have hu : ContDiffOn ℝ n (Function.uncurry G) (s ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (hs hp.1 p.2 hp.2).contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (𝕜 := ℝ) (μ := volume)
    (f := G) (n := n) (s₀ := Ioc 0 1) (k := Icc 0 1) ho isCompact_Icc
    Ioc_subset_Icc_self hu (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  exact hi.contDiffAt (ho.mem_nhds hx)

lemma primitive_identity {a : Scalar} {z : ℝ} (hz : 0 < z) (x : Sph)
    (hd : ∀ t ∈ Icc 0 z, DifferentiableAt ℝ f (cut t x))
    (ha : ∀ t ∈ Icc 0 z, ContinuousAt a (cut t x))
    (he : ∀ t ∈ Ioo 0 z, dz f (cut t x) = t ^ k * a (cut t x)) :
    f (cut z x) - f (wall x) = z ^ (k+1) * primitive k a (cut z x) := by
  let G := fun u : ℝ => f (cut (u * z) x)
  let G' := fun u : ℝ => z ^ (k+1) * (u ^ k * a (cut (u * z) x))
  have hle (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : u * z ∈ Icc 0 z :=
    ⟨mul_nonneg hu.1 hz.le, mul_le_of_le_one_left hz.le hu.2⟩
  have h (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt G (dz f (cut (u*z) x) * z) u := by
    have h' := (hasDerivAt_radial_slice (hd _ (hle u hu))).comp u ((hasDerivAt_id' u).mul_const z)
    rw [one_mul] at h'
    exact h'
  have hg (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt G (G' u) u := by
    refine (h u (Ioo_subset_Icc_self hu)).congr_deriv ?_
    rw [he _ ⟨mul_pos hu.1 hz, mul_lt_of_lt_one_left hz hu.2⟩]
    unfold G'
    ring
  have hc : ContinuousOn G' (Icc (0:ℝ) 1) := by
    intro u hu
    exact (continuousAt_const.mul ((continuousAt_id.pow _).mul
      ((ha _ (hle u hu)).comp (f := fun u => cut (u*z) x)
        (by unfold cut; fun_prop)))).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0:ℝ) ≤ 1)
    (f := G) (f' := G') (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    hg (hc.intervalIntegrable_of_Icc zero_le_one)
  unfold G' at hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one] at hi
  simpa only [G, one_mul, zero_mul, wall, primitive, cut] using hi.symm

/-- Radial integration gains exactly one order and preserves the full smooth
boundary germ. No extension of the equation to negative z is required. -/
theorem Flat.of_dz (hf : Regular f) (h0 : ∀ x, f (wall x) = 0)
    (hd : Flat k (dz f)) : Flat (k+1) f := by
  obtain ⟨a,ha,h⟩ := hd.factor
  obtain ⟨r,hr,he⟩ := collar_Ioo ((h.and hf.differentiable).and ha.differentiable)
  refine ⟨hf, _, ha.primitive k, eventually_collar.mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with z hz
  intro x
  have hD (t : ℝ) (ht : t ∈ Icc 0 z) :
      DifferentiableAt ℝ f (cut t x) ∧ ContinuousAt a (cut t x) := by
    rcases ht.1.eq_or_lt with ht0 | ht0
    · subst t
      exact ⟨(hf x).differentiableAt (by simp), (ha x).continuousAt⟩
    have h' := he t ⟨ht0, ht.2.trans_lt hz.2⟩ x
    exact ⟨h'.1.2,h'.2.continuousAt⟩
  have hi := primitive_identity (f := f) (a := a) (k := k) hz.1 x
    (fun t ht => (hD t ht).1) (fun t ht => (hD t ht).2)
    (fun t ht => (he t ⟨ht.1, ht.2.trans hz.2⟩ x).1.1)
  rw [h0, _root_.sub_zero] at hi
  exact hi

lemma Flat.of_vanish (hf : Regular f) (h0 : ∀ x, f (wall x) = 0) : Flat 1 f :=
  of_dz hf h0 (Flat.of_regular hf.dz)

lemma Flat.of_da (i : J) (hf : Regular f)
    (hc : ∀ z x y, f (cut z x) = f (cut z y)) : Flat k (FG.da i f) := by
  refine Flat.of_eq (hf.da i) (eventually_collar.mpr ?_)
  filter_upwards [eventually_collar.mp hf.differentiable] with z hz
  exact fun x => da_const_on_sphere (hz x) (fun y => hc z y x) i

lemma Agree.da_flat (h : Agree k f g) (hc : ∀ z x y, g (cut z x) = g (cut z y)) (i : J) :
    Flat k (FG.da i f) := by
  have hf := (h.da i).err.add (Flat.of_da i h.right hc)
  simpa using hf

lemma da_log (i : J) (hf : Regular f) (hne : ∀ x, f (wall x) ≠ 0) :
    ∀ᶠ p in collar, da i (fun y => Real.log (f y)) p = da i f p / f p := by
  filter_upwards [hf.differentiable,hf.ne hne] with p hp hn
  have h := (hp.hasFDerivAt.log hn).fderiv
  unfold da
  rw [h, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma Flat.da_log (i : J) (hf : Regular f) (hne : ∀ x, f (wall x) ≠ 0)
    (hd : Flat k (FG.da i f)) : Flat k (FG.da i (fun p => Real.log (f p))) :=
  (hd.div hf hne).congr ((hf.log hne).da i) ((FG.da_log i hf hne).mono fun _ h => h.symm)

end NullPenrose.Uniformization.FG
end
