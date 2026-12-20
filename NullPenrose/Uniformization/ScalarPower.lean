module

public import NullPenrose.Uniformization.HolderExponent

/-!
# The real Banach algebra `C^{0,a}(S²)`

The norm is the supremum norm plus the Hölder seminorm in chord
distance. The chord is used throughout the kernel estimates. The
seminorm is defined by the least nonnegative constant in the Hölder
inequality, so it needs no division at coincident points.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Filter Topology Function
open NullPenrose.Fit NullPenrose.SphereGreenOperator
open NullPenrose.Potential.Schauder

/-- The subalgebra of Hölder continuous scalar functions. -/
def powerAlg (e : Exponent) : Subalgebra ℝ SF where
  carrier := {f | HasPower e f}
  mul_mem' := fun hf hg => hf.mul hg
  add_mem' := fun hf hg => HasPower.add hf hg
  algebraMap_mem' := fun r => HasPower.const e r

/-- A separate type because the Hölder norm is stronger than the
supremum norm on the ambient continuous functions. -/
def HolderSpace (e : Exponent) := ↥(powerAlg e)

namespace HolderSpace

variable {e : Exponent}

instance : CommRing (HolderSpace e) := inferInstanceAs (CommRing ↥(powerAlg e))
instance : Algebra ℝ (HolderSpace e) := inferInstanceAs (Algebra ℝ ↥(powerAlg e))

def sf (f : HolderSpace e) : SF := (show ↥(powerAlg e) from f).val

instance : CoeFun (HolderSpace e) (fun _ => Sph → ℝ) := ⟨fun f => f.sf⟩

lemma holder (f : HolderSpace e) : HasPower e f := (show ↥(powerAlg e) from f).property

def ofHolder (f : Sph → ℝ) (h : HasPower e f) : HolderSpace e :=
  (⟨⟨f, h.continuous⟩, h⟩ : ↥(powerAlg e))

@[simp] lemma ofHolder_apply (f : Sph → ℝ) (h : HasPower e f) (x : Sph) :
    ofHolder f h x = f x := rfl

@[ext] theorem ext {f g : HolderSpace e} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

@[simp] lemma zero_apply (x : Sph) : (0:HolderSpace e) x = 0 := rfl
@[simp] lemma one_apply (x : Sph) : (1:HolderSpace e) x = 1 := rfl
@[simp] lemma add_apply (f g : HolderSpace e) (x : Sph) : (f + g) x = f x + g x := rfl
@[simp] lemma sub_apply (f g : HolderSpace e) (x : Sph) : (f - g) x = f x - g x := rfl
@[simp] lemma mul_apply (f g : HolderSpace e) (x : Sph) : (f * g) x = f x * g x := rfl
@[simp] lemma smul_apply (r : ℝ) (f : HolderSpace e) (x : Sph) : (r • f) x = r * f x := rfl

/-- Admissible Hölder constants. -/
def bounds (f : HolderSpace e) := {H : ℝ | 0 ≤ H ∧ HolderPower e f H}

def semi (f : HolderSpace e) : ℝ := sInf f.bounds

lemma bounds_nonempty (f : HolderSpace e) : f.bounds.Nonempty := f.holder
lemma bounds_bddBelow (f : HolderSpace e) : BddBelow f.bounds := ⟨0, fun _ h => h.1⟩
lemma semi_nonneg (f : HolderSpace e) : 0 ≤ f.semi :=
  le_csInf f.bounds_nonempty fun _ h => h.1

lemma semi_le {f : HolderSpace e} {H : ℝ} (hH : 0 ≤ H) (h : HolderPower e f H) : f.semi ≤ H :=
  csInf_le f.bounds_bddBelow (show H ∈ f.bounds from ⟨hH, h⟩)

lemma semi_spec (f : HolderSpace e) : HolderPower e f f.semi := by
  intro x y
  rcases (norm_nonneg ((x:Fit.E3) - y)).eq_or_lt with h | h
  · have he := sph_eq_of_norm_sub h.symm
    simp [he, Real.zero_rpow (exponent_pos e).ne']
  have hs := Real.rpow_pos_of_pos h e.val
  apply (div_le_iff₀ hs).mp
  exact le_csInf f.bounds_nonempty fun H hH => (div_le_iff₀ hs).mpr (hH.2 x y)

lemma semi_add (f g : HolderSpace e) : (f + g).semi ≤ f.semi + g.semi :=
  semi_le (add_nonneg f.semi_nonneg g.semi_nonneg) (f.semi_spec.add g.semi_spec)

lemma semi_smul_le (c : ℝ) (f : HolderSpace e) : (c • f).semi ≤ ‖c‖ * f.semi := by
  refine semi_le (mul_nonneg (norm_nonneg _) f.semi_nonneg) ?_
  intro x y
  rw [smul_apply, smul_apply, ← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (f.semi_spec x y) (norm_nonneg _)

lemma semi_smul (c : ℝ) (f : HolderSpace e) : (c • f).semi = ‖c‖ * f.semi := by
  refine le_antisymm (semi_smul_le _ _) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [norm_zero, zero_mul]; exact semi_nonneg _
  have h := semi_smul_le c⁻¹ (c • f)
  rw [inv_smul_smul₀ hc, norm_inv, ← div_eq_inv_mul] at h
  rw [mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr hc)).mp h

lemma semi_mul (f g : HolderSpace e) :
    (f * g).semi ≤ ‖f.sf‖ * g.semi + ‖g.sf‖ * f.semi := by
  have hf := f.semi_nonneg
  have hg := g.semi_nonneg
  refine semi_le (by positivity) ?_
  intro x y
  rw [mul_apply, mul_apply, show f x * g x - f y * g y =
    f x * (g x - g y) + g y * (f x - f y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul (f.sf.norm_coe_le_norm x) (g.semi_spec x y)
    (norm_nonneg _) (norm_nonneg _)) (mul_le_mul (g.sf.norm_coe_le_norm y) (f.semi_spec x y)
    (norm_nonneg _) (norm_nonneg _))

instance : Norm (HolderSpace e) := ⟨fun f => ‖f.sf‖ + f.semi⟩

lemma norm_def (f : HolderSpace e) : ‖f‖ = ‖f.sf‖ + f.semi := rfl

lemma norm_value (f : HolderSpace e) (x : Sph) : ‖f x‖ ≤ ‖f‖ :=
  (f.sf.norm_coe_le_norm x).trans (le_add_of_nonneg_right f.semi_nonneg)

lemma semi_le_norm (f : HolderSpace e) : f.semi ≤ ‖f‖ := le_add_of_nonneg_left (norm_nonneg f.sf)
lemma sf_le_norm (f : HolderSpace e) : ‖f.sf‖ ≤ ‖f‖ := le_add_of_nonneg_right f.semi_nonneg

lemma norm_holder (f : HolderSpace e) : HolderPower e f ‖f‖ := fun x y =>
  (f.semi_spec x y).trans (mul_le_mul_of_nonneg_right f.semi_le_norm (Real.rpow_nonneg (norm_nonneg _) e.val))

theorem normCore : NormedSpace.Core ℝ (HolderSpace e) where
  norm_nonneg f := add_nonneg (norm_nonneg f.sf) f.semi_nonneg
  norm_smul c f := by
    rw [norm_def, norm_def, semi_smul, mul_add, show sf (c • f) = c • f.sf from rfl, norm_smul]
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def, show sf (f + g) = f.sf + g.sf from rfl]
    linarith [norm_add_le f.sf g.sf, semi_add f g]
  norm_eq_zero_iff f := by
    constructor
    · intro h
      ext x
      exact norm_le_zero_iff.mp ((f.norm_value x).trans h.le)
    · rintro rfl
      have h : semi (0 : HolderSpace e) = 0 := le_antisymm (semi_le le_rfl (by intro x y; simp)) (semi_nonneg _)
      rw [norm_def, h, show sf (0 : HolderSpace e) = 0 from rfl, norm_zero, add_zero]

instance : NormedAddCommGroup (HolderSpace e) := NormedAddCommGroup.ofCore normCore

instance : NormedCommRing (HolderSpace e) where
  __ : NormedAddCommGroup (HolderSpace e) := inferInstance
  __ : CommRing (HolderSpace e) := inferInstance
  norm_mul_le f g := by
    rw [norm_def, norm_def, norm_def, show sf (f * g) = f.sf * g.sf from rfl]
    nlinarith [norm_mul_le f.sf g.sf, semi_mul f g, mul_nonneg f.semi_nonneg g.semi_nonneg]

instance : NormedAlgebra ℝ (HolderSpace e) where
  __ : Algebra ℝ (HolderSpace e) := inferInstance
  norm_smul_le c f := (normCore.norm_smul c f).le

/-- Continuous inclusion in the supremum norm. -/
def forget : HolderSpace e →L[ℝ] SF :=
  LinearMap.mkContinuous
    ({ toFun := sf, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : HolderSpace e →ₗ[ℝ] SF)
    1 (fun f => by rw [one_mul]; exact f.sf_le_norm)

@[simp] lemma forget_apply (f : HolderSpace e) : forget f = f.sf := rfl

/-- Point evaluation as a continuous real algebra homomorphism. -/
def atSky (x : Sph) : HolderSpace e →A[ℝ] ℝ where
  toFun f := f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := (ContinuousMap.evalCLM ℝ x).continuous.comp forget.continuous

@[simp] lemma atSky_apply (x : Sph) (f : HolderSpace e) : atSky x f = f x := rfl

/-- The Hölder bound survives a uniform limit. -/
lemma holder_limit {u : ℕ → (HolderSpace e)} {g : SF} (ht : Tendsto (fun n => (u n).sf) atTop (𝓝 g))
    {a : HolderSpace e} {ε : ℝ} (h : ∀ᶠ n in atTop, ‖u n - a‖ ≤ ε) :
    HolderPower e (fun x => g x - a x) ε := by
  intro x y
  have he (x : Sph) : Tendsto (fun n => u n x) atTop (𝓝 (g x)) :=
    ((ContinuousMap.evalCLM ℝ x).continuous.tendsto g).comp ht
  refine le_of_tendsto (((he x).sub_const (a x)).sub ((he y).sub_const (a y))).norm ?_
  filter_upwards [h] with n hn
  exact ((u n - a).norm_holder x y).trans (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (norm_nonneg _) e.val))

instance : CompleteSpace (HolderSpace e) := Metric.complete_of_cauchySeq_tendsto fun u hu => by
  have hs : CauchySeq (fun n => (u n).sf) := forget.uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hs
  have hh (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, HolderPower e (fun x => g x - u n x) ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    apply holder_limit hg
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [← dist_eq_norm]
    exact (hN m hm n hn).le
  obtain ⟨n, hn⟩ := (hh 1 one_pos).exists
  have hmem : HasPower e g := by
    have hi : HasPower e (fun x => g x - u n x) := ⟨1, zero_le_one, hn⟩
    simpa using hi.add (u n).holder
  let f := ofHolder g hmem
  refine ⟨f, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have h₂ := half_pos hε
  filter_upwards [hh _ h₂, Metric.tendsto_nhds.mp hg _ h₂] with m hm hsm
  rw [dist_comm, dist_eq_norm, norm_def]
  have hsemi : semi (f - u m) ≤ ε / 2 := semi_le h₂.le hm
  rw [dist_comm, dist_eq_norm] at hsm
  change ‖g - (u m).sf‖ + _ < ε
  linarith

end HolderSpace

end

end NullPenrose.Uniformization
