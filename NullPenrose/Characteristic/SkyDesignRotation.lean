module

public import NullPenrose.Characteristic.CapFamily

/-!
# First variation of a zonal average

Infinitesimal rotations are divergence free on the unit sphere. Applying
that identity to a function times the primitive of a zonal profile gives
a recursion removing a Cartesian coordinate from the integrand.
-/

@[expose] public section

set_option autoImplicit false

namespace NullPenrose.Characteristic.SkyDesign

noncomputable section

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.SphereGreenOperator NullPenrose.Characteristic.ZonalCaps


/-- The infinitesimal rotation `x ↦ xᵢ c − (x·c) eᵢ`. -/
def spin (i : Fin 3) (c : V3) : V3 →L[ℝ] V3 :=
  mkCLM (fun x => x i • c - (x ⬝ᵥ c) • Pi.single i 1)
    (fun x y => by rw [Pi.add_apply, add_smul, add_dotProduct, add_smul]; abel)
    (fun a x => by rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, smul_eq_mul,
      smul_sub, smul_smul, smul_smul])

lemma spin_apply (i : Fin 3) (c x : V3) :
    spin i c x = x i • c - (x ⬝ᵥ c) • Pi.single i 1 := rfl

lemma spin_skew (i : Fin 3) (c x y : V3) :
    spin i c x ⬝ᵥ y = -(x ⬝ᵥ spin i c y) := by
  rw [spin_apply, spin_apply, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single,
    single_dotProduct, dotProduct_comm c y]
  simp only [smul_eq_mul]
  ring

lemma spin_dot {c : V3} (hc : c ⬝ᵥ c = 1) (i : Fin 3) (x : V3) :
    spin i c x ⬝ᵥ c = x i - (x ⬝ᵥ c) * c i := by
  rw [spin_apply, sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, hc]
  simp

lemma spin_sum (i : Fin 3) (c x : V3) :
    spin i c x = ∑ j, c j • spin i (Pi.single j 1) x := by
  ext k
  simp only [spin_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct_single, mul_one, mul_sub, Finset.sum_sub_distrib]
  have h (j : Fin 3) : c j * (x j * Pi.single (M := fun _ : Fin 3 => ℝ) i 1 k) =
      x j * c j * Pi.single (M := fun _ : Fin 3 => ℝ) i 1 k := by ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  simp [dotProduct, Pi.single_apply, mul_comm]

/-- Rotation in the `ij` plane acting as a first order differential operator. -/
def angular (i j : Fin 3) (h : V3 → ℝ) (x : V3) :=
  fderiv ℝ h x (spin i (Pi.single j 1) x)

lemma continuous_angular (i j : Fin 3) {h : V3 → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (angular i j h) :=
  (hh.continuous_fderiv one_ne_zero).clm_apply (spin i (Pi.single j 1)).continuous

lemma mean_rotation (i : Fin 3) (c : V3) {h : V3 → ℝ} (hh : ContDiff ℝ 1 h) :
    smean (fun x => fderiv ℝ h x (spin i c x)) = 0 := by
  have hb : ContDiff ℝ 1 fun x => h x • spin i c x := hh.smul (spin i c).contDiff
  have h := integral_divS_skyProb hb (fun x _ => by
    rw [smul_dotProduct, skew_self (spin_skew i c), smul_zero])
  simp_rw [divS_smul_skew hh (spin_skew i c)] at h
  exact h

/-- A global primitive. Local smoothness of the profile beyond continuity
is unnecessary. -/
def primitive (F : ℝ → ℝ) (t : ℝ) := ∫ u in (0 : ℝ)..t, F u

lemma primitive_deriv {F : ℝ → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt (primitive F) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt

lemma primitive_smooth {F : ℝ → ℝ} (hF : Continuous F) : ContDiff ℝ 1 (primitive F) := by
  have h : deriv (primitive F) = F := funext fun t => (primitive_deriv hF t).deriv
  exact contDiff_one_iff_deriv.mpr ⟨fun t => (primitive_deriv hF t).differentiableAt, h.symm ▸ hF⟩

/-- A continuous profile tested against an ambient function. -/
def zonal (h : V3 → ℝ) (F : ℝ → ℝ) (c : V3) :=
  smean fun x => h x * F (x ⬝ᵥ c)

lemma integrable_zonal {h : V3 → ℝ} (hh : Continuous h) {F : ℝ → ℝ} (hF : Continuous F)
    (c : V3) :
    Integrable (fun ω : ℝ × ℝ => h (nVec ω.1 ω.2) * F (nVec ω.1 ω.2 ⬝ᵥ c)) skyProb :=
  integrable_comp (hh.mul (hF.comp (continuous_id.dotProduct continuous_const)))

lemma rotation_product {h : V3 → ℝ} (hh : ContDiff ℝ 1 h) {F : ℝ → ℝ} (hF : Continuous F)
    {c : V3} (hc : c ⬝ᵥ c = 1) (i : Fin 3) (x : V3) :
    fderiv ℝ (fun y => h y * primitive F (y ⬝ᵥ c)) x (spin i c x) =
      x i * h x * F (x ⬝ᵥ c) - c i * (h x * ((x ⬝ᵥ c) * F (x ⬝ᵥ c))) +
      ∑ j, c j * (angular i j h x * primitive F (x ⬝ᵥ c)) := by
  have hg := (primitive_deriv hF (x ⬝ᵥ c)).comp_hasFDerivAt x (CapFamily.hasFDerivAt_dot c x)
  have he := (((hh.differentiable one_ne_zero) x).hasFDerivAt.mul hg).fderiv
  change fderiv ℝ (h * (primitive F ∘ fun y => y ⬝ᵥ c)) x (spin i c x) = _
  rw [he]
  simp only [add_apply, smul_apply,
    smul_eq_mul, Function.comp_apply, CapFamily.dotL_apply, spin_dot hc]
  rw [spin_sum i c x]
  simp only [map_sum, map_smul, smul_eq_mul, angular]
  simp_rw [← mul_assoc (c _) _ (primitive _ _)]
  rw [← Finset.sum_mul]
  ring

/-- Integration by parts lowers the number of coordinate factors by one.
Only linear functions of the center occur outside the new integrals. -/
theorem zonal_coord {h : V3 → ℝ} (hh : ContDiff ℝ 1 h) {F : ℝ → ℝ} (hF : Continuous F)
    {c : V3} (hc : c ⬝ᵥ c = 1) (i : Fin 3) :
    zonal (fun x => x i * h x) F c =
      c i * zonal h (fun t => t * F t) c -
      ∑ j, c j * zonal (angular i j h) (primitive F) c := by
  have hg : ContDiff ℝ 1 (fun x : V3 => h x * primitive F (x ⬝ᵥ c)) :=
    hh.mul ((primitive_smooth hF).comp (contDiff_dot contDiff_id contDiff_const))
  have e := mean_rotation i c hg
  unfold smean at e
  simp_rw [rotation_product hh hF hc] at e
  have hx := integrable_zonal ((continuous_apply i).mul hh.continuous) hF c
  have ht := (integrable_zonal hh.continuous (continuous_id.mul hF) c).const_mul (c i)
  have ha (j : Fin 3) :=
    (integrable_zonal (continuous_angular i j hh) (primitive_smooth hF).continuous c).const_mul (c j)
  simp only [Pi.mul_apply, id_eq] at hx ht
  rw [integral_add (hx.sub' ht) (integrable_finsetSum Finset.univ fun j _ => ha j),
    integral_sub hx ht, integral_finsetSum _ (fun j _ => ha j)] at e
  simp_rw [integral_const_mul] at e
  unfold zonal smean
  linarith only [e]

end

end NullPenrose.Characteristic.SkyDesign
