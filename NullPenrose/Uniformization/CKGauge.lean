module

public import NullPenrose.Uniformization.CKChart

/-!
# The normalized inverse of the trace-free deformation operator

The two vector moments of a tangent field are its pairings with rotations
and boosts. Inverting the finite Gram operator gives the orthogonal
projection onto those fields with respect to normalized round area.
The stereographic classification identifies the whole kernel, so the
solution perpendicular to these six fields is unique on the sphere.
-/

@[expose] public section

namespace NullPenrose.Uniformization.CK

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open MeasureTheory Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder

/-- The actual `L²` condition against the rotation and boost fields. -/
def Gauge (g : Sph → V3) : Prop :=
  ∀ ω w, ∫ x, g x ⬝ᵥ sixField ω w (pt x) ∂skyMeasure = 0

lemma cont_six (ω w : V3) : Continuous (sixField ω w) :=
  (Potential.crossL ω).continuous.add
    (continuous_const.sub ((dotLV w).continuous.smul continuous_id))

lemma cont_dot {g h : Sph → V3} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => g x ⬝ᵥ h x) := by
  simp only [dotProduct, Fin.sum_univ_three]
  fun_prop

lemma cont_cross {g : Sph → V3} (hg : Continuous g) :
    Continuous (fun x => pt x ⨯₃ g x) := by
  have hp := continuous_pt
  simp only [cross_apply]
  fun_prop

lemma Gauge.sub {g h : Sph → V3} (h₁ : Gauge g) (h₂ : Gauge h)
    (hg : Continuous g) (hh : Continuous h) :
    Gauge (fun x => g x - h x) := by
  intro ω w
  have hc : Continuous (fun x => sixField ω w (pt x)) := (cont_six ω w).comp continuous_pt
  simp_rw [sub_dotProduct]
  rw [integral_sub (integrable_of_cont (cont_dot hg hc)) (integrable_of_cont (cont_dot hh hc)),
    h₁, h₂, sub_zero]

lemma zero_of_self_pair {g : Sph → V3} (hg : Continuous g)
    (h : ∫ x, g x ⬝ᵥ g x ∂skyMeasure = 0) : ∀ x, g x = 0 := by
  intro x
  ext i
  have h₁ : Continuous (fun x => g x i) := (coord i).continuous.comp hg
  apply eq_zero_of_integral_sq h₁ _ x
  refine le_antisymm (le_trans ?_ h.le) (integral_nonneg (fun _ => sq_nonneg _))
  apply integral_mono (integrable_of_cont (h₁.pow 2)) (integrable_of_cont (cont_dot hg hg))
  intro y
  change g y i ^ 2 ≤ g y ⬝ᵥ g y
  rw [dot3]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (g y 0), sq_nonneg (g y 1), sq_nonneg (g y 2)]

abbrev Param := V3 × V3

def moments (g : Sph → V3) : Param :=
  (∫ x, pt x ⨯₃ g x ∂skyMeasure, ∫ x, g x ∂skyMeasure)

lemma moments_sub {g h : Sph → V3} (hg : Continuous g) (hh : Continuous h) :
    moments (fun x => g x - h x) = moments g - moments h := by
  unfold moments
  simp only [map_sub]
  rw [integral_sub (integrable_of_cont (cont_cross hg)) (integrable_of_cont (cont_cross hh)),
    integral_sub (integrable_of_cont hg) (integrable_of_cont hh)]
  rfl

/-- For a tangent field the angular and translational moments test exactly
the six conformal Killing modes. -/
theorem gauge_of_moments {g : Sph → V3} (hg : Continuous g)
    (ht : ∀ x, pt x ⬝ᵥ g x = 0) (hm : moments g = 0) : Gauge g := by
  intro ω w
  have he (x : Sph) : g x ⬝ᵥ sixField ω w (pt x) =
      dotLV ω (pt x ⨯₃ g x) + dotLV w (g x) := by
    rw [sixField, rotField, boostField, dotProduct_add, dotProduct_sub, dotProduct_smul,
      dotProduct_comm (g x) (pt x), ht, smul_zero, sub_zero, triple_product_permutation,
      dotProduct_comm (g x) w]
    rfl
  simp_rw [he]
  rw [integral_add ((dotLV ω).integrable_comp (integrable_of_cont (cont_cross hg)))
    ((dotLV w).integrable_comp (integrable_of_cont hg)),
    (dotLV ω).integral_comp_comm (integrable_of_cont (cont_cross hg)),
    (dotLV w).integral_comp_comm (integrable_of_cont hg)]
  change dotLV ω (moments g).1 + dotLV w (moments g).2 = 0
  simp [hm]

def six (p : Param) (x : Sph) := sixField p.1 p.2 (pt x)

lemma continuous_six (p : Param) : Continuous (six p) := (cont_six _ _).comp continuous_pt

lemma six_add (p q : Param) (x : Sph) : six (p + q) x = six p x + six q x := by
  simp only [six, sixField, rotField, boostField, Prod.fst_add, Prod.snd_add, map_add,
    add_dotProduct, add_smul, LinearMap.add_apply]
  abel

lemma six_smul (c : ℝ) (p : Param) (x : Sph) : six (c • p) x = c • six p x := by
  simp only [six, sixField, rotField, boostField, Prod.smul_fst, Prod.smul_snd, map_smul,
    LinearMap.smul_apply, smul_dotProduct, smul_eq_mul, smul_add, smul_sub, smul_smul]

/-- The Gram endomorphism in the rotation and boost parameters. -/
def gram : Param →ₗ[ℝ] Param where
  toFun p := moments (six p)
  map_add' p q := by
    simp only [moments, six_add, map_add]
    rw [integral_add (integrable_of_cont (cont_cross (continuous_six p)))
      (integrable_of_cont (cont_cross (continuous_six q))),
      integral_add (integrable_of_cont (continuous_six p))
      (integrable_of_cont (continuous_six q))]
    rfl
  map_smul' c p := by
    simp only [moments, six_smul, map_smul, integral_smul, RingHom.id_apply]
    rfl

lemma six_independent {p : Param} (h : ∀ x, six p x = 0) : p = 0 := by
  obtain ⟨ω, w⟩ := p
  have hc (z : ℂ) : Chart.coeff (sixField ω w) z = 0 := by
    have hz : sixField ω w (Chart.point z) = 0 := h (Chart.sky z)
    simp [Chart.coeff, hz]
  have h₀ := hc 0
  have hp := hc 1
  have hn := hc (-1)
  rw [Chart.coeff_six, Complex.ext_iff] at h₀ hp hn
  simp [Chart.B, Chart.C] at h₀ hp hn
  change w 0 * 2⁻¹ - ω 1 * 2⁻¹ = 0 ∧ w 1 * 2⁻¹ + ω 0 * 2⁻¹ = 0 at h₀
  change w 2 - ω 1 = 0 ∧ w 1 + ω 2 = 0 at hp
  change -w 2 - ω 1 = 0 ∧ w 1 + -ω 2 = 0 at hn
  apply Prod.ext
  · change ω = 0
    ext i
    fin_cases i <;> simp <;> linarith
  · change w = 0
    ext i
    fin_cases i <;> simp <;> linarith

theorem gram_bijective : Bijective gram := by
  have hi : Injective gram := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro p hp
    have hg := gauge_of_moments (continuous_six p)
      (fun x => Chart.six_tan _ _ _ (pt_dot_self x)) hp
    exact six_independent (zero_of_self_pair (continuous_six p) (hg p.1 p.2))
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

lemma Field.continuous {Y : V3 → V3} (h : Field Y) :
    Continuous (fun x => Y (pt x)) := continuous_pi (fun i => (h.val i).continuous)

lemma field_six (ω w : V3) : Field (sixField ω w) := by
  have hr (x : V3) : HasFDerivAt (sixField ω w) (Potential.crossL ω + boostD w x) x :=
    (hasFDerivAt_rotField ω x).add (hasFDerivAt_boostField w x)
  have hv := holder_pt (dotLV w)
  refine ⟨fun x => ?_, fun i => ?_, fun u i => ?_, fun x => Chart.six_tan _ _ _ (pt_dot_self x)⟩
  · exact (Potential.crossL ω).contDiff.contDiffAt.add
      (contDiffAt_const.sub ((dotLV w).contDiff.contDiffAt.smul contDiffAt_id))
  · exact (holder_pt ((coord i).comp (Potential.crossL ω))).add
      (holder_sub (holder_const _) (holder_mul hv (holder_coord i)))
  · simp only [(hr _).fderiv, add_apply, boostD_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg]
    exact holder_sub (holder_const _) ((holder_mul (holder_const _) (holder_coord i)).add
      (holder_mul hv (holder_const _)))

lemma Field.sub {Y Z : V3 → V3} (hY : Field Y) (hZ : Field Z) : Field (Y - Z) := by
  have hd (x : Sph) : fderiv ℝ (Y - Z) (pt x) =
      fderiv ℝ Y (pt x) - fderiv ℝ Z (pt x) :=
    fderiv_sub ((hY.c1 x).differentiableAt one_ne_zero)
      ((hZ.c1 x).differentiableAt one_ne_zero)
  refine ⟨fun x => (hY.c1 x).sub (hZ.c1 x), fun i => holder_sub (hY.val i) (hZ.val i),
    fun u i => ?_, fun x => ?_⟩
  · simp only [hd, sub_apply, Pi.sub_apply]
    exact holder_sub (hY.der u i) (hZ.der u i)
  · rw [Pi.sub_apply, dotProduct_sub, hY.tan, hZ.tan, sub_zero]

lemma confKilling_sub {Y Z : V3 → V3} (hY : Field Y) (hZ : Field Z)
    (x : Sph) (u v : V3) :
    confKilling (Y - Z) (pt x) u v =
      confKilling Y (pt x) u v - confKilling Z (pt x) u v := by
  have hd := fderiv_sub ((hY.c1 x).differentiableAt one_ne_zero)
    ((hZ.c1 x).differentiableAt one_ne_zero)
  simp only [confKilling, deform, divA, hd, sub_apply, Pi.sub_apply, sub_dotProduct,
    dotProduct_sub, Finset.sum_sub_distrib]
  ring

/-- Orthogonality to all six modes removes the entire kernel. -/
theorem normalized_kernel {Y : V3 → V3} (h : Field Y) (hg : Gauge (Y ∘ pt))
    (hk : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      confKilling Y (pt x) u v = 0) : ∀ x, Y (pt x) = 0 := by
  obtain ⟨ω, w, he⟩ := Chart.field_classification h hk
  refine zero_of_self_pair h.continuous ?_
  have hv := hg ω w
  simp only [Function.comp_apply, ← he] at hv
  exact hv

/-- Existence and uniqueness in the orthogonal gauge for every Hölder
trace-free tensor. Equality is asserted on the sphere, leaving arbitrary
off-sphere extensions free. -/
theorem normalized_inverse {T : Sph → End3} (hT : IsTensor T) (ht : ∀ x, TF (pt x) (T x)) :
    ∃ Y : V3 → V3, Field Y ∧ Gauge (Y ∘ pt) ∧
      (∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
        confKilling Y (pt x) u v = 2 * (T x u ⬝ᵥ v)) ∧
      ∀ Z, Field Z → Gauge (Z ∘ pt) →
        (∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
          confKilling Z (pt x) u v = 2 * (T x u ⬝ᵥ v)) →
        ∀ x, Z (pt x) = Y (pt x) := by
  obtain ⟨X, hX, hc⟩ := right_inverse hT ht
  obtain ⟨p, hp⟩ := gram_bijective.2 (moments (X ∘ pt))
  let Y := X - sixField p.1 p.2
  have hy : Field Y := hX.sub (field_six p.1 p.2)
  have hg : Gauge (Y ∘ pt) := by
    refine gauge_of_moments hy.continuous hy.tan ?_
    change moments (fun x => X (pt x) - six p x) = 0
    rw [moments_sub hX.continuous (continuous_six p)]
    exact sub_eq_zero.mpr hp.symm
  have he (x : Sph) (u v : V3) (hu : pt x ⬝ᵥ u = 0) (hv : pt x ⬝ᵥ v = 0) :
      confKilling Y (pt x) u v = 2 * (T x u ⬝ᵥ v) := by
    rw [show Y = X - sixField p.1 p.2 from rfl, confKilling_sub hX (field_six _ _), hc x u v hu hv,
      confKilling_six _ _ _ _ _ (pt_dot_self x) hu hv, sub_zero]
  refine ⟨Y, hy, hg, he, fun Z hz hgz hez x => ?_⟩
  have hd : Gauge ((Z - Y) ∘ pt) := hgz.sub hg hz.continuous hy.continuous
  apply sub_eq_zero.mp
  refine normalized_kernel (hz.sub hy) hd ?_ x
  intro s u v hu hv
  rw [confKilling_sub hz hy, hez s u v hu hv, he s u v hu hv, sub_self]

end

end NullPenrose.Uniformization.CK
