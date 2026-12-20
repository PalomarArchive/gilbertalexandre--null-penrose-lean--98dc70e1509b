module

public import NullPenrose.Characteristic.SkyDesignDegree
public import NullPenrose.Characteristic.SkyDesign

/-!
# Zonal convolution preserves the polynomial filtration

The rotation identity proves the finite-degree form of the Funk–Hecke
property for every continuous real zonal profile. Combined with equal-weight
quadrature and Fubini's theorem, this gives exact moments for sums of
translated copies of the same profile.
-/

@[expose] public section

set_option autoImplicit false

namespace NullPenrose.Characteristic.SkyDesign

noncomputable section

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.SphereGreenOperator NullPenrose.Characteristic.ZonalCaps


/-- Polynomial representability of all zonal averages, restricted to unit
centers. The extension away from the unit sphere need not be unique. -/
def ZonalImage (n : ℕ) (f : V3 → ℝ) : Prop :=
  ∀ F : ℝ → ℝ, Continuous F → ∃ g : V3 → ℝ, Degree n g ∧
    ∀ c : V3, c ⬝ᵥ c = 1 → g c = zonal f F c

lemma image_step {n : ℕ} {f : V3 → ℝ} (hf : Degree n f) :
    (∀ d : ℕ, d < n → ∀ h : V3 → ℝ, Degree d h → ZonalImage d h) → ZonalImage n f := by
  induction hf with
  | const n a =>
    intro _ F hF
    refine ⟨fun _ => a * ((1/2) * ∫ z in (-1:ℝ)..1, F z), Degree.const n _, fun c hc => ?_⟩
    rw [zonal, smean, integral_const_mul, zonal_mean hc hF]
  | @add n f g hf hg ih₁ ih₂ =>
    intro hi F hF
    obtain ⟨u, hu, heu⟩ := ih₁ hi F hF
    obtain ⟨v, hv, hev⟩ := ih₂ hi F hF
    refine ⟨_, hu.add hv, fun c hc => ?_⟩
    rw [heu c hc, hev c hc]
    unfold zonal smean
    simp_rw [add_mul]
    rw [integral_add (integrable_zonal hf.smooth.continuous hF c)
      (integrable_zonal hg.smooth.continuous hF c)]
  | @coord n f i hf _ =>
    intro hi F hF
    obtain ⟨u, hu, heu⟩ := hi n (by omega) f hf (fun t => t * F t) (continuous_id.mul hF)
    choose v hv hev using fun j : Fin 3 => hi n (by omega) _ (hf.rotate i j)
      (primitive F) (primitive_smooth hF).continuous
    refine ⟨_, (hu.coord i).sub (Degree.sum Finset.univ (fun j c => c j * v j c)
      (fun j _ => (hv j).coord j)), fun c hc => ?_⟩
    rw [zonal_coord hf.smooth hF hc, heu c hc]
    simp_rw [fun j => hev j c hc]

lemma image_all (n : ℕ) : ∀ f : V3 → ℝ, Degree n f → ZonalImage n f := by
  induction n using Nat.strong_induction_on with
  | ind n ih => exact fun _ hf => image_step hf ih

/-- Zonal convolution preserves the degree bound of the polynomial on the
unit sphere, including profiles which are only continuous. -/
theorem convolution {N : ℕ} (p : MvPolynomial (Fin 3) ℝ) (hp : p.totalDegree ≤ N)
    {F : ℝ → ℝ} (hF : Continuous F) :
    ∃ q : MvPolynomial (Fin 3) ℝ, q.totalDegree ≤ N ∧
      ∀ c : V3, c ⬝ᵥ c = 1 →
        MvPolynomial.eval c q = smean (fun x => MvPolynomial.eval x p * F (x ⬝ᵥ c)) := by
  obtain ⟨g, hg, he⟩ := image_all N _ (Degree.of_polynomial p hp) F hF
  obtain ⟨q, hq, eq⟩ := hg.polynomial
  exact ⟨q, hq, fun c hc => (eq c).trans (he c hc)⟩

/-- The double sky integral is absolutely convergent before interchanging
the evaluation point and the center. -/
lemma integrable_centers {h : V3 → ℝ} (hh : Continuous h) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable (Function.uncurry (fun a b : ℝ × ℝ =>
      h (nVec b.1 b.2) * F (nVec b.1 b.2 ⬝ᵥ nVec a.1 a.2))) (skyProb.prod skyProb) := by
  have hcont : Continuous (Function.uncurry (fun a b : ℝ × ℝ =>
      h (nVec b.1 b.2) * F (nVec b.1 b.2 ⬝ᵥ nVec a.1 a.2))) :=
    (hh.comp (continuous_nVec.comp continuous_snd)).mul (hF.comp
      ((continuous_nVec.comp continuous_snd).dotProduct (continuous_nVec.comp continuous_fst)))
  obtain ⟨B, hB⟩ := (isCompact_skyDomain.prod isCompact_skyDomain).exists_bound_of_continuousOn
    hcont.continuousOn
  refine (integrable_const B).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae RotFamily.ae_skyDomain,
    Measure.quasiMeasurePreserving_snd.ae RotFamily.ae_skyDomain] with p hp hq
  exact hB p ⟨hp, hq⟩

lemma mean_centers {h : V3 → ℝ} (hh : Continuous h) {F : ℝ → ℝ} (hF : Continuous F) :
    smean (zonal h F) = smean h * ((1 / 2) * ∫ z in (-1:ℝ)..1, F z) := by
  unfold zonal smean
  rw [integral_integral_swap (integrable_centers hh hF), ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  dsimp only
  rw [integral_const_mul, ← zonal_mean (nVec_dot_self b.1 b.2) hF]
  simp_rw [dotProduct_comm (nVec b.1 b.2)]

/-- Equal-weight quadrature for the centers gives exact moments of the
superposed zonal profiles. -/
theorem sum_convolution {t : Finset V3} {N : ℕ} (hu : ∀ c ∈ t, c ⬝ᵥ c = 1)
    (ht : ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
      ∑ c ∈ t, MvPolynomial.eval c p = (t.card : ℝ) * smean (fun c => MvPolynomial.eval c p))
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.totalDegree ≤ N)
    {F : ℝ → ℝ} (hF : Continuous F) :
    ∑ c ∈ t, smean (fun x => MvPolynomial.eval x p * F (x ⬝ᵥ c)) =
      (t.card : ℝ) * smean (fun x => MvPolynomial.eval x p) * ((1/2) * ∫ z in (-1:ℝ)..1, F z) := by
  obtain ⟨q, hq, he⟩ := convolution p hp hF
  have e : smean (fun c => MvPolynomial.eval c q) =
      smean (zonal (fun x => MvPolynomial.eval x p) F) :=
    integral_congr_ae (Eventually.of_forall fun _ => he _ (nVec_dot_self _ _))
  rw [mul_assoc, ← mean_centers (Degree.of_polynomial p hp).smooth.continuous hF, ← e, ← ht q hq]
  exact Finset.sum_congr rfl fun c hc => (he c (hu _ hc)).symm

/-- The constant background and translated profiles have a mean independent
of the locations of the centers. -/
theorem profile_mean {t : Finset V3} (hu : ∀ c ∈ t, c ⬝ᵥ c = 1)
    {F : ℝ → ℝ} (hF : Continuous F) (b : ℝ) :
    smean (fun x => b + ∑ c ∈ t, F (x ⬝ᵥ c)) =
      b + (t.card : ℝ) * ((1/2) * ∫ z in (-1:ℝ)..1, F z) := by
  have hi (c : V3) : Integrable (fun ω : ℝ × ℝ => F (nVec ω.1 ω.2 ⬝ᵥ c)) skyProb :=
    integrable_comp (hF.comp (continuous_id.dotProduct continuous_const))
  rw [smean, integral_add (integrable_const b) (integrable_finsetSum t fun c _ => hi c),
    integral_finsetSum t (fun c _ => hi c)]
  have h := Finset.sum_congr (s₁ := t) rfl fun c hc => zonal_mean (hu c hc) hF
  rw [h]
  simp

/-- All polynomial moments through the degree of the design coincide with
the moments of the constant having the same mean. -/
theorem profile_moment {t : Finset V3} {N : ℕ} (hu : ∀ c ∈ t, c ⬝ᵥ c = 1)
    (ht : ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
      ∑ c ∈ t, MvPolynomial.eval c p = (t.card : ℝ) * smean (fun c => MvPolynomial.eval c p))
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.totalDegree ≤ N)
    {F : ℝ → ℝ} (hF : Continuous F) (b : ℝ) :
    smean (fun x => (b + ∑ c ∈ t, F (x ⬝ᵥ c)) * MvPolynomial.eval x p) =
      smean (fun x => b + ∑ c ∈ t, F (x ⬝ᵥ c)) * smean (fun x => MvPolynomial.eval x p) := by
  let h := fun x : V3 => MvPolynomial.eval x p
  have hh : Continuous h := (Degree.of_polynomial p hp).smooth.continuous
  have e (x : V3) : (b + ∑ c ∈ t, F (x ⬝ᵥ c)) * h x =
      b * h x + ∑ c ∈ t, h x * F (x ⬝ᵥ c) := by
    rw [add_mul, ← Finset.mul_sum, mul_comm (h x)]
  change smean (fun x => (b + ∑ c ∈ t, F (x ⬝ᵥ c)) * h x) = _
  rw [profile_mean hu hF b, smean]
  simp_rw [e]
  rw [integral_add ((integrable_comp hh).const_mul b)
    (integrable_finsetSum t fun c _ => integrable_zonal hh hF c),
    integral_const_mul, integral_finsetSum t (fun c _ => integrable_zonal hh hF c)]
  have hsum := sum_convolution hu ht p hp hF
  unfold smean at hsum ⊢
  unfold h
  rw [hsum]
  ring

end

end NullPenrose.Characteristic.SkyDesign
