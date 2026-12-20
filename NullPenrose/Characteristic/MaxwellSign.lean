module

public import NullPenrose.Characteristic.MaxwellExterior

/-!
# Orientation-independent conservation at zeros of the field

The volume sign may be selected separately in every null basis.
Two differentiable traces equal pointwise up to sign have differentials
equal up to one common sign on the tangent space, even at their zeros.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace EM

namespace Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma frequent {f g : ℝ → E} {u v : E} (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0)
    (h : ∃ᶠ t in 𝓝[≠] (0:ℝ), f t = g t) : u = v := by
  have he := tendsto_nhds_unique_of_frequently_eq
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  apply tendsto_nhds_unique_of_frequently_eq hf.tendsto_slope_zero hg.tendsto_slope_zero
  exact h.mono fun t ht => by rw [zero_add,he,ht]

lemma derivative {f g : ℝ → E} {u v : E} (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), f t = g t ∨ f t = -g t) : u = v ∨ u = -v := by
  have he := (h.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).frequently
  exact (frequently_or_distrib.mp he).imp (frequent hf hg) (frequent hf hg.neg)

lemma linear (f g : Base →L[ℝ] E) (x : V3)
    (h : ∀ a : Base, a.2 ⬝ᵥ x = 0 → f a = g a ∨ f a = -g a) :
    (∀ a : Base, a.2 ⬝ᵥ x = 0 → f a = g a) ∨
      (∀ a : Base, a.2 ⬝ᵥ x = 0 → f a = -g a) := by
  by_contra! hh
  obtain ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩ := hh
  have ea := (h a ha).resolve_left h₁
  have eb := (h b hb).resolve_right h₂
  have he := h (a+b) (by rw [Prod.snd_add,add_dotProduct,ha,hb,add_zero])
  rw [map_add,map_add] at he
  rcases he with he|he
  · rw [eb] at he
    exact h₁ (add_right_cancel he)
  · rw [ea,neg_add] at he
    exact h₂ (add_left_cancel he)

theorem tangent {f g : Base → E} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {T : V3 → ℝ} (ht : Continuous T) (h : ∀ z ∈ tube T, f z = g z ∨ f z = -g z)
    {s : ℝ} {x : V3} (hx : x ∈ S2) (hs : s ∈ Ioo 0 (T x)) :
    (∀ a : Base, a.2 ⬝ᵥ x = 0 → fderiv ℝ f (s,x) a = fderiv ℝ g (s,x) a) ∨
      (∀ a : Base, a.2 ⬝ᵥ x = 0 → fderiv ℝ f (s,x) a = - fderiv ℝ g (s,x) a) := by
  apply linear
  intro a ha
  obtain ⟨γ,hγ,hγ',hγx⟩ := Collar.sphere_curve hx ha
  let c (t : ℝ) : Base := (s+t*a.1,γ t)
  have h0 : c 0 = (s,x) := by simp [c,hγ]
  have hd : HasDerivAt c a 0 :=
    ((((hasDerivAt_id' (0:ℝ)).mul_const a.1).const_add s).prodMk hγ').congr_deriv (by simp)
  have hU : IsOpen {p : Base | 0 < p.1 ∧ p.1 < T p.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst (ht.comp continuous_snd))
  have hmem : c 0 ∈ {p : Base | 0 < p.1 ∧ p.1 < T p.2} :=
    h0.symm ▸ (show (s,x) ∈ {p : Base | 0 < p.1 ∧ p.1 < T p.2} from hs)
  refine derivative
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm)
    ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm) ?_
  filter_upwards [hd.continuousAt.eventually (hU.eventually_mem hmem)] with t h'
  exact h _ ⟨hγx t,h'.1.le,h'.2.le⟩

end Sign

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
