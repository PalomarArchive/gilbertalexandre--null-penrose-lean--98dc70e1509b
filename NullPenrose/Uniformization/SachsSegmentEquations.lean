module

public import NullPenrose.Uniformization.SachsSegmentClassical

/-!
# Extracting the three integral bounds from one weighted integral
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

open scoped ContDiff

namespace Integral

open Rest.Affine.Compact

variable {X : Fields} {a : ℝ} {p : Ex}

def energy (X : Fields) (p : ℝ) (r : ℝ) :=
  r ^ 2 * ((∑ i, ∑ j, size p (X.g.dot i j).val r) ^ 2 + size p X.j.val r +
    ∫ x : Sph, ‖X.e.atPoint r x‖ ∂skyMeasure)

lemma energy_eq (X : Fields) (p : Ex) (r : ℝ) :
    energy X p.val r = r ^ 2 * (X.g.dot.size p r ^ 2 + X.j.size p r +
      ∫ x : Sph, ‖X.e.atPoint r x‖ ∂skyMeasure) := by
  rw [energy,tensor_size_eq,size_eq]

lemma split (hi : IntegrableOn (energy X p.val) (Ioi a)) :
    IntegrableOn (fun r => r ^ 2 * X.g.dot.size p r ^ 2) (Ioi a) ∧
    IntegrableOn (fun r => r ^ 2 * X.j.size p r) (Ioi a) ∧
    IntegrableOn (fun r => r ^ 2 * ∫ x, ‖X.e.atPoint r x‖ ∂skyMeasure) (Ioi a) := by
  have hg : Continuous (X.g.dot.size p) := by
    unfold Luminosity.Tensor.size
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      size_cont (X.g.dot i j).smooth p
  have hj : Continuous (X.j.size p) := size_cont X.j.smooth p
  have he : Continuous (fun r => ∫ x, ‖X.e.atPoint r x‖ ∂skyMeasure) :=
    continuous_average ℝ (H := fun r x => ‖X.e.atPoint r x‖)
      (X.e.smooth.continuous.comp
        (continuous_fst.prodMk (continuous_pt.comp continuous_snd))).norm
  have hn (r : ℝ) : 0 ≤ ∫ x, ‖X.e.atPoint r x‖ ∂skyMeasure :=
    integral_nonneg fun _ => norm_nonneg _
  have h₁ : Continuous (fun r : ℝ => r ^ 2) := continuous_id.pow 2
  refine ⟨hi.mono' ((h₁.mul (hg.pow 2)).aestronglyMeasurable) ?_,
    hi.mono' ((h₁.mul hj).aestronglyMeasurable) ?_,
    hi.mono' ((h₁.mul he).aestronglyMeasurable) ?_⟩
  all_goals
    refine .of_forall fun r => ?_
    have h₂ := X.j.nonneg p r
    have h₃ := hn r
    rw [energy_eq,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (X.g.dot.size p r)]) (sq_nonneg r)

theorem solves (ha : 0 < a)
    (hg : ∀ r > a, ∀ x : Sph,
      (∀ i j, (X.g i j).atPoint r x = (X.g j i).atPoint r x) ∧
      (∀ j, ∑ i, pt x i * (X.g i j).atPoint r x = 0) ∧
      det2 (X.g.atRadius r) (pt x) = 2 ∧
      ∑ i, pt x i * (X.w i).atPoint r x = 0 ∧ ∑ i, pt x i * (X.J i).atPoint r x = 0 ∧
      0 ≤ X.j.atPoint r x ∧ 0 ≤ X.e.atPoint r x ∧
      X.square X.J r x ≤ 4 * r ^ 2 * (X.j.atPoint r x * X.e.atPoint r x))
    (hw : ∀ r > a, ∀ x : Sph, ∀ i,
      2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x))
    (hz : ∀ r > a, ∀ x : Sph, X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x)
    (hd : ∀ i j (φ : Fit.E3 → ℝ), ContDiff ℝ ∞ φ →
      Tendsto (fun r => ∫ x : Sph,
        ((X.g i j).atPoint r x - sphere i j (pt x)) * φ (x:Fit.E3) ∂skyMeasure) atTop (𝓝 0))
    (hi : IntegrableOn (energy X p.val) (Ioi a)) : X.Solves p a := by
  obtain ⟨h₁,h₂,h₃⟩ := split (p := p) hi
  exact ⟨ha,fun r hr x => (hg r hr x).1,fun r hr x => (hg r hr x).2.1,
    fun r hr x => (hg r hr x).2.2.1,fun r hr x => (hg r hr x).2.2.2.1,
    fun r hr x => (hg r hr x).2.2.2.2.1,fun r hr x => (hg r hr x).2.2.2.2.2.1,
    fun r hr x => (hg r hr x).2.2.2.2.2.2.1,fun r hr x => (hg r hr x).2.2.2.2.2.2.2,
    hd,h₁,h₂,h₃,hw,hz⟩

end Integral

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
