module

public import NullPenrose.Uniformization.GlobalLogarithm

/-!
# A continuous representative from a weak spherical Laplacian

A scalar field in L² with its spherical Laplacian in L² has a
continuous representative. Both the representative and all its
spherical translates are given by explicit pairings.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Sobolev.Mollifier

def smoothen (n : ℕ) (f : Hilbert) : SF :=
  ⟨fun x => ⟪f, incl (poly n (pt x))⟫,
    continuous_const.inner (incl.continuous.comp ((poly_smooth n).continuous.comp continuous_pt))⟩

lemma smoothen_apply (n : ℕ) (f : Hilbert) (x : Sph) :
    smoothen n f x = ⟪f, incl (poly n (pt x))⟫ := rfl

lemma smoothen_cont (n : ℕ) : Continuous (smoothen n) := by
  have h : Continuous (fun z : Hilbert × Sph => ⟪z.1, incl (poly n (pt z.2))⟫) :=
    continuous_fst.inner (incl.continuous.comp
      ((poly_smooth n).continuous.comp (continuous_pt.comp continuous_snd)))
  exact (ContinuousMap.curry (⟨_,h⟩ : C(Hilbert × Sph,ℝ))).continuous

lemma smoothen_incl (n : ℕ) (q : SF) (x : Sph) :
    smoothen n (incl q) x = ∫ y, q y * Mollifier.kernel n (pt x) (pt y) ∂skyMeasure :=
  inner_incl _ _

lemma smoothen_tendsto (q : SF) :
    Tendsto (fun n => smoothen n (incl q)) atTop (𝓝 q) := by
  let p : Index := ⟨3, by norm_num⟩
  have he (n : ℕ) : smoothen n (incl q) = (average p n (includeC p q)).sf := by
    ext x
    rw [smoothen_incl,average_integral]
  simp_rw [he]
  exact uniform p q


lemma smoothen_symm (n : ℕ) (q : SF) (f : Hilbert) :
    ⟪incl q, incl (smoothen n f)⟫ = ⟪incl (smoothen n (incl q)), f⟫ := by
  have hd : DenseRange incl := ContinuousMap.toLp_denseRange ℝ skyMeasure ℝ (by simp)
  have he : (fun u => ⟪incl q, incl (smoothen n u)⟫) =
      (fun u => ⟪incl (smoothen n (incl q)), u⟫) := by
    refine hd.equalizer (continuous_const.inner (incl.continuous.comp (smoothen_cont n)))
      (continuous_const.inner continuous_id) ?_
    funext g
    simp only [comp_apply, inner_incl, smoothen_incl, ← integral_const_mul, ← integral_mul_const]
    have hi : Integrable (uncurry (fun x y =>
        q x * (g y * Mollifier.kernel n (pt x) (pt y)))) (skyMeasure.prod skyMeasure) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact (q.continuous.comp continuous_fst).mul
        ((g.continuous.comp continuous_snd).mul (Mollifier.continuous n))
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    exact .of_forall fun y => integral_congr_ae (.of_forall fun x => by dsimp; rw [comm n]; ring)
  exact congrFun he f

lemma smoothen_rep {f : Hilbert} {g : SF}
    (ht : Tendsto (fun n => smoothen n f) atTop (𝓝 g)) : incl g = f := by
  apply sub_eq_zero.mp
  apply hilbert_separation
  intro H hH
  let q := trace H hH.continuous
  change ⟪incl q,incl g - f⟫ = 0
  rw [inner_sub_right,sub_eq_zero]
  have ha := (tendsto_const_nhds (x := incl q)).inner
    ((incl.continuous.tendsto _).comp ht) (𝕜 := ℝ)
  have hb := ((incl.continuous.tendsto _).comp (smoothen_tendsto q)).inner
    (tendsto_const_nhds (x := f)) (𝕜 := ℝ)
  simp only [comp_apply, smoothen_symm] at ha
  exact tendsto_nhds_unique ha hb

/-- Spherical Laplacian in the distributional sense. -/
def WeakLap (f g : Hilbert) : Prop :=
  ∀ φ : Smooth, ⟪g, incl φ.sf⟫ =
    ∑ i, ⟪f, incl (((φ.rotate i).rotate i).sf)⟫

namespace WeakLap

variable {f g : Hilbert} (h : WeakLap f g)

include h

lemma step (k : ℕ) (x : Sph) :
    ⟪g, incl (summand k x)⟫ = smoothen (k+1) f x - smoothen k f x := by
  let φ : Smooth := ⟨term k (pt x), term_smooth _ _⟩
  have he : (∑ i, ((φ.rotate i).rotate i).sf) =
      poly (k+1) (pt x) - poly k (pt x) := by
    ext y
    rw [ContinuousMap.sum_apply, ContinuousMap.sub_apply]
    exact lap_term k x y
  change ⟪g, incl φ.sf⟫ = _
  rw [h, ← inner_sum, ← map_sum, he, map_sub, inner_sub_right]
  rfl

lemma representation (n : ℕ) (x : Sph) :
    smoothen n f x = ⟪f, incl 1⟫ + ⟪g, (∑ k ∈ Finset.range n, increment k) x⟫ := by
  rw [ContinuousMap.sum_apply, inner_sum]
  have h₀ : smoothen 0 f x = ⟪f, incl 1⟫ := by
    rw [smoothen_apply,show poly 0 (pt x) = 1 by ext; simp [poly_apply,Mollifier.kernel]]
  simp only [show ∀ k, increment k x = incl (summand k x) from fun _ => rfl,
    h.step]
  rw [Finset.sum_range_sub (fun k => smoothen k f x), h₀]
  ring

def continuousValue (f g : Hilbert) : SF :=
  ⟨fun x => ⟪f, incl 1⟫ + ⟪g, logarithm x⟫,
    continuous_const.add (continuous_const.inner logarithm.continuous)⟩

theorem representative : incl (continuousValue f g) = f := by
  apply smoothen_rep
  let L : C(Hilbert, ℝ) := ⟨fun v => ⟪f, incl 1⟫ + ⟪g,v⟫,
    continuous_const.add (continuous_const.inner continuous_id)⟩
  have hd := ((ContinuousMap.continuous_postcomp (X := Sph) L).tendsto _).comp increments
  have he : (fun n => smoothen n f) =
      fun n => L.comp (∑ k ∈ Finset.range n, increment k) :=
    funext fun n => ContinuousMap.ext (h.representation n)
  rw [he]
  exact hd

end WeakLap

end

end NullPenrose.Uniformization.Global
