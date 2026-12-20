module

public import NullPenrose.ShearedComplete.FitUnique

/-!
# Replacing a matched field by its canonical Hodge representative
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace AngularRegularity

open NullPenrose.Potential.Schauder NullPenrose.SphereGreenOperator


/-- A finite-order extension only has to agree on the compact image
where the nonlinear source is evaluated. -/
lemma extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {K : Set E} (hK : IsCompact K) {Φ : E → ℝ}
    (h : ∀ x ∈ K, ContDiffAt ℝ n Φ x) :
    ∃ Ψ : E → ℝ, ContDiff ℝ n Ψ ∧ EqOn Ψ Φ K := by
  let U := {x | ContDiffAt ℝ n Φ x}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr
    fun x hx => (show ContDiffAt ℝ n Φ x from hx).eventually (by simp)
  obtain ⟨V,hv,hvK,hvU⟩ := normal_exists_closure_subset hK.isClosed hu (fun x hx => h _ hx)
  obtain ⟨χ,hχ,_,hχV,hχK⟩ := exists_contDiff_support_eq_eq_one_iff (n := n) hv hK.isClosed hvK
  refine ⟨fun x => χ x * Φ x,contDiff_iff_contDiffAt.mpr fun x => ?_,
    fun x hx => by simp only [(hχK x).mp hx,one_mul]⟩
  by_cases hx : x ∈ closure V
  · have hc : ContDiff ℝ n χ := by simpa using hχ
    exact hc.contDiffAt.mul (hvU hx)
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  have hh : y ∉ support χ := by rw [hχV]; exact fun z => hy (subset_closure z)
  rw [notMem_support.mp hh,zero_mul]


variable {θ : Voltage} {Z : Test θ} {f g : SF} {n : ℕ}

/-- Regularity is needed only along the subcritical graph of the
solution. The formula may be singular elsewhere. -/
def Formula (n : ℕ) (Z : Test θ) (f : SF) : Prop :=
  ∃ Ψ : V3 × V3 → ℝ, ContDiff ℝ n Ψ ∧
    ∀ x : Sph, f x = Ψ (pt x,Z.b (pt x))

lemma Formula.local_eq {Φ : V3 × V3 → ℝ}
    (h : ∀ x ∈ S2, ContDiffAt ℝ n Φ (x,Z.b x))
    (he : ∀ x : Sph, f x = Φ (pt x,Z.b (pt x))) : Formula n Z f := by
  have hc := isCompact_S2.image (continuous_id.prodMk Z.hb.continuous)
  obtain ⟨Ψ,hΨ,h₀⟩ := extension (n := n) (Φ := Φ) hc
    (by rintro _ ⟨x,hx,rfl⟩; exact h _ hx)
  exact ⟨Ψ,hΨ,fun x => (he x).trans (h₀ ⟨pt x,pt_dot_self x,rfl⟩).symm⟩

lemma Formula.initial (h : Formula 2 Z f) : Regular 2 (greenE f) := by
  obtain ⟨Ψ,hΨ,he⟩ := h
  let F (x : Fit.E3) := Ψ (WithLp.ofLp x,Z.b (WithLp.ofLp x))
  have hF : ContDiff ℝ (1+1:ℕ) F := by
    rw [show (((1+1:ℕ) : WithTop ℕ∞)) = 2 by norm_num]
    exact hΨ.comp (PiLp.contDiff_ofLp.prodMk (Z.hb.comp PiLp.contDiff_ofLp))
  have hs : f = traceE F hF.continuous := ContinuousMap.ext he
  rw [hs]
  exact green_gain (n := 1) (hF.of_le (by norm_num)) (Regular.of_smooth hF)


lemma Formula.step (h : Formula (n+1) Z f) {B : V3 → V3}
    (he : ∀ x ∈ S2, Z.b x = B x) (hb : ContDiff ℝ n B)
    (hc : Regular n (fun x : Fit.E3 => B (WithLp.ofLp x))) :
    Regular (n+1) (greenE f) := by
  obtain ⟨Ψ,hΨ,hx⟩ := h
  let F (x : Fit.E3) := Ψ (WithLp.ofLp x,B (WithLp.ofLp x))
  have hF : ContDiff ℝ n F := (hΨ.of_le (by simp)).comp
    (PiLp.contDiff_ofLp.prodMk (hb.comp PiLp.contDiff_ofLp))
  have hs : f = traceE F hF.continuous := by
    ext x
    rw [hx,he (pt x) (pt_dot_self x)]
    rfl
  have hr : Regular n F :=
    (Regular.of_smooth PiLp.contDiff_ofLp).binary hc hΨ
  rw [hs]
  exact green_gain hF hr

lemma Source.all (h : Source Z f g)
    (hf : ∀ n : ℕ, Formula n Z f) (hg : ∀ n : ℕ, Formula n Z g) (k : ℕ) :
    Regular (k+2) (greenE f) ∧ Regular (k+2) (greenE g) := by
  have hu := h.unique (hf 2).initial (hg 2).initial
  induction k with
  | zero => exact ⟨(hf 2).initial,(hg 2).initial⟩
  | succ k ih =>
    have hb := vector_smooth ih.1 ih.2
    have hc := vector_regular ih.1 ih.2
    exact ⟨(hf _).step hu hb hc,(hg _).step hu hb hc⟩


/-- C² ambient field with half-Hölder full Hessian on the sphere in
Euclidean coordinates. This controls all second tangential derivatives. -/
def HolderField (B : V3 → V3) : Prop :=
  ContDiff ℝ 2 B ∧ IsHolder (fun x : Sph =>
    fderiv ℝ (fderiv ℝ (fun y : Fit.E3 => B (WithLp.ofLp y))) x)

lemma Source.holder (h : Source Z f g) (hf : Formula 2 Z f) (hg : Formula 2 Z g) :
    HolderField (vector f g) ∧ ∀ x ∈ S2, Z.b x = vector f g x := by
  have hr := vector_regular hf.initial hg.initial
  have hs := vector_smooth hf.initial hg.initial
  exact ⟨⟨by simpa using hs,hr.derivative.derivative.jets⟩,h.unique hf.initial hg.initial⟩

lemma Source.smooth (h : Source Z f g)
    (hf : ∀ n : ℕ, Formula n Z f) (hg : ∀ n : ℕ, Formula n Z g) :
    ContDiff ℝ (⊤ : ℕ∞) (vector f g) ∧ ∀ x ∈ S2, Z.b x = vector f g x := by
  refine ⟨contDiff_infty.mpr fun n => ?_,h.unique (hf 2).initial (hg 2).initial⟩
  have he := h.all hf hg n
  exact (vector_smooth he.1 he.2).of_le (by simp)

end AngularRegularity

end RN


end

end NullPenrose.ShearedFit
