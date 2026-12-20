module

public import NullPenrose.Uniformization.BondiLeading

/-!
# Leading coefficients of intrinsic angular tensors

The cofactor expression is linear in the trace perturbation. At
first order the connection difference is obtained by lowering the
Christoffel symbol with the round metric.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

namespace Leading

variable {n k : ℕ} {H : ℝ → Two} {A : Two}

lemma coord (i : Idx) : Leading 0 k (fun z => z.2 i) (fun x => x i) :=
  fixed (CK.coord i).contDiff

lemma round (i j : Idx) : Leading 0 k (fun z => sphere i j z.2) (sphere i j) :=
  fixed (by unfold sphere; fun_prop)

lemma mul_left {F G : Base3 → ℝ} {B C : V3 → ℝ}
    (h : Leading 0 k F B) (g : Leading n k G C) :
    Leading n k (fun z => F z * G z) (fun x => B x * C x) := by
  simpa only [Nat.zero_add] using h.mul g

lemma covariant (h : ∀ i j, Leading n (k+1) (fun z => H z.1 i j z.2) (A i j))
    (l i j : Idx) : Leading n k (fun z => Ambient.deriv (H z.1) l i j z.2)
      (Ambient.deriv A l i j) :=
  (((h i j).tangent l).add ((coord i).mul_left (h l j).lower)).add
    ((coord j).mul_left (h i l).lower)

lemma three {C : ℝ → Three} {B : Three}
    (h : ∀ l i j, Leading n (k+1) (fun z => C z.1 l i j z.2) (B l i j))
    (t l i j : Idx) : Leading n k (fun z => Ambient.deriv3 (C z.1) t l i j z.2)
      (Ambient.deriv3 B t l i j) :=
  ((((h l i j).tangent t).add ((coord l).mul_left (h t i j).lower)).add
    ((coord i).mul_left (h l t j).lower)).add ((coord j).mul_left (h l i t).lower)

lemma adj (h : ∀ i j, Leading 1 k (fun z => H z.1 i j z.2) (A i j))
    (i j : Idx) : Leading 1 k (fun z => Ambient.adj (H z.1) i j z.2)
      (Ambient.adj A i j) :=
  ((Leading.sum Finset.univ fun l => h l l).mul (round i j)).sub (h i j)

lemma inv (h : ∀ i j, Leading 1 k (fun z => H z.1 i j z.2) (A i j))
    (i j : Idx) : Leading 0 k (fun z => Ambient.inverse (H z.1) i j z.2)
      (fun _ => if i = j then 1 else 0) := by
  simpa only [add_zero] using! (const (if i = j then 1 else 0)).add (adj h i j).drop

lemma lowered (h : ∀ i j, Leading n (k+1) (fun z => H z.1 i j z.2) (A i j))
    (l i j : Idx) : Leading n k (fun z => Ambient.lower (H z.1) l i j z.2)
      (Ambient.lower A l i j) :=
  (((covariant h i j l).add (covariant h j i l)).sub (covariant h l i j)).div 2

lemma gamma (h : ∀ i j, Leading 1 (k+1) (fun z => H z.1 i j z.2) (A i j))
    (l i j : Idx) : Leading 1 k (fun z => Ambient.gamma (H z.1) l i j z.2)
      (Ambient.lower A l i j) := by
  have he := Leading.sum Finset.univ fun b =>
    (inv h l b).lower.mul (lowered h b i j)
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using! he

lemma raised {L : ℝ → Two} {B : Two}
    (h : ∀ i j, Leading 1 k (fun z => H z.1 i j z.2) (A i j))
    (g : ∀ i j, Leading n k (fun z => L z.1 i j z.2) (B i j))
    (i j : Idx) : Leading n k (fun z => Ambient.raise (H z.1) (L z.1) i j z.2) (B j i) := by
  have he := Leading.sum Finset.univ fun b => (inv h b i).mul_left (g j b)
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using! he

end Leading

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
