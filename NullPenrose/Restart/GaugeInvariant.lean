module

public import NullPenrose.Restart.GaugeEnergy

/-!
# Exchange of Maxwell indices and the differentiated invariant
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
namespace Gauge
open scoped ContDiff


variable {g F : Coord → Mat} {p : Coord}

lemma cyclic (h : Regular g p) (hf : C1 F p) (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z)
    (hc : ClosedAt F p) (a b j : Index) :
    D g F j p a b = D g F a p j b - D g F b p j a := by
  have hd (x y z : Index) : D g F x p y z = - D g F x p z y :=
    congrFun (congrFun (D_alternating hF hf x) z) y
  have he := closed_cov h hf hF hc j a b
  rw [hd a b j] at he
  linarith

lemma derivative_invariant (h : Regular g p) (hf : C1 F p)
    (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z) (hc : ClosedAt F p) (j : Index) :
    pd j (tr g (square g F)) p =
      4 * ∑ a, ∑ b, up g F p a b * D g F a p j b := by
  have he : (∑ a, ∑ b, up g F p a b * D g F b p j a) =
      -(∑ a, ∑ b, up g F p a b * D g F a p j b) := by
    rw [sum_comm,← Finset.sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [show up g F p b a = -up g F p a b from
      congrFun (congrFun (up_alt h hF.self_of_nhds) a) b,neg_mul]
  rw [pd_square h hf]
  simp only [fun a b => cyclic h hf hF hc a b j, mul_sub,sum_sub_distrib,he]
  ring

lemma div_square (h : Regular g p) (hf : C1 F p) (j : Index) :
    div g (square g F) j p = (∑ k, div g F k p * (inv g p * (F p)ᵀ) k j) +
      ∑ a, ∑ b, up g F p a b * D g F a p j b := by
  have he (a : Index) : (∑ b, inv g p a b * D g (square g F) a p b j) =
      ((inv g p * D g F a p) * (inv g p * (F p)ᵀ)) a j +
      (up g F p * (D g F a p)ᵀ) a j := by
    change (inv g p * D g (square g F) a p) a j = _
    rw [D_square h hf,Matrix.mul_add,Matrix.add_apply]
    simp only [up,Matrix.mul_assoc]
  simp only [div,he,sum_add_distrib]
  congr 1
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [sum_comm]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
