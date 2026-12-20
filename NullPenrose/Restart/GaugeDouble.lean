module

public import NullPenrose.Restart.GaugeDensity

/-!
# Commuting density derivatives annihilate the second Maxwell divergence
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

variable {A B : Coord → Mat}

lemma up_two (h : Regular g p) (hf : Ctwo F p) : Ctwo (up g F) p := by
  have hi : Ctwo (inv g) p := fun i j => (h.smoothInv i j).of_le (by norm_num)
  have he {A B : Coord → Mat} (hA : Ctwo A p) (hB : Ctwo B p) :
      Ctwo (fun z => A z * B z) p := by
    intro i j
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hA _ _).mul (hB _ _)
  exact he (he hi hf) hi

lemma δ_sum (g : Coord → Mat) {f : Index → Coord → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (f i) p) (a : Index) :
    δ g a (fun z => ∑ i, f i z) p = ∑ i, δ g a (f i) p := by
  simp only [δ,pd_sum _ (fun i _ => hf i),Finset.mul_sum,sum_add_distrib]

lemma δ_congr {f k : Coord → ℝ} (hfk : f =ᶠ[𝓝 p] k) (a : Index) :
    δ g a f p = δ g a k p := by
  rw [δ,δ,pd_congr hfk,hfk.self_of_nhds]

lemma δ_neg (g : Coord → Mat) {f : Coord → ℝ} (hf : DifferentiableAt ℝ f p) (a : Index) :
    δ g a (fun z => -f z) p = -δ g a f p := by
  rw [show (fun z => -f z) = (fun z => -1 * f z) by ext; ring,δ,δ,pd_const_mul hf]
  ring

lemma double_δ (h : Regular g p) (hf : Ctwo A p) (hA : ∀ᶠ z in 𝓝 p, (A z)ᵀ = -A z) :
    (∑ i, δ g i (fun z => ∑ a, δ g a (fun y => A y a i) z) p) = 0 := by
  have hd (i a : Index) := δ_diff h (hf a i) a
  have he (i a : Index) :
      (δ g a (fun y => A y a i)) =ᶠ[𝓝 p] (fun z => -δ g a (fun y => A y i a) z) := by
    filter_upwards [eventually_eventually_nhds.mpr hA,(hf i a).eventually (by simp)] with z hz ht
    exact (δ_congr (hz.mono fun _ h' => congrFun (congrFun h' i) a) a).trans
      (δ_neg g (ht.differentiableAt (by norm_num)) a)
  have hs (i a : Index) : δ g i (δ g a (fun y => A y a i)) p =
      -δ g a (δ g i (fun y => A y i a)) p := by
    rw [δ_congr (he i a),δ_neg g (δ_diff h (hf i a) a),δ_comm h (hf i a)]
  simp only [δ_sum g (hd _)]
  have hh : (∑ i, ∑ a, δ g i (δ g a (fun y => A y a i)) p) =
      -(∑ a, ∑ i, δ g a (δ g i (fun y => A y i a)) p) := by
    conv_rhs => rw [sum_comm,← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun a _ => hs i a
  linarith only [hh]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
