module

public import NullPenrose.Restart.GaugeCovector

/-!
# Scalar principal system for the Einstein and Maxwell gauge errors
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

variable {C : Coord → Coord} {ν : ℝ} {Υ : Coord → ℝ}

abbrev Errors := Coord × (Index → Coord) × Coord

def minor (g : Coord → Mat) (p : Coord) (j : Index) (x : Coord) (y : Index → Coord)
    (a b : Index) :=
  lower g p x y a b j + lower g p x y a j b - lower g p x y j a b

def RHS (g F : Coord → Mat) (p : Coord) (j : Index) (x : Coord) (y : Index → Coord)
    (u : Coord) :=
  (∑ a, ∑ b, inv g p a b * minor g p j x y a b) +
    4 * ∑ k, u k * (inv g p * (F p)ᵀ) k j

lemma reduce_cov (h : Regular g p) (hc : Two C p) (a b j : Index) :
    D g (G g C) a p b j + D g (G g C) a p j b - D g (G g C) j p a b =
      pd a (pd b (fun z => C z j)) p - minor g p j (C p) (grad C p) a b := by
  simp only [D_cov h hc,minor,pd_comm (hc b) a j]
  ring

theorem covector_wave (h : Regular g p) (hc : Two C p) (hf : C1 F p)
    (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z) (hclosed : ClosedAt F p)
    (hΥ : DifferentiableAt ℝ Υ p) (he : ∀ᶠ z in 𝓝 p, ReducedAt g F ν C Υ z)
    (j : Index) :
    wave g (fun z => C z j) p = RHS g F p j (C p) (grad C p) (fun k => pd k Υ p) := by
  have hh : ∀ᶠ z in 𝓝 p, Two C z := eventually_all.mpr fun i => (hc i).eventually (by simp)
  have hR : Ric g =ᶠ[𝓝 p] source g F ν (G g C) := by
    filter_upwards [h.eventually,hh,he] with z hz hk ht using ric_source hz hk ht
  have hb := bianchi h hf (diff_cov h hc) hR j
  rw [div_reduced h hf hF hclosed hΥ he.self_of_nhds.maxwell] at hb
  simp only [reduce_cov h hc,mul_sub,sum_sub_distrib] at hb
  unfold wave RHS
  linarith only [hb]

/-- The coupled system has scalar principal symbol on all five components.
Both right hand sides are homogeneous and use at most first derivatives
of the errors. This implication uses no characteristic initial conditions. -/
theorem gauge_system (h : Regular g p) (hc : Two C p) (hf : Ctwo F p)
    (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z) (hclosed : ClosedAt F p)
    (hΥ : ContDiffAt ℝ 2 Υ p) (he : ∀ᶠ z in 𝓝 p, ReducedAt g F ν C Υ z) :
    (wave g Υ p = ∑ j, drift g p j * pd j Υ p) ∧
    ∀ j, wave g (fun z => C z j) p =
      RHS g F p j (C p) (grad C p) (fun k => pd k Υ p) :=
  ⟨scalar_wave h hf hF hΥ (he.mono fun _ e => e.maxwell),
    covector_wave h hc (fun i j => (hf i j).differentiableAt (by norm_num)) hF hclosed
      (hΥ.differentiableAt (by norm_num)) he⟩

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
