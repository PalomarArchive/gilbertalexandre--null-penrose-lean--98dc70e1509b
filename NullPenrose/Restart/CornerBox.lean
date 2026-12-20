module

public import NullPenrose.Restart.CornerLattice
public import NullPenrose.Characteristic.QuasilinearStability

/-!
# Finite-time wave stability on a compact coordinate box
-/

@[expose] public section

namespace NullPenrose.Characteristic.Quasilinear.Wave

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.Characteristic.Quasilinear.Wave.Lattice

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Equation

/-- The spatial box containing the entire nonconstant region of the cutoff. -/
def box (a b : ℝ) := Icc a b ×ˢ Metric.closedBall (0:Space) (1/3)

theorem box_compact (a b : ℝ) : IsCompact (box a b) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

/-- Hyperbolicity and zero source need only be checked in the central box.
The closure of the box lies in the original (nonperiodic) chart. -/
structure Local (Q : Equation F V) (a b ρ : ℝ) : Prop where
  time : a < b
  radius : 0 < ρ
  B : ContDiff ℝ ∞ Q.B
  C : ContDiff ℝ ∞ Q.C
  R : ContDiff ℝ ∞ Q.R
  zero : ∀ p ∈ box a b, Q.R (p,0,0) = 0
  symmetric : ∀ p ∈ box a b, ∀ y, ‖y‖ ≤ ρ → Symmetric (Q.C (p,y))
  positive : ∀ p ∈ box a b, ∀ y, ‖y‖ ≤ ρ → Positive (Q.C (p,y))

variable (Q : Equation F V)

def periodize (L : ℝ) : Equation F V where
  B := wrap 0 Q.B
  C := wrap (baseline L) Q.C
  R := wrap 0 Q.R

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem agrees (L : ℝ) {p : Point} (h : ‖p.2‖ ≤ 1/4) (y : F) (w : Bundle F × V) :
    (Q.periodize L).B (p,y) = Q.B (p,y) ∧
    (Q.periodize L).C (p,y) = Q.C (p,y) ∧
    (Q.periodize L).R (p,w) = Q.R (p,w) :=
  ⟨wrap_inside 0 _ h y,wrap_inside _ _ h y,wrap_inside 0 _ h w⟩

variable {a b ρ L : ℝ}

theorem periodic_system (h : Q.Local a b ρ) (hL : 0 < L) :
    (Q.periodize L).Hyperbolic a b ρ := by
  have hz (p : Point) (hp : p.1 ∈ Icc a b) (he : ‖(center p).2‖ < 1/3) :
      center p ∈ box a b := ⟨hp, mem_closedBall_zero_iff.mpr he.le⟩
  refine ⟨h.time,h.radius,periodic_wrap 0 h.B,periodic_wrap _ h.C,
    periodic_wrap 0 h.R,?_,?_,?_⟩
  · intro p hp
    by_cases he : ‖(center p).2‖ < 1/3
    · simp [periodize,wrap,blend,h.zero _ (hz p hp he)]
    simp [periodize,wrap,blend,cutoff_zero (le_of_not_gt he)]
  · intro p hp y hy
    by_cases he : ‖(center p).2‖ < 1/3
    · intro i j
      simp only [periodize,wrap,blend,Pi.add_apply,Pi.smul_apply]
      rw [h.symmetric _ (hz p hp he) y hy i j, baseline_symmetric L i j]
    simpa [periodize,wrap,blend,cutoff_zero (le_of_not_gt he)] using baseline_symmetric L
  · intro p hp y hy
    by_cases he : ‖(center p).2‖ < 1/3
    · exact convex_positive (h.positive _ (hz p hp he) y hy) (baseline_positive hL)
        cutoff.nonneg cutoff.le_one
    simpa [periodize,wrap,blend,cutoff_zero (le_of_not_gt he)] using baseline_positive hL

/-- The actual wave equation holds on the inner box; the periodic problem
retains its meaning on the whole slab for energy and support arguments. -/
structure Interior (Q : Equation F V) (L : ℝ) (v : Point → V)
    (a b c δ : ℝ) (u : Point → F) : Prop extends
    (Q.periodize L).Solves (fun p => v (center p)) a b c δ u where
  equation : ∀ p ∈ region a b, ‖p.2‖ ≤ 1/4 → along time (along time u) p =
    (∑ i, (Q.B (p,u p) i • along (step i) (along time u) p +
      ∑ j, Q.C (p,u p) i j • along (step i) (along (step j) u) p)) +
      Q.R (p,firstJet u p,v p)

theorem solve_box [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
    (h : Q.Local a b ρ) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Point → V, ContDiff ℝ ∞ v →
      (∀ p, 1/3 ≤ ‖p.2‖ → v p = 0) → Small 8 v a b ε →
      ∀ c ∈ Ioo a b, (∀ p : Point, p.1 ∈ Icc a c → v p = 0) →
        ∃ u, Q.Interior L v a b c δ u := by
  have hsys := (Q.periodize L).symmetric_system (Q.periodic_system h hL)
  obtain ⟨ε,hε,he⟩ := solve hsys.stable hδ
  refine ⟨ε,hε,?_⟩
  intro v hv hs hsmall c hc hi
  have hl : Localized v := fun p q _ hp hq => (hs p hp).trans (hs q hq).symm
  obtain ⟨u,hu⟩ := he (fun p => v (center p)) (smooth hl hv)
    (fun p z => congrArg v (center_translate p z)) (small hl hsmall) c hc
    (fun p hp => hi (center p) hp)
  refine ⟨u,hu,?_⟩
  intro p hp hbox
  have he' := hu.satisfies p hp
  rw [inside hl (p := p) (hbox.trans_lt (by norm_num))] at he'
  have ha := Q.agrees L hbox (u p) (firstJet u p,v p)
  simpa only [ha.1,ha.2.1,ha.2.2] using he'

end Equation

end

end NullPenrose.Characteristic.Quasilinear.Wave
