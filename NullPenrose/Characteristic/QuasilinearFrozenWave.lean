module

public import NullPenrose.Characteristic.QuasilinearFrozen
public import NullPenrose.Characteristic.QuasilinearCylinder

/-!
# Propagation estimates for a forced periodic wave equation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}

open Propagation

theorem firstJet_periodic (h : ∀ p z, w (translate p z) = w p)
    (p : Point) (z : Axis → ℤ) : firstJet w (translate p z) = firstJet w p := by
  let q : Point := (0,fun i => z i)
  have hs (x : Point) : x + q = translate x z := Prod.ext (add_zero _) rfl
  have he : fderiv ℝ w (translate p z) = fderiv ℝ w p := by
    rw [← hs,← fderiv_comp_add_right,show (fun x => w (x+q)) = w from
      funext fun x => by rw [hs,h]]
  simp only [firstJet,along,he,h]

theorem firstJet_zero (h : w =ᶠ[𝓝 p] 0) : firstJet w p = 0 := by
  simp [firstJet,along,h.eq_of_nhds,h.fderiv_eq]
  rfl

namespace Equation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Q : Equation F V} {v : Point → V} {c δ ρ t l r : ℝ}

def unforced (Q : Equation F V) : Operator F :=
  ⟨Q.B,Q.C,fun x => Q.R (x.1,x.2,0)⟩

theorem Hyperbolic.unforced_regular (h : Q.Hyperbolic a b ρ) : Q.unforced.Regular :=
  ⟨h.B.smooth,h.C.smooth,h.R.smooth.comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))⟩

theorem Hyperbolic.unforced_zero (h : Q.Hyperbolic a b ρ) (hp : p.1 ∈ Icc a b) :
    Q.unforced.op 0 p = 0 := by
  rw [Operator.op,firstJet_zero (w := 0) (EventuallyEq.refl _ _)]
  have h0 (q : Point) : along q (0 : Point → F) = 0 := by ext; simp [along]
  simp [unforced,spatialPart,h0,h.zero p hp]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Solves.initial_jet (hw : Q.Solves v a b c δ w) (ha : a < 0) (hb : 0 < b)
    (hc : 0 ≤ c) (x : Space) : firstJet w (0,x) = 0 := by
  have hp : ((0 : ℝ),x) ∈ region a b := ⟨⟨ha,hb⟩,mem_univ _⟩
  have hs : ContinuousAt (fun t : ℝ => firstJet w (t,x)) 0 :=
    (firstJet_smooth_at (hw.smooth _ hp)).continuousAt.comp
      (f := fun s : ℝ => (s,x)) (by fun_prop)
  apply tendsto_nhds_unique (hs.continuousWithinAt (s := Iio 0))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with t ht ht'
  have hq : (t,x) ∈ region a c := ⟨⟨ht',lt_of_lt_of_le ht hc⟩,mem_univ _⟩
  exact (firstJet_zero (((region_open a c).eventually_mem hq).mono fun q hq =>
    hw.initial q hq)).symm

omit [NormedSpace ℝ V] in
theorem Solves.unforced_zero (hw : Q.Solves v a b c δ w) (hp : p ∈ region a b)
    (hz : v p = 0) : Q.unforced.op w p = 0 := by
  rw [Operator.op,hw.satisfies p hp,hz]
  simp [unforced,spatialPart]

private theorem slab_region (ha : a < 0) (hb : t < b) : slab t l r ⊆ region a b :=
  fun _ hp => ⟨⟨ha.trans_le (slab_time hp).1, (slab_time hp).2.trans_lt hb⟩,mem_univ _⟩

variable [FiniteDimensional ℝ F]

theorem Hyperbolic.frozen_symmetrizes (h : Q.Hyperbolic a b ρ) (hp : p.1 ∈ Icc a b) :
    Symmetrizes (fun p => Q.weight (p,0)) (fun j p => Q.matrix j (p,0)) p := by
  have h₀ : ‖(0 : F)‖ ≤ ρ := by simpa using h.radius.le
  exact h.unforced_regular.frozen_symmetrizes (u := 0) contDiffAt_const
    (h.symmetric p hp 0 h₀) (h.positive p hp 0 h₀)

theorem Hyperbolic.residual_bound (h : Q.Hyperbolic a b ρ)
    (hw : Q.Solves v a b c δ w) (ha : a < 0) (hb : t < b) (l r : ℝ) :
    ∃ M : ℝ, ∀ p ∈ slab t l r, v p = 0 →
      ‖residual (fun j p => Q.matrix j (p,0)) (firstJet w) p‖ ≤ M * ‖firstJet w p‖ := by
  obtain ⟨M,_,hM⟩ := h.unforced_regular.residual_bound (slab_compact t l r)
    (u := 0) (fun _ _ => contDiffAt_const) (fun p hp => hw.smooth p (slab_region ha hb hp))
  refine ⟨M,fun p hp hz => hM p hp ?_⟩
  have hq := slab_region ha hb hp
  rw [zero_add,hw.unforced_zero hq hz,h.unforced_zero ⟨hq.1.1.le,hq.1.2.le⟩]

theorem Hyperbolic.cylinder (h : Q.Hyperbolic a b ρ)
    (hw : Q.Solves v a b c δ w) (ha : a < 0) (hb : 0 < b) (hc : 0 ≤ c) (ht : t < b)
    (l r : ℝ) :
    Cylinder (fun p => Q.weight (p,0)) (fun j p => Q.matrix j (p,0)) (firstJet w) t l r := by
  have hjet : AngularPeriodic (firstJet w) := fun p z _ => firstJet_periodic hw.periodic p z
  refine ⟨fun p hp => h.frozen_symmetrizes ?_,fun p hp =>
    (firstJet_smooth_at (hw.smooth p (slab_region ha ht hp))).of_le (by simp),
    hjet,AngularPeriodic.flux ?_ ?_ hjet,fun x _ => hw.initial_jet ha hb hc x⟩
  · have hq := slab_region ha ht hp
    exact ⟨hq.1.1.le,hq.1.2.le⟩
  · intro p z _
    simp only [weight,h.C.periodic]
  intro j p z _
  simp only [matrix,h.B.periodic,h.C.periodic]

end Equation

end NullPenrose.Characteristic.Quasilinear.Wave
