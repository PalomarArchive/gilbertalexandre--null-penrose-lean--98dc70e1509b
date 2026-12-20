module

public import NullPenrose.Characteristic.QuasilinearWaveAxes
public import NullPenrose.Restart.CornerFinite

/-!
# Exact recovery and closed-leg data for the localized characteristic problem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Reduction
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}

variable {P : Formula F} {L t V ε δ : ℝ} {f : Slice → F} {K : Set Plane}
    (H : Prepared P f L V K)

theorem prepared_quadrant (hε : 0 < ε) (t : ℝ) :
    QuadrantSupport (fun p => H.forcing ε (Lattice.center p)) L t := by
  intro p _ hz hp
  by_contra hn
  have hx : ‖(Lattice.center p).2‖ < 1/3 :=
    lt_of_not_ge fun h => hn (H.forcing_spatial _ _ h)
  obtain ⟨hh,hh'⟩ := H.forcing_support hε _ hn
  rw [decode_apply] at hh hh'
  simp only [center_longitudinal hz hx] at hh hh'
  change (p.1-L*p.2 0)/2 ∈ Icc 0 (2*ε) at hh
  change (p.1+L*p.2 0)/2 ∈ Icc 0 (2*V) at hh'
  rcases hp with hp | hp <;> linarith [hh.1,hh'.1]

theorem prepared_solve [FiniteDimensional ℝ F] (hL : 0 < L)
    (ht : (0:ℝ) ∈ Ioo a b) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ w, H.perturbation.Interior L (H.forcing ε) a b 0 δ w := by
  obtain ⟨η,hη,he⟩ := H.perturbation.solve_box (H.system_local (ht.1.trans ht.2)) hL hδ
  filter_upwards [self_mem_nhdsWithin,H.small hL a b hη] with ε hε hs
  refine he _ (H.forcing_smooth ε) (H.forcing_spatial ε) hs 0 ht (fun p hp => ?_)
  exact past_zero (H.forcing_smooth ε).continuous
    (fun _ hn => le_of_not_gt (fun h => hn (H.forcing_negative hε _ h))) hp.2

theorem prepared_legs [FiniteDimensional ℝ F] (hL : 0 < L)
    (ha : a < 0) (ht : t < b) (htL : t ≤ L/2) (hε : 0 < ε)
    (hw : H.perturbation.Interior L (H.forcing ε) a b 0 δ w)
    (hp : p.1 ∈ Icc 0 t) (hz : p.2 0 ∈ Icc (-(1/2) : ℝ) (1/2))
    (he : p.1 ≤ L * |p.2 0|) :
    ∀ n, iteratedFDeriv ℝ n w p = 0 := by
  have hab := (ha.trans_le hp.1).trans (hp.2.trans_lt ht)
  have hc : (H.perturbation.periodize L).CausalAxes L t :=
    causal_normalized (P := H.system) (g := H.function) hL htL H.canonical
  exact hw.toSolves.closed_legs (H.perturbation.periodic_system (H.system_local hab) hL)
    ha le_rfl ht hL (by linarith) hc (fun q z =>
      congrArg (H.forcing ε) (Lattice.center_translate q z))
    (prepared_quadrant H hε t) p hp hz he

theorem prepared_recover (hL : 0 < L) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (hw : H.perturbation.Interior L (H.forcing ε) a b 0 δ w)
    {q : Slice} (hq : q ∈ Transverse.slab ε V K)
    (ht : encode L q ∈ region a b) (hx : ‖(encode L q).2‖ ≤ 1/4) :
    H.system.op (H.function + w ∘ encode L) q = 0 := by
  have hr (z) := Ioo_subset_Icc_self (H.global z).1.1
  apply recover_at H.system hL H.approximation.smooth (hw.smooth _ ht) (hr _) (hr _)
  have hh : ((H.system.normalized L).perturbation H.background).Interior L
      (H.forcing ε) a b 0 δ w := hw
  have he := hh.op_eq H.background_smooth ht hx
  have hb : H.system.reduced.op H.function q = H.correction ε q :=
    sub_eq_zero.mp (H.approximation.vanish ε hε h₁ hq)
  rw [H.system.op_eq H.approximation.smooth] at hb
  have hm : H.forcing ε (encode L q) =
      H.system.factor L (encode L q,H.function q) • H.system.op H.function q := by
    simp [Prepared.forcing,Prepared.mask,Prepared.background,decode_encode hL,
      Lattice.cutoff_one hx,hb]
  rw [hm] at he
  exact he

end NullPenrose.Characteristic.Quasilinear.Wave
