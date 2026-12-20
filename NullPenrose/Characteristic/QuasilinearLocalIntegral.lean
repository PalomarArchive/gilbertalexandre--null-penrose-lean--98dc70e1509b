module

public import NullPenrose.Characteristic.QuasilinearLocalTrace

/-!
# Local energy inequality and matching boundary currents

The cutoff vanishes in a neighborhood of points beyond the available
slab. Thus neither regularity nor a field equation is used there.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation Goursat Goursat.Chart

namespace Rect

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {p : Point} {ε V r b t : ℝ} {x : Plane}

variable {K ρ : ℝ}

theorem residual_bound (h : LocalProblem B C w ε V x r) :
    ∃ M : ℝ, ∀ q ∈ region ε V x r,
      ‖residual (matrixAt F B C) (firstJet w) q‖ ≤ M * ‖firstJet w q‖ := by
  obtain ⟨M,hM⟩ := h.bound
  let P : Operator F := ⟨fun z => B z.1,fun z => C z.1,fun _ => 0⟩
  refine ⟨max 1 M,fun q hq => ?_⟩
  have ht : ‖along Wave.time w q‖ ≤ ‖firstJet w q‖ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hb : ‖P.frozenWave 0 w q‖ ≤ M * ‖firstJet w q‖ := by
    have he := hM (decode 1 q) hq
    rw [encode_decode zero_lt_one] at he
    exact he
  change ‖residual (P.frozen 0) (firstJet w) q‖ ≤ _
  rw [P.frozen_residual 0 (smooth h hq),Prod.norm_def,Prod.norm_def,norm_zero]
  exact max_le (ht.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
    (max_le (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
      (by positivity))

variable [FiniteDimensional ℝ F]

theorem symmetric (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r) :
    Symmetrizes (energyAt F C) (matrixAt F B C) p :=
  regular_waves F (regular h hp).1 (regular h hp).2 (spatial h hp).1 (spatial h hp).2

omit [FiniteDimensional ℝ F] in
theorem jets (h : LocalProblem B C w ε V x r) (hp : p ∈ region ε V x r) :
    ContDiffAt ℝ 1 (firstJet w) p :=
  (firstJet_smooth_at (smooth h hp)).of_le (by simp)

structure Estimates (e : Point → ℝ) (J : Axis → Point → ℝ) (M : ℝ) (p : Point) : Prop where
  energy : ContDiffAt ℝ 1 e p
  flux : ∀ i, ContDiffAt ℝ 1 (J i) p
  nonneg : 0 ≤ e p
  bound : divergence e J p ≤ M * e p

theorem inactive {η : Point → ℝ} (M : ℝ) (e : Point → ℝ) (J : Axis → Point → ℝ)
    (he : η =ᶠ[𝓝 p] 0) : Estimates (η * e) (multiply η J) M p := by
  have hz (f : Point → ℝ) : η * f =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [he] with q hq
    simp [hq]
  refine ⟨contDiffAt_const.congr_of_eventuallyEq (hz e),
    fun i => contDiffAt_const.congr_of_eventuallyEq (hz (J i)), ?_,?_⟩
  · exact (hz e).eq_of_nhds.ge
  unfold divergence multiply
  have hf (f : Point → ℝ) : fderiv ℝ (η * f) p = 0 := by
    rw [(hz f).fderiv_eq]; simp
  simp [hf,(hz e).eq_of_nhds]

theorem estimates (h : LocalProblem B C w ε V x r)
    (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ) :
    ∃ M : ℝ, ∀ q ∈ sector V x r,
      Estimates (taper x r ρ K * density C w) (multiply (taper x r ρ K) (currents B C w)) M q := by
  obtain ⟨S,hS⟩ := residual_bound h
  obtain ⟨M,_,hm⟩ := energy_rate (compact ε V x r) (fun _ hq => symmetric h hq) S
  refine ⟨M+0, fun q hq => ?_⟩
  rcases le_total ε (U q) with hu | hu
  · exact inactive _ _ _ (taper_off hc hs hq hu)
  have hr := sector_region hq hu
  have ha := symmetric h hr
  have hj := jets h hr
  have ht := (regular_taper x r ρ K).contDiffAt (x := q)
  refine ⟨ht.mul (regular_quadratic ha.regular hj),
    fun i => ht.mul (regular_quadratic (ha.regular_flux i) hj),
    mul_nonneg (taper_nonneg _ _ _ _ _) (ha.nonneg _),?_⟩
  exact weighted_rate ha hj ht (taper_nonneg x r ρ K)
    (fun ht _ => admissible_taper h hc hs hq ht) M
    (fun _ => hm _ hr _ hj (hS q hr))

theorem edge_zero (h : LocalProblem B C w ε V x r)
    (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ) (hV : 0 < V)
    (hp : p ∈ box V x r) (i : Axis) (he : p.2 i = lo x r i ∨ p.2 i = hi x r i) :
    coneFlux 1 (taper x r ρ K * density C w)
      (multiply (taper x r ρ K) (currents B C w)) i p = 0 := by
  have hw := in_sector hp h.radius le_rfl
  cases i using Fin.cases with
  | zero =>
    have ht (k : ℝ) := weighted_trace (k := k) h hc hs hV hw
    rw [coneFlux,ite_eq_left rfl,Pi.add_apply,Pi.mul_apply,Function.comp_apply,
      Function.comp_apply,tilt]
    simp only [lo_zero,hi_zero] at he
    rcases he with he | he
    · have h₁ := ht (k := 1) (Or.inr rfl) (by simp [he])
      rw [he]
      linarith only [h₁]
    · have h₁ := ht (k := -1) (Or.inl rfl) (by simp [he])
      rw [he]
      linarith only [h₁]
  | succ j =>
    have hz : taper x r ρ K (cone 1 p) = 0 := by
      apply le_antisymm _ (taper_nonneg _ _ _ _ _)
      rw [← not_lt, taper_pos]
      have he' : profile x r (ang (cone 1 p)) = 0 := by
        rw [ang_cone]
        exact profile_edge j (by simpa only [ang_apply,lo_succ,hi_succ] using he)
      have hu := hw.2.1
      unfold U at hu
      simp only [shape,he',sq,mul_zero]
      linarith only [hu]
    rw [coneFlux,ite_eq_right (Fin.succ_ne_zero j)]
    simp [coneEnergy,multiply,hz]

theorem matching (h : LocalProblem B C w ε V x r)
    (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ) (hV : 0 < V) (ht : t ≤ V) :
    Matches (coneFlux 1 (taper x r ρ K * density C w)
      (multiply (taper x r ρ K) (currents B C w))) 0 t (lo x r) (hi x r) := by
  intro i q hq he
  have hq' : q ∈ box V x r := ⟨hq.1,⟨hq.2.1.trans ht,hq.2.2⟩⟩
  have hu : (q.1,Function.update q.2 i (hi x r i)) ∈ box V x r :=
    update_box hq' ⟨he ▸ hq.2.2 i,le_rfl⟩
  exact (edge_zero h hc hs hV hu i (Or.inr (Function.update_self _ _ _))).trans
    (edge_zero h hc hs hV hq' i (Or.inl he)).symm

end Rect

end Wave

end NullPenrose.Characteristic.Quasilinear
