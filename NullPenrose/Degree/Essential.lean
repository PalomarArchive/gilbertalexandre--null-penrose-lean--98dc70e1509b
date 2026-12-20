module

public import NullPenrose.Degree.Schauder
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Piecewise
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Essential maps and topological transversality

Granas' theory of essential maps is the homotopy part of Leray–Schauder degree theory that needs
no integer-valued invariant. In a real normed space `X`, for `O ⊆ X`:

* `IsCompactMapOn G S`: `G` is continuous on `S` with values in a compact set.
* `IsEssential O F`: `F` has no fixed point on `frontier O`, and every compact map on `closure O`
  that agrees with `F` on `frontier O` has a fixed point in `O`. An essential compact map has a
  fixed point in `O` (`IsEssential.exists_fixedPoint`).
* `isEssential_const`: for `O` open, the constant map `x₀ ∈ O` is essential (extend by `x₀`
  outside `closure O` and apply `schauder_fixedPoint` on the closed convex hull of the range).
* `IsEssential.of_homotopy` (**topological transversality**): if `H : [0,1] × closure O → X` is a
  compact homotopy without fixed points on `frontier O` and `H 0` is essential, then `H 1` is
  essential. A fixed-point-free compact `G = H 1` on `frontier O` would give, through a Urysohn
  function equal to `0` on `frontier O` and to `1` on the fixed-point set of the concatenated
  homotopy `H 0 ⇝ H 1 ⇝ G`, a fixed-point-free compact map equal to `H 0` on `frontier O`.
* `isEssential_of_unique_fixedPoint` (**index one**): if `X` is complete, `O` is bounded, open and
  star-shaped about `x₀ ∈ O`, `F` is compact on `closure O` with `x₀` as its only fixed point,
  and `DF(x₀) = 0`, i.e. `D(Id - F)(x₀) = Id`, then `F` is essential. The shrinking homotopy
  `Φ s y = x₀ + s⁻¹ (F (x₀ + s (y - x₀)) - x₀)` (`shrinkHomotopy`) joins the constant `x₀`
  (`s = 0`) to `F` (`s = 1`) without fixed points on `frontier O`; it is continuous at `s = 0`
  and compact because `F (x₀ + h) - x₀ = o(h)`.
-/

@[expose] public section

namespace NullPenrose.Degree

noncomputable section

open Set Metric Filter Topology Function

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `G` is continuous on `S` with values in a compact set. -/
structure IsCompactMapOn (G : X → X) (S : Set X) : Prop where
  continuousOn : ContinuousOn G S
  exists_isCompact : ∃ K, IsCompact K ∧ MapsTo G S K

/-- **Essential map** (Granas): `F` has no fixed point on `frontier O`, and every compact map on
`closure O` that agrees with `F` on `frontier O` has a fixed point in `O`. -/
def IsEssential (O : Set X) (F : X → X) : Prop :=
  (∀ x ∈ frontier O, F x ≠ x) ∧
    ∀ G : X → X, IsCompactMapOn G (closure O) → EqOn G F (frontier O) → ∃ x ∈ O, G x = x

variable {O : Set X}

omit [NormedSpace ℝ X] in
lemma IsEssential.exists_fixedPoint {F : X → X} (h : IsEssential O F)
    (hF : IsCompactMapOn F (closure O)) : ∃ x ∈ O, F x = x :=
  h.2 F hF fun _ _ => rfl

omit [NormedSpace ℝ X] in
lemma IsEssential.congr_frontier {F F' : X → X} (h : IsEssential O F)
    (hFF : EqOn F F' (frontier O)) : IsEssential O F' :=
  ⟨fun x hx hfx => h.1 x hx ((hFF hx).trans hfx),
    fun G hG hGF => h.2 G hG (hGF.trans hFF.symm)⟩

omit [NormedSpace ℝ X] in
lemma not_mem_of_mem_frontier (hO : IsOpen O) {x : X} (hx : x ∈ frontier O) : x ∉ O := by
  rw [hO.frontier_eq] at hx
  exact hx.2

/-! ## Constant maps are essential -/

/-- The constant map with value `x₀ ∈ O` is essential on the open set `O` (Schauder). -/
theorem isEssential_const (hO : IsOpen O) {x₀ : X} (hx₀ : x₀ ∈ O) :
    IsEssential O (fun _ => x₀) := by
  refine ⟨fun x hx hx₀x => not_mem_of_mem_frontier hO hx (hx₀x ▸ hx₀), fun G hG hGF => ?_⟩
  classical
  obtain ⟨K, hK, hGK⟩ := hG.exists_isCompact
  set Gh : X → X := (closure O).piecewise G (fun _ => x₀) with hGh
  have hfr : ∀ a ∈ frontier (closure O), G a = x₀ := fun a ha => hGF (frontier_closure_subset ha)
  have hGhc : Continuous Gh :=
    continuous_piecewise hfr (by rw [closure_closure]; exact hG.continuousOn) continuousOn_const
  set K' := insert x₀ K
  have hK' : IsCompact K' := hK.insert x₀
  set C := closure (convexHull ℝ K')
  have hCc : Convex ℝ C := (convex_convexHull ℝ K').closure
  have hK'C : K' ⊆ C := (subset_convexHull ℝ K').trans subset_closure
  have hGhK : ∀ x, Gh x ∈ K' := by
    intro x
    by_cases hx : x ∈ closure O
    · simp only [Gh, piecewise, hx, ↓reduceIte]; exact mem_insert_of_mem _ (hGK hx)
    · simp only [Gh, piecewise, hx, ↓reduceIte]; exact mem_insert _ _
  obtain ⟨x, -, hx⟩ := schauder_fixedPoint hCc isClosed_closure ⟨x₀, hK'C (mem_insert _ _)⟩
    hGhc.continuousOn (fun x _ => hK'C (hGhK x)) hK' (fun x _ => hGhK x)
  by_cases hxO : x ∈ closure O
  · have hGx : G x = x := by simpa [Gh, piecewise, hxO] using hx
    by_cases hxO' : x ∈ O
    · exact ⟨x, hxO', hGx⟩
    · have hxfr : x ∈ frontier O := by rw [hO.frontier_eq]; exact ⟨hxO, hxO'⟩
      have h1 : x = x₀ := hGx.symm.trans (hGF hxfr)
      exact absurd (h1 ▸ hx₀) hxO'
  · have h1 : x₀ = x := by simpa [Gh, piecewise, hxO] using hx
    exact absurd (subset_closure (h1 ▸ hx₀)) hxO

/-! ## Topological transversality -/

/-- `min (2 s) 1`: the first half of a concatenation parameter. -/
def clampA (s : ℝ) : ℝ := min (2 * s) 1

/-- `max (2 s - 1) 0`: the second half of a concatenation parameter. -/
def clampB (s : ℝ) : ℝ := max (2 * s - 1) 0

lemma continuous_clampA : Continuous clampA := by unfold clampA; fun_prop
lemma continuous_clampB : Continuous clampB := by unfold clampB; fun_prop

lemma clampA_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clampA s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (by linarith [hs.1]) zero_le_one, min_le_right _ _⟩

lemma clampB_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clampB s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [hs.2]) zero_le_one⟩

lemma clampA_of_clampB_ne {s : ℝ} (h : clampB s ≠ 0) : clampA s = 1 := by
  unfold clampA
  unfold clampB at h
  have : 0 < 2 * s - 1 := by
    by_contra hle
    exact h (max_eq_right (not_lt.1 hle))
  exact min_eq_right (by linarith)

/-- **Topological transversality.** Essentiality is invariant under compact homotopies without
fixed points on the frontier. -/
theorem IsEssential.of_homotopy {H : ℝ → X → X}
    (hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ closure O))
    (hHK : ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (closure O) K)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier O, H t x ≠ x) (h0 : IsEssential O (H 0)) :
    IsEssential O (H 1) := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hbd 1 h1I, fun G hG hGF => ?_⟩
  by_contra hno
  have hnoO : ∀ x ∈ O, G x ≠ x := fun x hx hGx => hno ⟨x, hx, hGx⟩
  obtain ⟨KH, hKH, hHKm⟩ := hHK
  obtain ⟨KG, hKG, hGKm⟩ := hG.exists_isCompact
  set Ψ : ℝ → X → X := fun s x => (1 - clampB s) • H (clampA s) x + clampB s • G x with hΨ
  have hHc : ContinuousOn (fun p : ℝ × X => H (clampA p.1) p.2) (Icc 0 1 ×ˢ closure O) := by
    have hmap : MapsTo (fun p : ℝ × X => (clampA p.1, p.2)) (Icc 0 1 ×ˢ closure O)
        (Icc 0 1 ×ˢ closure O) := fun p hp => ⟨clampA_mem hp.1, hp.2⟩
    exact hH.comp ((continuous_clampA.comp continuous_fst).prodMk continuous_snd).continuousOn
      hmap
  have hGc : ContinuousOn (fun p : ℝ × X => G p.2) (Icc 0 1 ×ˢ closure O) :=
    hG.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2
  have hB : Continuous fun p : ℝ × X => clampB p.1 := continuous_clampB.comp continuous_fst
  have hΨc : ContinuousOn (uncurry Ψ) (Icc 0 1 ×ˢ closure O) :=
    ((continuous_const.sub hB).continuousOn.smul hHc).add (hB.continuousOn.smul hGc)
  have hΨfr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier O, Ψ s x = H (clampA s) x := by
    intro s _ x hx
    by_cases hb : clampB s = 0
    · simp only [Ψ, hb, sub_zero, one_smul, zero_smul, add_zero]
    · rw [show Ψ s x = (1 - clampB s) • H (clampA s) x + clampB s • G x from rfl,
        clampA_of_clampB_ne hb, hGF hx, ← add_smul, sub_add_cancel, one_smul]
  have hΨ0 : ∀ x, Ψ 0 x = H 0 x := fun x => by
    simp [Ψ, clampA, clampB]
  have hΨ1 : ∀ x, Ψ 1 x = G x := fun x => by
    have hb : clampB 1 = 1 := by norm_num [clampB]
    simp only [Ψ, hb, sub_self, zero_smul, zero_add, one_smul]
  set D : Set X := {x | x ∈ closure O ∧ ∃ s ∈ Icc (0 : ℝ) 1, Ψ s x = x} with hD
  have hDcl : IsClosed D := by
    refine IsSeqClosed.isClosed fun u x hu hux => ?_
    have hu' : ∀ n, u n ∈ closure O ∧ ∃ s ∈ Icc (0 : ℝ) 1, Ψ s (u n) = u n := hu
    choose hu1 s hs hus using hu'
    obtain ⟨t, ht, ψ, hψ, hst⟩ := isCompact_Icc.tendsto_subseq hs
    have hxcl : x ∈ closure O := isClosed_closure.mem_of_tendsto hux (Eventually.of_forall hu1)
    refine ⟨hxcl, t, ht, ?_⟩
    have hlim1 : Tendsto (fun n => (s (ψ n), u (ψ n))) atTop (𝓝 (t, x)) :=
      hst.prodMk_nhds (hux.comp hψ.tendsto_atTop)
    have hlim2 : Tendsto (fun n => uncurry Ψ (s (ψ n), u (ψ n))) atTop (𝓝 (uncurry Ψ (t, x))) :=
      (hΨc (t, x) ⟨ht, hxcl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim1, Eventually.of_forall fun n => ⟨hs _, hu1 _⟩⟩)
    have hlim3 : Tendsto (fun n => uncurry Ψ (s (ψ n), u (ψ n))) atTop (𝓝 x) :=
      (hux.comp hψ.tendsto_atTop).congr fun n => (hus (ψ n)).symm
    exact tendsto_nhds_unique hlim2 hlim3
  have hDfr : Disjoint (frontier O) D := by
    refine Set.disjoint_left.2 fun x hxfr hxD => ?_
    obtain ⟨-, s, hs, hΨx⟩ := hxD
    rw [hΨfr s hs x hxfr] at hΨx
    exact hbd _ (clampA_mem hs) x hxfr hΨx
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed isClosed_frontier hDcl hDfr
  set G' : X → X := fun x => Ψ (φ x) x with hG'
  have hG'c : IsCompactMapOn G' (closure O) := by
    refine ⟨hΨc.comp (φ.continuous.prodMk continuous_id).continuousOn fun x hx => ⟨hφI x, hx⟩,
      ?_⟩
    refine ⟨(fun p : ℝ × X × X => (1 - p.1) • p.2.1 + p.1 • p.2.2) ''
      (Icc 0 1 ×ˢ (KH ×ˢ KG)), (isCompact_Icc.prod (hKH.prod hKG)).image (by fun_prop), ?_⟩
    intro x hx
    exact ⟨(clampB (φ x), H (clampA (φ x)) x, G x),
      ⟨clampB_mem (hφI x), hHKm _ (clampA_mem (hφI x)) hx, hGKm hx⟩, rfl⟩
  have hG'fr : EqOn G' (H 0) (frontier O) := by
    intro x hx
    have h0x : φ x = 0 := hφ0 hx
    simp only [G', h0x, hΨ0]
  obtain ⟨x, hxO, hG'x⟩ := h0.2 G' hG'c hG'fr
  have hxD : x ∈ D := ⟨subset_closure hxO, φ x, hφI x, hG'x⟩
  have hφx : φ x = 1 := hφ1 hxD
  apply hnoO x hxO
  rw [← hΨ1 x, ← hφx]
  exact hG'x

/-! ## Index one at a unique fixed point -/

/-- The shrinking homotopy `Φ s y = x₀ + s⁻¹ (F (x₀ + s (y - x₀)) - x₀)`; `Φ 0 ≡ x₀` and
`Φ 1 = F`. -/
def shrinkHomotopy (F : X → X) (x₀ : X) (s : ℝ) (y : X) : X :=
  x₀ + s⁻¹ • (F (x₀ + s • (y - x₀)) - x₀)

lemma shrinkHomotopy_zero (F : X → X) (x₀ y : X) : shrinkHomotopy F x₀ 0 y = x₀ := by
  simp [shrinkHomotopy]

lemma shrinkHomotopy_one (F : X → X) (x₀ y : X) : shrinkHomotopy F x₀ 1 y = F y := by
  simp [shrinkHomotopy]

lemma StarConvex.closure_of_isStar {x₀ : X} (h : StarConvex ℝ x₀ O) :
    StarConvex ℝ x₀ (closure O) := by
  intro y hy a b ha hb hab
  have hc : Continuous fun z : X => a • x₀ + b • z := by fun_prop
  exact map_mem_closure (f := fun z : X => a • x₀ + b • z) hc hy fun z hz => h hz ha hb hab

lemma add_smul_sub_mem_closure {x₀ : X} (hstar : StarConvex ℝ x₀ O) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {y : X} (hy : y ∈ closure O) : x₀ + s • (y - x₀) ∈ closure O := by
  have h := StarConvex.closure_of_isStar hstar hy (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have e : (1 - s) • x₀ + s • y = x₀ + s • (y - x₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rwa [e] at h

/-- The derivative estimate: `‖Φ s y - x₀‖ ≤ ε` for small `s > 0`, uniformly on `closure O`. -/
lemma shrinkHomotopy_small {x₀ : X} {F : X → X} (hfix : F x₀ = x₀)
    (hderiv : HasFDerivAt F (0 : X →L[ℝ] X) x₀) {R : ℝ} (hR : 0 < R)
    (hOR : ∀ y ∈ closure O, ‖y - x₀‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ s ∈ Ioc (0 : ℝ) σ, ∀ y ∈ closure O, ‖shrinkHomotopy F x₀ s y - x₀‖ ≤ ε := by
  have ho := hasFDerivAt_iff_isLittleO_nhds_zero.1 hderiv
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.1 (ho.def (by positivity : 0 < ε / R))
  refine ⟨δ / (2 * R), by positivity, fun s hs y hy => ?_⟩
  have hs0 := hs.1
  have hh : ‖s • (y - x₀)‖ ≤ s * R := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul_of_nonneg_left (hOR y hy) hs0.le
  have hsR : s * R < δ := by
    have := mul_le_mul_of_nonneg_right hs.2 hR.le
    calc s * R ≤ δ / (2 * R) * R := this
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hest := @hδh (s • (y - x₀)) (by rw [dist_zero_right]; linarith)
  simp only [zero_apply, sub_zero, hfix] at hest
  rw [shrinkHomotopy, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
  calc s⁻¹ * ‖F (x₀ + s • (y - x₀)) - x₀‖ ≤ s⁻¹ * (ε / R * ‖s • (y - x₀)‖) :=
        mul_le_mul_of_nonneg_left hest (by positivity)
    _ ≤ s⁻¹ * (ε / R * (s * R)) := by gcongr
    _ = ε := by field_simp

/-- **Index one.** On a bounded open set star-shaped about `x₀`, a compact map whose only fixed
point is `x₀`, with `D(Id - F)(x₀) = Id`, is essential. -/
theorem isEssential_of_unique_fixedPoint [CompleteSpace X] (hO : IsOpen O)
    (hOb : Bornology.IsBounded O) {x₀ : X} (hx₀ : x₀ ∈ O) (hstar : StarConvex ℝ x₀ O)
    {F : X → X} (hF : IsCompactMapOn F (closure O)) (hfix : F x₀ = x₀)
    (huniq : ∀ x ∈ O, F x = x → x = x₀) (hbd : ∀ x ∈ frontier O, F x ≠ x)
    (hderiv : HasFDerivAt F (0 : X →L[ℝ] X) x₀) : IsEssential O F := by
  set Φ := shrinkHomotopy F x₀ with hΦ
  obtain ⟨KF, hKF, hFK⟩ := hF.exists_isCompact
  -- a bound for `closure O`
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hOb.closure
  set R : ℝ := C₀ + ‖x₀‖ + 1 with hRdef
  have hC₀' : 0 ≤ C₀ := (norm_nonneg x₀).trans (hC₀ x₀ (subset_closure hx₀))
  have hR : 0 < R := by positivity
  have hOR : ∀ y ∈ closure O, ‖y - x₀‖ ≤ R := fun y hy => by
    have := norm_sub_le y x₀
    linarith [hC₀ y hy]
  have hw : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closure O, x₀ + p.1 • (p.2 - x₀) ∈ closure O :=
    fun p hp => add_smul_sub_mem_closure hstar hp.1 hp.2
  have hFw : ContinuousOn (fun p : ℝ × X => F (x₀ + p.1 • (p.2 - x₀))) (Icc 0 1 ×ˢ closure O) :=
    hF.continuousOn.comp (by fun_prop) hw
  -- continuity of the homotopy
  have hΦc : ContinuousOn (uncurry Φ) (Icc 0 1 ×ˢ closure O) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨σ, hσ, hσs⟩ := shrinkHomotopy_small hfix hderiv hR hOR (half_pos hε)
      refine ⟨σ, hσ, fun {p} hp hpd => ?_⟩
      obtain ⟨s', y'⟩ := p
      have hs' : |s'| < σ := by
        rw [Prod.dist_eq] at hpd
        have := (le_max_left _ _).trans_lt hpd
        simpa [Real.dist_eq] using this
      simp only [uncurry_apply_pair, Φ, shrinkHomotopy_zero, dist_eq_norm]
      rcases hp.1.1.eq_or_lt with h0' | hpos'
      · subst h0'; simp [shrinkHomotopy_zero, hε]
      · have := hσs s' ⟨hpos', by rw [abs_of_pos hpos'] at hs'; exact hs'.le⟩ y' hp.2
        linarith
    · have hinv : ContinuousWithinAt (fun p : ℝ × X => p.1⁻¹) (Icc 0 1 ×ˢ closure O) (s, y) :=
        ((continuous_fst.continuousAt).inv₀ hpos.ne').continuousWithinAt
      exact continuousWithinAt_const.add (hinv.smul ((hFw (s, y) ⟨hs, hy⟩).sub
        continuousWithinAt_const))
  -- compactness of the homotopy
  set A := uncurry Φ '' (Icc 0 1 ×ˢ closure O) with hA
  have hAtb : TotallyBounded A := by
    rw [Metric.totallyBounded_iff]
    intro η hη
    obtain ⟨σ, hσ, hσs⟩ := shrinkHomotopy_small hfix hderiv hR hOR (half_pos hη)
    set L := (fun p : ℝ × X => x₀ + p.1⁻¹ • (p.2 - x₀)) '' (Icc σ 1 ×ˢ KF)
    have hLc : ContinuousOn (fun p : ℝ × X => x₀ + p.1⁻¹ • (p.2 - x₀)) (Icc σ 1 ×ˢ KF) := by
      intro p hp
      have hp0 : p.1 ≠ 0 := (hσ.trans_le hp.1.1).ne'
      exact (continuousAt_const.add (((continuous_fst.continuousAt).inv₀ hp0).smul
        (continuous_snd.continuousAt.sub continuousAt_const))).continuousWithinAt
    have hL : IsCompact L := (isCompact_Icc.prod hKF).image_of_continuousOn hLc
    obtain ⟨t, htfin, htL⟩ := Metric.totallyBounded_iff.1 hL.totallyBounded η hη
    refine ⟨insert x₀ t, htfin.insert x₀, ?_⟩
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    simp only [mem_iUnion, mem_insert_iff, exists_prop, exists_eq_or_imp]
    by_cases hsσ : s ≤ σ
    · left
      rcases hs.1.eq_or_lt with h0 | hpos
      · subst h0
        simp [Φ, shrinkHomotopy_zero, hη]
      · rw [mem_ball, dist_eq_norm]
        have := hσs s ⟨hpos, hsσ⟩ y hy
        simp only [uncurry_apply_pair]
        linarith
    · right
      have hmem : uncurry Φ (s, y) ∈ L :=
        ⟨(s, F (x₀ + s • (y - x₀))), ⟨⟨(not_le.1 hsσ).le, hs.2⟩, hFK (hw (s, y) ⟨hs, hy⟩)⟩,
          rfl⟩
      simpa only [mem_iUnion, exists_prop] using htL hmem
  have hAK : IsCompact (closure A) := hAtb.closure.isCompact_of_isClosed isClosed_closure
  have hΦK : ∃ K, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (Φ t) (closure O) K :=
    ⟨closure A, hAK, fun t ht y hy => subset_closure ⟨(t, y), ⟨ht, hy⟩, rfl⟩⟩
  -- no fixed points on the frontier
  have hΦbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier O, Φ s y ≠ y := by
    intro s hs y hy hΦy
    have hyO := not_mem_of_mem_frontier hO hy
    have hycl : y ∈ closure O := frontier_subset_closure hy
    rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0
      rw [hΦ, shrinkHomotopy_zero] at hΦy
      exact hyO (hΦy ▸ hx₀)
    · have hwcl : x₀ + s • (y - x₀) ∈ closure O := hw (s, y) ⟨hs, hycl⟩
      have hΦy' : x₀ + s⁻¹ • (F (x₀ + s • (y - x₀)) - x₀) = y := hΦy
      have e1 : s⁻¹ • (F (x₀ + s • (y - x₀)) - x₀) = y - x₀ :=
        eq_sub_iff_add_eq.2 ((add_comm _ _).trans hΦy')
      have e2 : F (x₀ + s • (y - x₀)) - x₀ = s • (y - x₀) := by
        have h4 := congrArg (fun v => s • v) e1
        simp only [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h4
        exact h4
      have hFw' : F (x₀ + s • (y - x₀)) = x₀ + s • (y - x₀) := by
        have h3 : F (x₀ + s • (y - x₀)) = x₀ + (F (x₀ + s • (y - x₀)) - x₀) := by abel
        rw [e2] at h3
        exact h3
      by_cases hwO : x₀ + s • (y - x₀) ∈ O
      · have hwx := huniq _ hwO hFw'
        have : s • (y - x₀) = 0 := by simpa using hwx
        rcases smul_eq_zero.1 this with h | h
        · exact hpos.ne' h
        · exact hyO (sub_eq_zero.1 h ▸ hx₀)
      · exact hbd _ ⟨hwcl, fun h => hwO (interior_subset h)⟩ hFw'
  -- conclude by transversality from the constant map
  have hΦ0 : Φ 0 = fun _ => x₀ := funext fun y => shrinkHomotopy_zero F x₀ y
  have hΦ1 : Φ 1 = F := funext fun y => shrinkHomotopy_one F x₀ y
  have h0 : IsEssential O (Φ 0) := hΦ0 ▸ isEssential_const hO hx₀
  have h1 := IsEssential.of_homotopy hΦc hΦK hΦbd h0
  rwa [hΦ1] at h1

end

end NullPenrose.Degree
