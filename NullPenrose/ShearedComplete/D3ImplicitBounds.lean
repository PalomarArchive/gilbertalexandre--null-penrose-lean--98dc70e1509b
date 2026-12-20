module

public import NullPenrose.ShearedComplete.D3UniformJets

/-!
# Uniform parameter bounds for implicit equations on compact sets

Solutions indexed by time need not extend smoothly to the infinite-time
endpoint.  It suffices to compactify the equation, keep the graphs in a
compact set and verify transversality there.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.UniformJets

open Filter Topology MeasureTheory Set
open scoped ContDiff

variable {X Y Z T : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The parameter derivatives of a smooth family vary smoothly with the
remaining variables, in the operator norm. -/
theorem slice_jet {ψ : X × T → Y} {p : X × T} (h : ContDiffAt ℝ ∞ ψ p) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun q : X × T => iteratedFDeriv ℝ n (fun y => ψ (y,q.2)) q.1) p := by
  induction n with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ X Y).symm
    exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp p h
  | succ n ih =>
    let A (q : X × T) (z : X) := iteratedFDeriv ℝ n (fun y => ψ (y,q.2)) z
    have hA : ContDiffAt ℝ ∞ A.uncurry (p,p.1) :=
      ih.comp (p,p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) Y).symm
    exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp p
      (hA.fderiv (m := ∞) (g := Prod.fst) contDiffAt_fst (by simp))

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]

/-- An existing continuous branch through a simple zero inherits smoothness. -/
theorem smooth_implicit {F : X × Y → Z} {f : X → Y} {x : X}
    (hs : ContDiffAt ℝ ∞ F (x,f x))
    (hi : (fderiv ℝ F (x,f x) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible)
    (hc : ContinuousAt f x) (he : ∀ᶠ y in 𝓝 x, F (y,f y) = 0) :
    ContDiffAt ℝ ∞ f x := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine (hs.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq ?_
  filter_upwards [he,(continuousAt_id.prodMk hc).eventually
    (hs.eventually_apply_eq_iff_implicitFunction hn hi)] with y hy h
  exact (h.mp (hy.trans he.self_of_nhds.symm)).symm

variable [CompleteSpace T]

/-- Uniform parameter estimates from a transverse compact zero set.  The
time label need not be continuous, and different labels may select different
local implicit branches. -/
theorem of_implicit {K : Set X} {C : Set ((X × T) × Y)}
    {F : (X × T) × Y → Z} {v : ℝ → T} {f : ℝ → X → Y}
    (hC : IsCompact C)
    (hs : ∀ p ∈ C, ContDiffAt ℝ ∞ F p)
    (hz : ∀ p ∈ C, F p = 0)
    (hi : ∀ p ∈ C, (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ (X × T) Y).IsInvertible)
    (hm : ∀ t, 0 < t → ∀ x ∈ K, ((x,v t),f t x) ∈ C)
    (hc : ∀ t, 0 < t → ∀ x ∈ K, ContinuousAt (f t) x)
    (he : ∀ t, 0 < t → ∀ x ∈ K, ∀ᶠ y in 𝓝 x, F ((y,v t),f t y) = 0) :
    UniformJets f K := by
  intro n
  let P (U : Set ((X × T) × Y)) := ∃ M : ℝ, ∀ t, 0 < t → ∀ x ∈ K,
    ((x,v t),f t x) ∈ U → ‖iteratedFDeriv ℝ n (f t) x‖ ≤ M
  suffices H : P C by
    obtain ⟨M,hM⟩ := H
    exact ⟨M,fun t ht x hx => hM t ht x hx (hm t ht x hx)⟩
  refine hC.induction_on (p := P) ⟨0,fun _ _ _ _ h => h.elim⟩ ?_ ?_ ?_
  · rintro U V hUV ⟨M,hM⟩
    exact ⟨M,fun t ht x hx h => hM t ht x hx (hUV h)⟩
  · rintro U V ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨max M N,fun t ht x hx h => ?_⟩
    exact h.elim (fun hu => le_max_of_le_left (hM t ht x hx hu))
      (fun hv => le_max_of_le_right (hN t ht x hx hv))
  intro p hp
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let ψ := (hs p hp).implicitFunction hn (hi p hp)
  have hψ : ContDiffAt ℝ ∞ ψ p.1 := (hs p hp).contDiffAt_implicitFunction hn (hi p hp)
  let B (q : (X × T) × Y) := ‖iteratedFDeriv ℝ n (fun y => ψ (y,q.1.2)) q.1.1‖
  have hB : ContinuousAt B p := ((slice_jet hψ n).continuousAt.comp continuousAt_fst).norm
  obtain ⟨U,hU,ho,hpU⟩ := mem_nhds_iff.mp
    ((hs p hp).eventually_apply_eq_iff_implicitFunction hn (hi p hp))
  refine ⟨_,mem_nhdsWithin_of_mem_nhds
    (inter_mem (ho.mem_nhds hpU) (hB (Iio_mem_nhds (lt_add_one (B p))))),
    B p + 1,fun t ht x hx h => ?_⟩
  have hj : ContinuousAt (fun y => ((y,v t),f t y)) x :=
    (continuousAt_id.prodMk continuousAt_const).prodMk (hc t ht x hx)
  have heq : f t =ᶠ[𝓝 x] fun y => ψ (y,v t) := by
    filter_upwards [he t ht x hx,hj (ho.mem_nhds h.1)] with y hy hy'
    exact ((hU hy').mp (hy.trans (hz p hp).symm)).symm
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact le_of_lt (show B ((x,v t),f t x) < B p + 1 from h.2)

end NullPenrose.ShearedFit.RN.UniformJets
