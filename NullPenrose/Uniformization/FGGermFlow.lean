module

public import NullPenrose.Uniformization.FGGeneratorFlow


/-!
# Smooth ODE germs and a common inverse along a compact initial set

Solutions of finite-order extensions agree near each initial point
by local uniqueness. Their common germ is therefore smooth to every
order. A separate compactness argument upgrades local inverses at fixed
points to an inverse on one neighborhood.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK

namespace Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {x : E} {k l : ℕ}

/-- Finite-order smooth vector fields that agree near one initial
point have the same germ of jointly parameterized solutions. -/
lemma same_germ (hf : ContDiff ℝ (k+1 : ℕ) f)
    (F : FullFlow k f) (G : FullFlow l g) (h : g =ᶠ[𝓝 x] f) :
    F.map =ᶠ[𝓝 (x,(0:ℝ))] G.map := by
  have hh : ∀ᶠ p in 𝓝 (x,(0:ℝ)), g (G.map p) = f (G.map p) := by
    have he : ContinuousAt G.map (x,0) := G.regular.continuous.continuousAt
    have hh : g =ᶠ[𝓝 (G.map (x,0))] f := by rw [G.zero]; exact h
    exact he.eventually hh
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hh
  filter_upwards [Metric.ball_mem_nhds (x,(0:ℝ)) hr] with p hp
  obtain ⟨y,t⟩ := p
  have hEq (s : ℝ) (hs : |s| ≤ |t|) : g (G.map (y,s)) = f (G.map (y,s)) := by
    apply he
    exact lt_of_le_of_lt (show dist (y,s) (x,(0:ℝ)) ≤ dist (y,t) (x,(0:ℝ)) by
      simpa only [Prod.dist_eq,Real.dist_eq,sub_zero] using
        max_le_max (le_refl (dist y x)) hs) hp
  rcases le_total 0 t with ht|ht
  · refine solution_unique (v := fun s => G.map (y,s)) hf (fun s _ => F.solve y s) (fun s hs => ?_)
      ((F.zero y).trans (G.zero y).symm) (right_mem_Icc.mpr ht)
    exact (G.solve y s).congr_deriv (hEq _ (by
      rw [abs_of_nonneg hs.1,abs_of_nonneg ht]; exact hs.2))
  have hu (s : ℝ) : HasDerivAt (fun r => F.map (y,-r)) (-f (F.map (y,-s))) s := by
    simpa [Function.comp_def] using (F.solve y (-s)).scomp s (hasDerivAt_id' s).neg
  have hv (s : ℝ) (hs : s ∈ Icc 0 (-t)) :
      HasDerivAt (fun r => G.map (y,-r)) (-f (G.map (y,-s))) s := by
    have hg := G.solve y (-s)
    rw [hEq _ (by rw [abs_neg,abs_of_nonneg hs.1,abs_of_nonpos ht]; exact hs.2)] at hg
    simpa [Function.comp_def] using hg.scomp s (hasDerivAt_id' s).neg
  simpa using solution_unique hf.neg (fun s _ => hu s) hv (by simp [F.zero,G.zero])
    (right_mem_Icc.mpr (neg_nonneg.mpr ht))

variable [FiniteDimensional ℝ E] {K : Set E}

lemma compact_representative (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ F : E → E, ContDiff ℝ n F ∧ HasCompactSupport F ∧ ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  let U := {p | ContDiffAt ℝ n f p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p h =>
    (show ContDiffAt ℝ n f p from h).eventually (by simp)
  have hs : K ⊆ U := fun x hx => contDiffAt_infty.mp (hf x hx) n
  obtain ⟨D,hD,hJ,hU⟩ := exists_compact_between hK ho hs
  obtain ⟨C,hC,hL,hC'⟩ := exists_compact_between hK isOpen_interior hJ
  obtain ⟨χ,hχ,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := n) isOpen_interior hC.isClosed hC'
  have hc : HasCompactSupport χ := by
    rw [HasCompactSupport,tsupport,he]
    exact hD.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hD.isClosed)
  refine ⟨χ • f,?_,hc.smul_right,fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hd : p ∈ D
    · exact (hχ.contDiffAt (x := p)).smul (hU hd)
    · refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
      filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hd] with q hq
      have hz : χ q = 0 := by
        apply Function.notMem_support.mp
        rw [he]
        exact fun h => hq (interior_subset h)
      change χ q • f q = 0
      rw [hz,zero_smul]
  · filter_upwards [isOpen_interior.mem_nhds (hL hx)] with q hq
    change χ q • f q = f q
    rw [(h₁ q).mp (interior_subset hq),one_smul]

/-- A smooth family near a compact set of initial conditions, with a C²
representative on the full product. -/
structure Germ (f : E → E) (K : Set E) where
  map : E × ℝ → E
  regular : ContDiff ℝ 2 map
  smooth : ∀ x ∈ K, ContDiffAt ℝ ∞ map (x,0)
  zero : ∀ x, map (x,0) = x
  solve : ∀ x ∈ K, ∀ᶠ p in 𝓝 (x,(0:ℝ)),
    HasDerivAt (fun s => map (p.1,s)) (f (map p)) p.2

theorem germ (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    Nonempty (Germ f K) := by
  obtain ⟨g,hg,hc,he⟩ := compact_representative hK hf (1+1)
  obtain ⟨G⟩ := flow_of_compact (k := 1) hg hc
  refine ⟨⟨G.map,G.regular,?_,G.zero,?_⟩⟩
  · intro x hx
    refine contDiffAt_infty.mpr fun n => ?_
    obtain ⟨a,ha,hc',he'⟩ := compact_representative hK hf (n+1)
    obtain ⟨H⟩ := flow_of_compact (k := n) ha hc'
    have h := same_germ hg G H ((he' x hx).trans (he x hx).symm)
    exact (H.regular.contDiffAt.of_le (by norm_cast; omega)).congr_of_eventuallyEq h
  · intro x hx
    have hh : g =ᶠ[𝓝 (G.map (x,0))] f := by rw [G.zero]; exact he x hx
    filter_upwards [G.regular.continuous.continuousAt.eventually hh] with p hp
    exact (G.solve p.1 p.2).congr_deriv hp

omit [FiniteDimensional ℝ E] in
/-- An ambient map that fixes a compact set and has identity derivative
there admits a common smooth inverse near the entire set. -/
theorem inverse_near [CompleteSpace E] (hK : IsCompact K) {p : E → E}
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ p x)
    (hp : ∀ x ∈ K, p x = x)
    (hd : ∀ x ∈ K, HasFDerivAt p (ContinuousLinearMap.id ℝ E) x) :
    ∃ a : E → E, ∀ x ∈ K, a x = x ∧ ContDiffAt ℝ ∞ a x ∧
      (∀ᶠ y in 𝓝 x, a (p y) = y) ∧ ∀ᶠ y in 𝓝 x, p (a y) = y := by
  let I := ContinuousLinearEquiv.refl ℝ E
  have hs (x : E) (hx : x ∈ K) : HasStrictFDerivAt p (I : E →L[ℝ] E) x :=
    (h x hx).hasStrictFDerivAt (hd x hx) (by simp)
  let R := {z : E × E | p z.1 = p z.2 → z.1 = z.2}
  have hr : K ×ˢ K ⊆ interior R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : x = y
    · subst y
      have hl := (hs x hx).eventually_left_inverse
      filter_upwards [continuousAt_fst.eventually hl,continuousAt_snd.eventually hl] with z h₁ h₂
      intro h₃
      exact h₁.symm.trans ((congrArg _ h₃).trans h₂)
    have hc : ContinuousAt (fun z : E × E => (p z.1,p z.2)) (x,y) :=
      ((h x hx).continuousAt.comp continuousAt_fst).prodMk
        ((h y hy).continuousAt.comp continuousAt_snd)
    have hne : p x ≠ p y := by rwa [hp _ hx,hp _ hy]
    filter_upwards [hc.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with z hz
    exact fun h' => False.elim (hz h')
  obtain ⟨U,V,hU,hV,h₁,h₂,hr'⟩ := generalized_tube_lemma hK hK isOpen_interior hr
  let W := U ∩ V
  have hw : IsOpen W := hU.inter hV
  have hk : K ⊆ W := subset_inter h₁ h₂
  have hi : InjOn p W :=
    fun x hx y hy => interior_subset (hr' (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩))
  let a := Function.invFunOn p W
  have ha : LeftInvOn a p W := hi.leftInvOn_invFunOn
  refine ⟨a,fun x hx => ?_⟩
  have hl : ∀ᶠ y in 𝓝 x, a (p y) = y := by
    filter_upwards [hw.mem_nhds (hk hx)] with y hy
    exact ha hy
  have hh := hs x hx
  have he : a =ᶠ[𝓝 (p x)] hh.localInverse p I x := by
    filter_upwards [hh.eventually_right_inverse,
      hh.localInverse_tendsto.eventually hl] with z hz he
    rw [hz] at he
    exact he
  have hc := ((h x hx).to_localInverse (f' := I) (hd x hx) (by simp)).congr_of_eventuallyEq he
  have hr : ∀ᶠ y in 𝓝 (p x), p (a y) = y := by
    filter_upwards [he,hh.eventually_right_inverse] with y he hr
    rw [he,hr]
  rw [hp x hx] at hc hr
  exact ⟨(congrArg a (hp x hx)).symm.trans (ha (hk hx)),hc,hl,hr⟩

end Flow

end NullPenrose.Uniformization.FG
end
