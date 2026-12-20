module

public import NullPenrose.Uniformization.FGFlow

/-!
# Smooth flows on a common interval near compact initial data
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Chart.TransverseFamily

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open NullPenrose.Uniformization.FG.Flow

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem extend_field {D L : Set E} {f : E → E}
    (hD : IsOpen D) (hL : IsCompact L) (hl : L ⊆ D)
    (hf : ∀ p ∈ D, ContDiffAt ℝ ∞ f p) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ EqOn F f L := by
  obtain ⟨C,hC,he,hc⟩ := exists_compact_between hL hD hl
  obtain ⟨χ,hχ,_,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hL.isClosed he
  have hb : HasCompactSupport χ := hC.closure_of_subset (by rw [hs]; exact interior_subset)
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr fun x => ?_,hb.smul_right,?_⟩
  · by_cases hx : x ∈ D
    · exact hχ.contDiffAt.smul (hf _ hx)
    have ht : x ∉ C := fun hx => ‹x ∉ D› (hc hx)
    refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds ht] with y hy
    have he : y ∉ support χ := by rw [hs]; exact fun h => hy (interior_subset h)
    simp [notMem_support.mp he]
  intro x hx
  simp [(h1 x).mp hx]

private theorem smooth_flow {F : E → E} (h : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∃ A : E × ℝ → E, ContDiff ℝ ∞ A ∧ (∀ p, A (p,0) = p) ∧
      ∀ p t, HasDerivAt (fun s => A (p,s)) (F (A (p,t))) t := by
  have hk (k : ℕ) := contDiff_infty.mp h (k+1)
  obtain ⟨A⟩ := flow_of_compact (hk 0) hc
  refine ⟨A.map,contDiff_infty.mpr fun k => ?_,A.zero,A.solve⟩
  obtain ⟨B⟩ := flow_of_compact (hk k) hc
  have he : A.map = B.map := by
    funext ⟨p,t⟩
    exact congrFun (global_unique (hk 0) (A.solve p) (B.solve p)
      ((A.zero p).trans (B.zero p).symm)) t
  rw [he]
  exact B.regular.of_le (by norm_cast; omega)

/-- A single interval works on an open neighborhood of the compact
parameter set. Smoothness and the differential equation hold throughout
that neighborhood, so one may differentiate the flow in any parameter. -/
theorem short_flow {f : E → E} {D : Set E} {X : P → E} {Ω K : Set P}
    (hD : IsOpen D) (hf : ∀ p ∈ D, ContDiffAt ℝ ∞ f p)
    (hΩ : IsOpen Ω) (hX : ∀ x ∈ Ω, ContDiffAt ℝ ∞ X x)
    (hi : ∀ x ∈ Ω, X x ∈ D) (hk : IsCompact K) (hK : K ⊆ Ω) :
    ∃ G : ℝ × P → E, ∃ U : Set P, ∃ ε : ℝ, IsOpen U ∧ K ⊆ U ∧ U ⊆ Ω ∧ 0 < ε ∧
      (∀ x, G (0,x) = X x) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U, G (t,x) ∈ D ∧ ContDiffAt ℝ ∞ G (t,x) ∧
        HasDerivAt (fun s => G (s,x)) (f (G (t,x))) t := by
  have hL : IsCompact (X '' K) := hk.image_of_continuousOn
    (fun _ hx => (hX _ (hK hx)).continuousAt.continuousWithinAt)
  obtain ⟨L,hl,hx,hsub⟩ := exists_compact_between hL hD
    (by rintro _ ⟨x,hx,rfl⟩; exact hi _ (hK hx))
  obtain ⟨F,hF,hc,he⟩ := extend_field hD hl hsub hf
  obtain ⟨A,hA,h0,h⟩ := smooth_flow hF hc
  let G := fun q : ℝ × P => A (X q.2,q.1)
  let V := (univ ×ˢ Ω : Set (ℝ × P)) ∩ G ⁻¹' interior L
  have hG (q : ℝ × P) (hq : q.2 ∈ Ω) : ContDiffAt ℝ ∞ G q :=
    hA.contDiffAt.comp q (((hX _ hq).comp q contDiffAt_snd).prodMk contDiffAt_fst)
  have ho : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => inter_mem
      ((isOpen_univ.prod hΩ).mem_nhds hq.1)
      ((hG q hq.1.2).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq.2))
  have hv : ({0} : Set ℝ) ×ˢ K ⊆ V := by
    rintro ⟨t,x⟩ ⟨ht,hy⟩
    change t = 0 at ht
    subst t
    exact ⟨⟨mem_univ _,hK hy⟩,show A (X x,0) ∈ interior L by
      rw [h0]; exact hx (mem_image_of_mem _ hy)⟩
  obtain ⟨I,U,hI,hU,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hk ho hv
  obtain ⟨ε,hε,hι⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (h₁ rfl))
  refine ⟨G,U,ε,hU,h₂,fun x hx => (show (0,x) ∈ V from h₃ ⟨h₁ rfl,hx⟩).1.2,
    hε,fun x => h0 _,fun t ht x hy => ?_⟩
  have ht' : t ∈ I := hι (by rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt])
  have hh : (t,x) ∈ V := h₃ ⟨ht',hy⟩
  have hj : G (t,x) ∈ L := interior_subset hh.2
  exact ⟨hsub hj,hG _ hh.1.2,(h (X x) t).congr_deriv (he hj)⟩

end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
