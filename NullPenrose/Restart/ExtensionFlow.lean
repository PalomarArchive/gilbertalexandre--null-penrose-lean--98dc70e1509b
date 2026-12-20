module

public import NullPenrose.Restart.ExtensionUnique

/-!
# Uniform smooth flow over a compact angular set
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Force E} {O I : Set ℝ} {D K : Set Plane}


variable [FiniteDimensional ℝ E]

theorem Smooth.local_solution (h : Smooth F O D) (ho : IsOpen O) (h₀ : 0 ∈ O)
    (hd : IsOpen D) (hk : IsCompact K) (hi : K ⊆ D) :
    ∃ (u : Base → E) (U : Set Plane) (b : ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ D ∧ 0 < b ∧
      (∀ x, u (0,x) = 0) ∧
      (∀ z ∈ Ioo (-b) b ×ˢ U, ContDiffAt ℝ ∞ u z) ∧
      ∀ x ∈ U, Along F x (Ioo (-b) b) (fun t => u (t,x)) := by
  let X := fun x : Plane => (((0:ℝ),x), (0 : E))
  have hX : ContDiff ℝ ∞ X :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hinit : ∀ x ∈ D, X x ∈ (O ×ˢ D) ×ˢ (univ : Set E) :=
    fun _ hx => ⟨⟨h₀,hx⟩,mem_univ _⟩
  obtain ⟨G,U,b,hu,hku,hud,hb,hzero,hg⟩ :=
    short_flow (f := autonomize F) ((ho.prod hd).prod isOpen_univ)
      (fun z hz => h.autonomous hz.1.1 hz.1.2) hd (fun _ _ => hX.contDiffAt) hinit hk hi
  refine ⟨fun z => (G z).2,U,b,hu,hku,hud,hb,fun x => congrArg Prod.snd (hzero x),
    fun z hz => (hg _ hz.1 _ hz.2).2.1.snd,?_⟩
  intro x hx t ht
  have he := time_eq (G := G) isPreconnected_Ioo (interval hb) (hzero x)
    (fun s hs => (hg s hs x hx).2.2) t ht
  have hv : HasDerivAt (fun r => (G (r,x)).2)
      (F (atPoint (G (t,x)).1.2 (G (t,x)).1.1) (G (t,x)).2) t :=
    (ContinuousLinearMap.snd ℝ Base E).hasFDerivAt.comp_hasDerivAt t (hg t ht x hx).2.2
  rwa [he] at hv

theorem Smooth.solution (h : Smooth F O D) (ho : IsOpen O) (h₀ : 0 ∈ O)
    (hd : IsOpen D) (hk : IsCompact K) (hi : K ⊆ D) :
    ∃ (u : Base → E) (b : ℝ), 0 < b ∧ ContDiff ℝ ∞ u ∧
      (∀ x ∈ K, u (0,x) = 0) ∧ ∀ x ∈ K, Along F x (Ioo (-b) b) (fun t => u (t,x)) := by
  obtain ⟨g,U,b,hu,hku,_,hb,hzero,hs,ha⟩ := h.local_solution ho h₀ hd hk hi
  let a := b/2
  have hp : 0 < a := half_pos hb
  have hl : a < b := half_lt_self hb
  have hc : Icc (-a) a ⊆ Ioo (-b) b := Icc_subset_Ioo (neg_lt_neg hl) hl
  obtain ⟨u,hsm,he⟩ := extend_near (isCompact_Icc.prod hk) (isOpen_Ioo.prod hu)
    (Set.prod_mono hc hku) (fun z hz => (hs z hz).contDiffWithinAt)
  refine ⟨u,a,hp,hsm,fun x hx =>
    (he (0,x) ⟨Ioo_subset_Icc_self (interval hp),hx⟩).self_of_nhds.trans (hzero x),?_⟩
  intro x hx t ht
  have hg := he (t,x) ⟨Ioo_subset_Icc_self ht,hx⟩
  have hc' := (clock_rate x t).continuousAt.tendsto.eventually hg
  dsimp only
  rw [hg.self_of_nhds]
  exact (ha x (hku hx) t (hc (Ioo_subset_Icc_self ht))).congr_of_eventuallyEq hc'

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
