module

public import NullPenrose.Restart.CornerRobust

/-!
# Smooth hyperbolic continuation of local characteristic data
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The equations need be defined only on an open domain of positions and
field values. In particular the inverse metric need not extend through a
degenerate matrix. -/
structure Formula (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  domain : Set (Slice × F)
  isOpen : IsOpen domain
  metric : Slice × F → Symbol
  source : Slice × F × (Slot → F) → F
  smooth : ∀ z ∈ domain, ContDiffAt ℝ ∞ metric z
  smoothSource : ∀ z : Slice × F × (Slot → F), (z.1,z.2.1) ∈ domain →
    ContDiffAt ℝ ∞ source z
  symmetric : ∀ z ∈ domain, ∀ i j, metric z i j = metric z j i

def axes : Set Slice := {p | p.1 = 0 ∨ p.2.1 = 0}

def Principal.Global (P : Principal F) (L : ℝ) : Prop :=
  ∀ z, Robust L (P.metric z) ∧ ∀ i j, P.metric z i j = P.metric z j i

namespace Formula

variable (P : Formula F)

def op (f : Slice → F) (p : Slice) :=
  contract (P.metric (p,f p)) (second f p) - P.source (p,f p,first f p)

def Initial (f : Slice → F) (Z : Set Slice) : Prop :=
  ∀ p ∈ Z, p ∈ axes → (p,f p) ∈ P.domain ∧ Canonical (P.metric (p,f p)) ∧ P.op f p = 0

def active (L : ℝ) (Z : Set Slice) :=
  {z | z ∈ P.domain ∧ (z : Slice × F).1 ∈ Z ∧ Robust L (P.metric z)}

theorem active_open (L : ℝ) {Z : Set Slice} (ho : IsOpen Z) : IsOpen (P.active L Z) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact inter_mem (P.isOpen.mem_nhds hz.1) (inter_mem
    (continuous_fst.continuousAt (ho.mem_nhds hz.2.1))
    ((P.smooth z hz.1).continuousAt ((robust_open L).mem_nhds hz.2.2)))

structure Transition (L : ℝ) (Z : Set Slice) (χ : Slice × F → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  bounded : ∀ z, χ z ∈ Icc 0 1
  supported : tsupport χ ⊆ P.active L Z

variable {P} {Z K : Set Slice} {f : Slice → F} {L : ℝ} {χ : Slice × F → ℝ}

theorem transition [FiniteDimensional ℝ F] (hL : 0 < L) (hf : ContDiff ℝ ∞ f)
    (ho : IsOpen Z) (h : P.Initial f Z) (hk : IsCompact K) (ha : K ⊆ Z ∩ axes) :
    ∃ χ, P.Transition L Z χ ∧ ∀ p ∈ K, ∀ᶠ z in 𝓝 (p,f p), χ z = 1 := by
  have hc := hk.image (graph_smooth hf).continuous
  have he : Reduction.graph f '' K ⊆ P.active L Z := by
    rintro _ ⟨p,hp,rfl⟩
    have hm := h p (ha hp).1 (ha hp).2
    exact ⟨hm.1,(ha hp).1,hm.2.1.robust hL⟩
  obtain ⟨S,hS,h₁,h₂⟩ := exists_compact_between hc (P.active_open L ho) he
  obtain ⟨T,hT,h₃,h₄⟩ := exists_compact_between hS (P.active_open L ho) h₂
  obtain ⟨χ,hχ,hb,hs,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hS.isClosed h₃
  refine ⟨χ,⟨hχ,fun z => hb ⟨z,rfl⟩,?_⟩,?_⟩
  · unfold tsupport
    rw [hs]
    exact (closure_minimal interior_subset hT.isClosed).trans h₄
  · intro p hp
    have hi : (p,f p) ∈ interior S := h₁ ⟨p,hp,rfl⟩
    exact (isOpen_interior.eventually_mem hi).mono fun z hz => (hone z).mp (interior_subset hz)

def continuedMetric (P : Formula F) (χ : Slice × F → ℝ) (z : Slice × F) :=
  interpolate (χ z) (P.metric z)

/-- Outside the original chart use the background field itself to prescribe
the source of the product equation. This preserves the two initial equations
through the interpolation region. -/
def continuedSource (P : Formula F) (f : Slice → F) (χ : Slice × F → ℝ)
    (z : Slice × F × (Slot → F)) :=
  χ (z.1,z.2.1) • P.source z + (1 - χ (z.1,z.2.1)) • contract product (second f z.1)

theorem Transition.metric_smooth (h : P.Transition L Z χ) :
    ContDiff ℝ ∞ (P.continuedMetric χ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases he : z ∈ tsupport χ
  · have hm := P.smooth z (h.supported he).1
    have hh := h.smooth
    unfold continuedMetric interpolate
    fun_prop
  apply (contDiffAt_const (c := product)).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds he] with y hy
  exact (congrArg (fun t => interpolate t (P.metric y))
    (notMem_support.mp (fun hx => hy (subset_closure hx)))).trans (interpolate_zero _)

theorem Transition.source_smooth (h : P.Transition L Z χ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (P.continuedSource f χ) := by
  have hq : ContDiff ℝ ∞ (fun z : Slice × F × (Slot → F) => contract product (second f z.1)) := by
    have hb (i j : Slot) := smooth_second hf i j
    unfold contract
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      contDiff_const.fun_smul ((hb i j).comp contDiff_fst)
  rw [contDiff_iff_contDiffAt]
  intro z
  have hs : ContDiff ℝ ∞ (fun z : Slice × F × (Slot → F) => (z.1,z.2.1)) := by fun_prop
  have ht := h.smooth.comp hs
  by_cases he : (z.1,z.2.1) ∈ tsupport χ
  · have hm := P.smoothSource z (h.supported he).1
    exact (ht.contDiffAt.smul hm).add ((contDiffAt_const.sub ht.contDiffAt).smul hq.contDiffAt)
  apply hq.contDiffAt.congr_of_eventuallyEq
  have hn : (tsupport χ)ᶜ ∈ 𝓝 (z.1,z.2.1) := (isClosed_tsupport χ).isOpen_compl.mem_nhds he
  filter_upwards [hs.continuous.continuousAt hn] with y hy
  have hz : χ (y.1,y.2.1) = 0 := notMem_support.mp fun hy' => hy (subset_closure hy')
  simp only [continuedSource,hz,zero_smul,sub_zero,one_smul,zero_add]

def continuation (hf : ContDiff ℝ ∞ f) (h : P.Transition L Z χ) : Principal F where
  metric := P.continuedMetric χ
  source := P.continuedSource f χ
  metric_smooth := h.metric_smooth
  source_smooth := h.source_smooth hf

theorem universal (hf : ContDiff ℝ ∞ f) (ht : P.Transition L Z χ) (hL : 0 < L) :
    (continuation hf ht).Global L := by
  intro z
  change Robust L (interpolate (χ z) (P.metric z)) ∧
    ∀ i j, interpolate (χ z) (P.metric z) i j = interpolate (χ z) (P.metric z) j i
  by_cases hz : χ z = 0
  · rw [hz,interpolate_zero]
    exact ⟨product_canonical.robust hL,product_canonical.symmetric⟩
  have ha := ht.supported (show z ∈ tsupport χ from subset_closure hz)
  exact ⟨ha.2.2.blended hL (ht.bounded z),interpolated_symmetry (P.symmetric z ha.1) _⟩

theorem initial_continued (hf : ContDiff ℝ ∞ f) (ht : P.Transition L Z χ)
    (h : P.Initial f Z) (p : Slice) (hp : p ∈ axes) :
    Canonical ((continuation hf ht).metric (p,f p)) ∧ (continuation hf ht).op f p = 0 := by
  have he : (continuation hf ht).op f p = χ (p,f p) • P.op f p := by
    dsimp only [continuation,Principal.op,continuedMetric,continuedSource,op]
    rw [contract_interpolate,add_sub_add_right_eq_sub, smul_sub]
  rw [he]
  change Canonical (interpolate (χ (p,f p)) (P.metric (p,f p))) ∧ _
  by_cases hz : χ (p,f p) = 0
  · rw [hz,interpolate_zero,zero_smul]
    exact ⟨product_canonical,rfl⟩
  have hs := ht.supported (show (p,f p) ∈ tsupport χ from subset_closure hz)
  have hh := h p hs.2.1 hp
  exact ⟨hh.2.1.blended (ht.bounded _),by rw [hh.2.2,smul_zero]⟩

theorem continuation_eq (hf : ContDiff ℝ ∞ f) (ht : P.Transition L Z χ)
    {p : Slice} {u : Slice → F} (hχ : χ (p,u p) = 1) :
    (p,u p) ∈ P.domain ∧ (continuation hf ht).op u p = P.op u p := by
  have hz : χ (p,u p) ≠ 0 := hχ.trans_ne one_ne_zero
  refine ⟨(ht.supported (show (p,u p) ∈ tsupport χ from subset_closure hz)).1,?_⟩
  simp [continuation, Principal.op, continuedMetric,continuedSource,
    hχ,interpolate_one,op]

end Formula

end Chart

end

end NullPenrose.Characteristic.Goursat
