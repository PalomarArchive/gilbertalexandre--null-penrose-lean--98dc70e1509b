module

public import NullPenrose.Restart.CornerChart

/-!
# The scalar principal tensor in null coordinates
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

abbrev Symbol := Slot → Slot → ℝ

def cross (A : Symbol) (i j : Slot) := A i j + A j i

def shift (A : Symbol) (i : Slot) : Plane := fun j => cross A i j.succ.succ

def block (A : Symbol) (i j : Fin 2) := A i.succ.succ j.succ.succ

def contract (A : Symbol) (H : Slot → Slot → F) :=
  ∑ i, ∑ j, A i j • H i j

theorem split (A : Symbol) (H : Slot → Slot → F) (hs : ∀ i j, H i j = H j i) :
    contract A H =
      A 1 1 • H 1 1 +
        (cross A 1 0 • H 1 0 + ∑ i, shift A 1 i • H i.succ.succ 1) +
        (A 0 0 • H 0 0 + (∑ i, shift A 0 i • H i.succ.succ 0) +
         ∑ i, ∑ j, block A i j • H i.succ.succ j.succ.succ) := by
  simp only [contract, Fin.sum_univ_four, Fin.sum_univ_two, block, shift, cross]
  norm_num
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3]
  simp only [add_smul]
  abel

theorem angular_expansion (f : Slice → F) (p : Slice) (w : Plane) :
    D (angular w) f p = ∑ i, w i • D (angular (planeAxis i)) f p := by
  have he : angular w = w 0 • angular (planeAxis 0) + w 1 • angular (planeAxis 1) := by
    ext i
    · simp [angular]
    · simp [angular]
    · fin_cases i <;> simp [angular,planeAxis]
  rw [Fin.sum_univ_two, D, he, map_add, map_smul, map_smul]
  rfl

def first (f : Slice → F) (p : Slice) (i : Slot) := D (axis i) f p

def second (f : Slice → F) (p : Slice) (i j : Slot) := D (axis i) (D (axis j) f) p

def extracted (z : Core Plane F) : Slot → F :=
  ![z.2.2.2.2,z.2.2.2.1,z.2.1 (planeAxis 0),z.2.1 (planeAxis 1)]

theorem extracted_smooth : ContDiff ℝ ∞ (extracted (F := F)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [extracted] <;> fun_prop

theorem extracted_eq (f : Slice → F) (p : Slice) : extracted (core f p) = first f p := by
  funext i
  fin_cases i <;> rfl

theorem angular_second {f : Slice → F} (hf : ContDiff ℝ ∞ f) (p : Slice) (i j : Fin 2) :
    (core f p).2.2.1 (planeAxis i) (planeAxis j) =
      second f p i.succ.succ j.succ.succ := by
  change tangent (tangent f) p (0,planeAxis i) (0,planeAxis j) = _
  rw [second_tangent hf,second,axisX,axisX]
  rfl

theorem smooth_second {f : Slice → F} (hf : ContDiff ℝ ∞ f) (i j : Slot) :
    ContDiff ℝ ∞ (fun p => second f p i j) := D_smooth (D_smooth hf _) _

/-- Quasilinear equations with one common inverse metric in their principal
part. No symmetry of the component array is needed for the algebraic split. -/
structure Principal (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  metric : Slice × F → Symbol
  source : Slice × F × (Slot → F) → F
  metric_smooth : ContDiff ℝ ∞ metric
  source_smooth : ContDiff ℝ ∞ source

namespace Principal

variable (P : Principal F)

def op (f : Slice → F) (p : Slice) :=
  contract (P.metric (p,f p)) (second f p) - P.source (p,f p,first f p)

def rest (z : Core Plane F) :=
  (∑ i, ∑ j, block (P.metric z.1) i j • z.2.2.1 (planeAxis i) (planeAxis j)) -
    P.source (z.1.1,z.1.2,extracted z)

theorem rest_smooth : ContDiff ℝ ∞ P.rest := by
  have hm := P.metric_smooth
  have hs := P.source_smooth
  have he := extracted_smooth (F := F)
  unfold rest block
  fun_prop

def reduced : Reduced Plane F where
  uu z := P.metric z 1 1
  vv z := P.metric z 0 0
  uv z := cross (P.metric z) 1 0
  xu z := shift (P.metric z) 1
  xv z := shift (P.metric z) 0
  rest := P.rest
  huu := by have := P.metric_smooth; fun_prop
  hvv := by have := P.metric_smooth; fun_prop
  huv := by have := P.metric_smooth; unfold cross; fun_prop
  hxu := by have := P.metric_smooth; unfold shift cross; fun_prop
  hxv := by have := P.metric_smooth; unfold shift cross; fun_prop
  hrest := P.rest_smooth

theorem op_eq {f : Slice → F} (hf : ContDiff ℝ ∞ f) : P.reduced.op f = P.op f := by
  funext p
  have h : ∀ i j, second f p i j = second f p j i :=
    fun i j => congrFun (D_comm hf (axis i) (axis j)) p
  have hm : (core f p).1 = (p,f p) := rfl
  simp only [Reduced.op,reduced,rest,hm,extracted_eq,angular_second hf,
    angular_expansion _ p (shift (P.metric (p,f p)) 1),
    angular_expansion _ p (shift (P.metric (p,f p)) 0),
    op,split _ _ h,Reduction.graph,second,axisX]
  rw [← add_sub_assoc,← add_sub_assoc]
  rfl

theorem op_smooth {f : Slice → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (P.op f) := by
  rw [← P.op_eq hf]
  exact P.reduced.op_smooth hf

end Principal

/-- The inverse metric of −2 du dv + q on a characteristic leg. -/
structure Canonical (A : Symbol) : Prop where
  symmetric : ∀ i j, A i j = A j i
  uu : A 1 1 = 0
  vv : A 0 0 = 0
  uv : cross A 1 0 = -2
  xu : shift A 1 = 0
  xv : shift A 0 = 0
  positive : ∀ w : Plane, w ≠ 0 → 0 < ∑ i, ∑ j, block A i j * w i * w j

theorem Principal.canonical_axes (P : Principal F) {f : Slice → F}
    (h : ∀ p : Slice, p.1 = 0 ∨ p.2.1 = 0 → Canonical (P.metric (p,f p))) :
    P.reduced.Axes f :=
  ⟨fun z => let h₁ := h (0,z) (.inl rfl); ⟨h₁.uu,h₁.uv,h₁.xu⟩,
   fun z => let h₂ := h (z.1,0,z.2) (.inr rfl); ⟨h₂.vv,h₂.uv,h₂.xv⟩⟩

end Chart

end

end NullPenrose.Characteristic.Goursat
