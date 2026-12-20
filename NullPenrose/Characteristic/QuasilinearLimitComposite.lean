module

public import NullPenrose.Characteristic.QuasilinearLimitConsistency

/-!
# Spatial differentiation of the evolution law

A finite composition of jets is a smooth map of the point and finitely
many values of the spatial derivatives. The class is closed under spatial
differentiation, preserving the common regularity of the jets.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Limit

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : MatrixField F} {f : Point × F × V → F} {v : Point → V} {a b δ : ℝ}

variable {U W : Arrays F} {g : List Axis → Point → F}

def Composite (g : List Axis → Point → F) (φ : Point → F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → List Axis) (B : Point × (ι → F) → F),
    ContDiff ℝ ∞ B ∧ ∀ p, φ p = B (p,fun i => g (w i) p)

def slab (a b : ℝ) := Ioo a b ×ˢ (univ : Set Space)

def spatialD (a b : ℝ) (j : Axis) (u φ : Point → F) :=
  ∀ t ∈ Ioo a b, ∀ x : Space,
    HasDerivAt (fun r : ℝ => u (t,x + r • axis j)) (φ (t,x)) 0

def timeD (a b : ℝ) (u φ : Point → F) :=
  ∀ t ∈ Ioo a b, ∀ x : Space, HasDerivAt (fun r => u (r,x)) (φ (t,x)) t

theorem slab_open (a b : ℝ) : IsOpen (slab a b) := isOpen_Ioo.prod isOpen_univ

theorem field_composite (hc : Coefficients A f v) (g : List Axis → Point → F) :
    Composite g (field A f v g) := by
  let w : Option Axis → List Axis := fun i => i.toList
  let B : Point × (Option Axis → F) → F := fun y =>
    (∑ j, A j (y.1,y.2 none) (y.2 (some j))) + f (y.1,y.2 none,v y.1)
  refine ⟨Option Axis,inferInstance,w,B,?_,fun _ => rfl⟩
  have h₀ (i : Option Axis) : ContDiff ℝ ∞ (fun y : Point × (Option Axis → F) => y.2 i) :=
    contDiff_pi.mp (show ContDiff ℝ ∞ (Prod.snd : Point × (Option Axis → F) → _) from contDiff_snd) i
  exact (ContDiff.sum (s := Finset.univ) fun j _ =>
    ((hc.matrix j).comp (contDiff_fst.prodMk (h₀ none))).clm_apply (h₀ (some j))).add
    (hc.source.comp (contDiff_fst.prodMk ((h₀ none).prodMk (hc.forcing.comp contDiff_fst))))

variable {φ : Point → F}

theorem Composite.regular (h : Composite g φ) {m : ℕ}
    (hg : ∀ w, ContDiffOn ℝ m (g w) (slab a b)) :
    ContDiffOn ℝ m φ (slab a b) := by
  obtain ⟨ι,hι,w,B,hB,hφ⟩ := h
  rw [funext hφ]
  exact (hB.of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn
    (contDiffOn_id.prodMk (contDiffOn_pi.mpr fun i => hg (w i)))

theorem Composite.continuous (h : Composite g φ) (hg : ∀ w, ContinuousOn (g w) (slab a b)) :
    ContinuousOn φ (slab a b) := by
  obtain ⟨ι,hι,w,B,hB,hφ⟩ := h
  rw [funext hφ]
  exact hB.continuous.comp_continuousOn
    (continuousOn_id.prodMk (continuousOn_pi.mpr fun i => hg (w i)))

theorem Composite.derive (h : Composite g φ)
    (hg : ∀ w j, spatialD a b j (g w) (g (j::w))) (j : Axis) :
    ∃ ψ, Composite g ψ ∧ spatialD a b j φ ψ := by
  obtain ⟨ι,hι,w,B,hB,hφ⟩ := h
  let d : ι × Bool → List Axis := fun i => if i.2 then j::w i.1 else w i.1
  let M := fun y : Point × (ι × Bool → F) =>
    fderiv ℝ B (y.1,fun i => y.2 (i,false)) ((0,axis j),fun i => y.2 (i,true))
  let ψ := fun p => M (p,fun i => g (d i) p)
  refine ⟨ψ,⟨ι × Bool,inferInstance,d,M,?_,fun _ => rfl⟩,?_⟩
  · have hs (e : Bool) : ContDiff ℝ ∞
        (fun y : Point × (ι × Bool → F) => fun i : ι => y.2 (i,e)) :=
      contDiff_pi.mpr fun i => contDiff_pi.mp (show ContDiff ℝ ∞
        (Prod.snd : Point × (ι × Bool → F) → _) from contDiff_snd) (i,e)
    exact ((hB.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_fst.prodMk (hs false))).clm_apply (contDiff_const.prodMk (hs true))
  intro t ht x
  let r : ℝ → Point := fun s => (t,x + s • axis j)
  have hr : HasDerivAt r (0,axis j) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add x)
  have hd : HasDerivAt (fun s => fun i : ι => g (w i) (r s))
      (fun i => g (j::w i) (t,x)) 0 :=
    hasDerivAt_pi.mpr fun i => hg (w i) j _ ht x
  let z := fun s => (r s,fun i => g (w i) (r s))
  have he := ((hB.differentiable (by simp)) (z 0)).hasFDerivAt.comp_hasDerivAt 0 (hr.prodMk hd)
  rw [funext hφ]
  simpa [z,r,ψ,M,d,Function.comp_def] using he

end Limit

end NullPenrose.Characteristic.Quasilinear
