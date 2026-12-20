module

public import NullPenrose.ShearedComplete.HodgeSchauder
public import NullPenrose.Uniformization.SchauderHalf

/-!
# Higher order half-Hölder regularity on the sphere
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential

namespace RN


namespace AngularRegularity

open NullPenrose.Potential.Schauder NullPenrose.SphereGreenOperator

abbrev Region := {x : Fit.E3 | x ≠ 0}

/-- Frechet jets measured on the actual unit sphere, using all ambient
directions. Half order is retained also at the highest derivative. -/
def Half {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (Fit.E3 → E) → Prop
  | 0,F => IsHolder (fun x : Sph => F x)
  | n+1,F => Half n F ∧ Half n (fderiv ℝ F)

structure Regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (F : Fit.E3 → E) : Prop where
  smooth : ContDiffOn ℝ n F Region
  jets : Half n F


variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F : Fit.E3 → E} {G : Fit.E3 → Y} {n : ℕ}

lemma Regular.reduce (h : Regular (n+1) F) : Regular n F :=
  ⟨h.smooth.of_le (by simp),(show Half n F ∧ Half n (fderiv ℝ F) from h.jets).1⟩

lemma Regular.derivative (h : Regular (n+1) F) : Regular n (fderiv ℝ F) := by
  have hd := h.smooth
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ne_zero] at hd
  exact ⟨hd.2.2,(show Half n F ∧ Half n (fderiv ℝ F) from h.jets).2⟩

lemma Regular.diff (h : Regular (n+1) F) {x : Fit.E3} (hx : x ∈ Region) :
    DifferentiableAt ℝ F x :=
  (h.smooth.contDiffAt (isOpen_ne_zero.mem_nhds hx)).differentiableAt (by simp)

lemma Regular.step (h : Regular n F) (hd : Regular n (fderiv ℝ F))
    (hf : ∀ x ∈ Region, DifferentiableAt ℝ F x) : Regular (n+1) F := by
  refine ⟨?_,show Half n F ∧ Half n (fderiv ℝ F) from ⟨h.jets,hd.jets⟩⟩
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ne_zero]
  exact ⟨fun x hx => (hf x hx).differentiableWithinAt,fun h => absurd h (by simp),hd.smooth⟩


lemma Regular.congr {H : Fit.E3 → E} (h : Regular n F)
    (he : ∀ x ∈ Region, F x = H x) : Regular n H := by
  induction n generalizing E with
  | zero =>
    have he' : (fun y : Sph => H y) = (fun y : Sph => F y) :=
      funext fun y => (he y (sph_ne_zero _)).symm
    refine ⟨h.smooth.congr (fun x hx => (he x hx).symm),?_⟩
    change IsHolder (fun y : Sph => H y)
    rw [he']
    exact h.jets
  | succ n ih =>
    have hf (x) (hx : x ∈ Region) : F =ᶠ[𝓝 x] H :=
      (isOpen_ne_zero.eventually_mem hx).mono he
    exact (ih h.reduce he).step
      (ih h.derivative fun x hx => (hf x hx).fderiv_eq)
      (fun x hx => (h.diff hx).congr_of_eventuallyEq (hf x hx).symm)

lemma Regular.of_smooth (hF : ContDiff ℝ (n+1:ℕ) F) : Regular n F := by
  induction n generalizing E with
  | zero =>
    have h1 : ContDiff ℝ 1 F := by simpa using hF
    exact ⟨(h1.of_le (by norm_num)).contDiffOn,
      isHolder_coe.comp_contDiff h1 (isCompact_closedBall 0 1)
        convex_closedBall_one sph_mem_closedBall⟩
  | succ n ih =>
    exact (ih (hF.of_le (by simp))).step
      (ih (hF.fderiv_right (by simp))) (fun _ _ => hF.differentiable (by simp) _)


lemma Regular.combine (h : Regular n F) (g : Regular n G)
    (L : E →L[ℝ] Z) (M : Y →L[ℝ] Z) :
    Regular n (fun x => L (F x) + M (G x)) := by
  induction n generalizing E Y Z with
  | zero =>
    have hf : IsHolder (fun x : Sph => F x) := h.jets
    have hg : IsHolder (fun x : Sph => G x) := g.jets
    exact ⟨(L.contDiff.comp_contDiffOn h.smooth).add (M.contDiff.comp_contDiffOn g.smooth),
      (hf.clm L).add (hg.clm M)⟩
  | succ n ih =>
    have hd (x) (hx : x ∈ Region) := (L.hasFDerivAt.comp x (h.diff hx).hasFDerivAt).add
      (M.hasFDerivAt.comp x (g.diff hx).hasFDerivAt)
    exact (ih h.reduce g.reduce L M).step
      ((ih h.derivative g.derivative ((ContinuousLinearMap.compL ℝ Fit.E3 E Z) L)
        ((ContinuousLinearMap.compL ℝ Fit.E3 Y Z) M)).congr
        (fun x hx => (hd x hx).fderiv.symm))
      (fun x hx => (hd x hx).differentiableAt)

lemma Regular.prodMk (h : Regular n F) (g : Regular n G) :
    Regular n (fun x => (F x,G x)) :=
  (h.combine g (ContinuousLinearMap.inl ℝ E Y) (ContinuousLinearMap.inr ℝ E Y)).congr
    (fun _ _ => by simp)


lemma Regular.compose [FiniteDimensional ℝ E] (h : Regular n F)
    {φ : E → Y} (hφ : ContDiff ℝ (n+1:ℕ) φ) : Regular n (φ ∘ F) := by
  induction n generalizing E Y with
  | zero =>
    have hf : IsHolder (fun x : Sph => F x) := h.jets
    obtain ⟨R,_,hR⟩ := hf.bounded
    have h1 : ContDiff ℝ 1 φ := by simpa using hφ
    exact ⟨(h1.of_le (by norm_num)).comp_contDiffOn h.smooth,
      hf.comp_contDiff h1 (isCompact_closedBall 0 R) (convex_closedBall _ _)
        (fun x => mem_closedBall_zero_iff.mpr (hR x))⟩
  | succ n ih =>
    have hd (x) (hx : x ∈ Region) := ((hφ.differentiable (by simp) _).hasFDerivAt.comp x
      (h.diff hx).hasFDerivAt)
    let Ψ (z : E × (Fit.E3 →L[ℝ] E)) := (fderiv ℝ φ z.1).comp z.2
    have he : ContDiff ℝ (n+1:ℕ) Ψ := ((hφ.fderiv_right (by simp)).comp contDiff_fst).clm_comp
      contDiff_snd
    exact (ih h.reduce (hφ.of_le (by simp))).step
      ((ih (h.reduce.prodMk h.derivative) he).congr fun x hx => (hd x hx).fderiv.symm)
      (fun x hx => (hd x hx).differentiableAt)


lemma Regular.add {H : Fit.E3 → E} (h : Regular n F) (g : Regular n H) :
    Regular n (fun x => F x + H x) :=
  h.combine g (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E)

lemma Regular.binary [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (h : Regular n F) (g : Regular n G) {φ : E × Y → Z}
    (hφ : ContDiff ℝ (n+1:ℕ) φ) :
    Regular n (fun x => φ (F x,G x)) := (h.prodMk g).compose hφ

lemma Regular.sum {ι : Type} {f : ι → Fit.E3 → E}
    (I : Finset ι) (h : ∀ i, Regular n (f i)) :
    Regular n (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Regular.of_smooth contDiff_const
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih


lemma Half.congr {H : Fit.E3 → E} (h : Half n F)
    (he : ∀ x : Sph, F =ᶠ[𝓝 (x:Fit.E3)] H) : Half n H := by
  induction n generalizing E with
  | zero =>
    change IsHolder (fun x : Sph => H x)
    rw [show (fun x : Sph => H x) = (fun x : Sph => F x) from
      funext (fun x => (he x).self_of_nhds.symm)]
    exact h
  | succ n ih =>
    rw [Half] at h ⊢
    exact ⟨ih h.1 he,ih h.2 (fun x => (he x).fderiv)⟩

lemma Regular.of_region (h : ContDiffOn ℝ (n+1:ℕ) F Region) : Regular n F := by
  let H (x : Fit.E3) := chiE x • F x
  have hh : ContDiff ℝ (n+1:ℕ) H := by
    apply contDiff_of_contDiffOn_ne
    · have hc : ContDiff ℝ (n+1:ℕ) chiE := by simpa using contDiff_chiE (k := n+1)
      exact hc.contDiffOn.smul h
    filter_upwards [chiE_eventually_zero] with y hy
    simp only [H,hy,zero_smul]
  refine ⟨h.of_le (by simp),(Regular.of_smooth hh).jets.congr fun x => ?_⟩
  filter_upwards [chiE_eventually_one x] with y hy
  simp only [H,hy,one_smul]

end AngularRegularity

end RN


end

end NullPenrose.ShearedFit
