module

public import NullPenrose.ShearedComplete.AtomData

/-!
# Local smooth representatives away from the cut set
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Atom


lemma local_extension {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {n : ℕ} (h : ContDiffAt ℝ n f x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨b,hb,-,hc,-,hx⟩ := exists_contDiff_tsupport_subset
    (n := n) (s := {y | ContDiffAt ℝ n f y}) (h.eventually (by simp))
  have hc' : ContDiff ℝ n b := hc
  let χ (y : E) := Real.smoothTransition (2*b y)
  have hχ : ContDiff ℝ n χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hc')
  refine ⟨fun y => χ y • f y,contDiff_iff_contDiffAt.mpr fun y => ?_,?_⟩
  · by_cases hy : y ∈ tsupport b
    · exact hχ.contDiffAt.smul (hb hy)
    refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    have he : χ z = 0 := by simp [χ,hz]
    simp only [he,zero_smul]
  · filter_upwards [hc'.continuous.continuousAt.eventually
      (Ioi_mem_nhds (show (1:ℝ)/2 < b x by rw [hx]; norm_num))] with z hz
    have he : χ z = 1 :=
      Real.smoothTransition.one_of_one_le (by have : 1/2 < b z := hz; linarith)
    rw [he,one_smul]

structure Germ (R : Raw) (P : D2.Piece) (z : Base) : Prop where
  frame : R.E =ᶠ[𝓝 z] P.E
  connection : R.W =ᶠ[𝓝 z] P.W
  energy : R.e =ᶠ[𝓝 z] P.e
  current : R.Jm =ᶠ[𝓝 z] P.Jm

lemma Sheet.germ (S : Sheet) {z : Base} (hx : z.2 ∈ S2) (ho : S.off z) :
    ∃ P, Germ S.toRaw P z := by
  obtain ⟨hE,hW,he,hJ⟩ := S.regular z hx ho
  obtain ⟨E,hE,hE'⟩ := local_extension (n := 3) hE
  obtain ⟨W,hW,hW'⟩ := local_extension (n := 1) hW
  obtain ⟨e,he,he'⟩ := local_extension (n := 0) he
  obtain ⟨J,hJ,hJ'⟩ := local_extension (n := 0) hJ
  exact ⟨⟨E,W,J,e,hE,hW,hJ.continuous,he.continuous⟩,hE',hW',he',hJ'⟩


namespace Germ

variable {R : Raw} {P : D2.Piece} {z : Base} {s : ℝ} {ω : Angle}

lemma near (h : Germ R P z) : ∀ᶠ y in 𝓝 z, Germ R P y := by
  filter_upwards [eventually_eventually_nhds.mpr h.frame,
    eventually_eventually_nhds.mpr h.connection,eventually_eventually_nhds.mpr h.energy,
    eventually_eventually_nhds.mpr h.current] with y hy hv he hj using ⟨hy,hv,he,hj⟩

lemma radial_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Base → E}
    (h : f =ᶠ[𝓝 z] g) : radial f =ᶠ[𝓝 z] radial g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [radial,hy]

lemma jet_eq {f g : Base → Endo} (h : f =ᶠ[𝓝 (s,sky ω)] g) :
    angularJet f ω s = angularJet g ω s := by
  have he : (fun x => tangentPart x (f (s,x))) =ᶠ[𝓝 (sky ω)]
      fun x => tangentPart x (g (s,x)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually h] with x hx
    exact congrArg (tangentPart x) hx
  funext i
  exact congrArg (fun D : V3 →L[ℝ] Endo => block (axes ω) (D (axes ω i))) he.fderiv_eq


variable (h : Germ R P (s,sky ω))
include h

lemma M : R.M ω s = P.M ω s := by
  change block _ (R.E (s,sky ω)) = block _ (P.E (s,sky ω))
  rw [h.frame.eq_of_nhds]

lemma V : R.V ω s = P.V ω s := by
  change block _ (radial R.E (s,sky ω)) = block _ (radial P.E (s,sky ω))
  rw [(radial_eq h.frame).eq_of_nhds]

lemma N : R.N ω s = P.N ω s := by
  change block _ (radial (radial R.E) (s,sky ω)) =
    block _ (radial (radial P.E) (s,sky ω))
  rw [(radial_eq (radial_eq h.frame)).eq_of_nhds]

lemma D : R.D ω s = P.D ω s := jet_eq h.frame

lemma v : R.v ω s = P.v ω s := by
  rw [Raw.v,D2.Piece.v,h.connection.eq_of_nhds]

lemma flux : R.flux ω s = P.flux ω s := by
  rw [Raw.flux,h.M,h.v,h.D]
  rfl

lemma law (hp : 0 < (R.M ω s).det) :
    R.Law ω s ↔ P.Constraint ω s ∧ P.MomentumLaw ω s := by
  have hH : R.H ω s = P.H ω s := jet_eq (radial_eq h.frame)
  have hJ : R.J ω s = P.J ω s := by rw [Raw.J,D2.Piece.J,h.current.eq_of_nhds]
  rw [h.M] at hp
  have hh : R.A ω s = P.A ω s := by rw [Raw.A,h.M,h.V]; rfl
  have hj : R.focus ω s = P.j ω s := by rw [Raw.focus,h.M,h.N]; rfl
  have hd : R.DA ω s = P.DA ω s := by rw [Raw.DA,h.M,h.V,h.D,hH]; rfl
  have he := h.energy.eq_of_nhds
  have hW := (radial_eq h.connection).eq_of_nhds
  constructor
  · rintro ⟨ha,hb,hc,hf,hg⟩
    rw [hh] at ha
    rw [hj] at hb
    rw [he] at hc
    rw [h.M,hJ,hj,he] at hf
    rw [hW,h.M,hh,h.D,hd,h.v,hJ] at hg
    exact ⟨⟨hp,ha,hb,hc,hf⟩,hg⟩
  rintro ⟨⟨_,ha,hb,hc,hf⟩,hg⟩
  constructor
  · rw [hh]; exact ha
  · rw [hj]; exact hb
  · rw [he]; exact hc
  · rw [h.M,hJ,hj,he]; exact hf
  · rw [hW,h.M,hh,h.D,hd,h.v,hJ]; exact hg

end Germ

end Atom

end RN


end

end NullPenrose.ShearedFit
