module

public import NullPenrose.ShearedComplete.AtomContinuity

/-!
# Flux derivatives and continuous representatives of the constraints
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


namespace Piece

variable (R : D2.Piece)

def dw (ω : Angle) (s : ℝ) := project (axes ω) (radial R.W (s,sky ω))

def lhs (ω : Angle) (s : ℝ) :=
  L (R.H ω s) - P (R.V ω s) (R.v ω s) - P (R.M ω s) (dw R ω s)

def changeRate (ω : Angle) (s : ℝ) :=
  R.A ω s *ᵥ (L (R.D ω s) + P (R.M ω s) (R.v ω s)) - P (R.M ω s) (R.J ω s)

lemma lhs_c (i) : Continuous (fun z : Param => lhs R z.1 z.2 i) := by
  have hf := radial_C1 (R.frame.of_le (by norm_num))
  exact (((sky_L hf i).sub
    (P_scalar (V_c R) (sky_project R.connection.continuous) i)).sub
      (P_scalar (M_c R) (sky_project (radial_cont R.connection)) i))

lemma rate_c {z : Param} (hd : 0 < (R.M z.1 z.2).det) (i) :
    ContinuousAt (fun p : Param => changeRate R p.1 p.2 i) z := by
  have hc (j) := ((sky_L (R.frame.of_le (by norm_num)) j).add
    (P_scalar (M_c R) (sky_project R.connection.continuous) j)).continuousAt (x := z)
  simp only [changeRate,Pi.sub_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact (((A_c R hd i 0).mul (hc 0)).add
    ((A_c R hd i 1).mul (hc 1))).sub
      (P_scalar (M_c R) (sky_project R.current) i).continuousAt


lemma derivative (ω : Angle) (s : ℝ) (i : Fin 2) :
    HasDerivAt (fun t => R.flux ω t i) (lhs R ω s i) s := by
  have hd (j k l) : HasDerivAt (fun t => R.D ω t j k l) (R.H ω s j k l) s :=
    Angular.radial_angular (R.frame.of_le (by norm_num)) ω s j k l
  have hm := R.dM ω s
  have hv (i) : HasDerivAt (fun t => R.v ω t i) (dw R ω s i) s :=
    project_deriv R.connection ω s i
  fin_cases i
  · refine ((hd 0 1 1).sub (hd 1 1 0) |>.sub
      (((hm 1 1).mul (hv 0)).sub ((hm 1 0).mul (hv 1)))).congr_deriv ?_
    simp [lhs,L,P]
    ring
  · refine ((hd 1 0 0).sub (hd 0 0 1) |>.sub
      (((hm 0 0).mul (hv 1)).sub ((hm 0 1).mul (hv 0)))).congr_deriv ?_
    simp [lhs,L,P]
    ring

lemma balance {ω : Angle} {s : ℝ} (h : R.Constraint ω s)
    (hm : R.MomentumLaw ω s) : lhs R ω s = changeRate R ω s :=
  funext fun i => (derivative R ω s i).unique (R.flux_deriv ω h hm i)


lemma closure {p : Param} {U : Filter Param} [NeBot U] (hp : U ≤ 𝓝 p)
    (hd : 0 < (R.M p.1 p.2).det)
    (h : ∀ᶠ z in U, R.Constraint z.1 z.2 ∧ R.MomentumLaw z.1 z.2) :
    R.Constraint p.1 p.2 ∧ lhs R p.1 p.2 = changeRate R p.1 p.2 := by
  have hj := (j_c R hd).tendsto.mono_left hp
  have he := (R.energy.comp point_c).continuousAt.tendsto.mono_left hp
  constructor
  · refine ⟨hd,?_,?_,?_,?_⟩
    · exact tendsto_nhds_unique_of_eventuallyEq
        ((A_c R hd 1 0).tendsto.mono_left hp) ((A_c R hd 0 1).tendsto.mono_left hp)
        (h.mono fun _ hx => hx.1.parallel)
    · exact ge_of_tendsto hj (h.mono fun _ hx => hx.1.convergence)
    · exact ge_of_tendsto he (h.mono fun _ hx => hx.1.energy)
    exact le_of_tendsto_of_tendsto ((current_c R hd).tendsto.mono_left hp)
      ((hj.const_mul 4).mul he) (h.mono fun _ hx => hx.1.dominant)
  ext i
  exact tendsto_nhds_unique_of_eventuallyEq
    ((lhs_c R i).continuousAt.tendsto.mono_left hp) ((rate_c R hd i).tendsto.mono_left hp)
    (h.mono fun _ hx => congrFun (balance R hx.1 hx.2) i)

end Piece


namespace Sheet

variable (S : Sheet) {P : D2.Piece} {ω : Angle} {s : ℝ}

/-- At regular points both the cone bound and the differential momentum
law therefore follow from their almost-everywhere versions. -/
lemma pointwise (hg : Germ S.toRaw P (s,sky ω)) (ho : S.off (s,sky ω)) :
    P.Constraint ω s ∧ Piece.lhs P ω s = Piece.changeRate P ω s := by
  let A := {z : Param | S.off (point z) → S.toRaw.Law z.1 z.2}
  have hd : Dense A := Measure.dense_of_ae S.ae
  let z : Param := (ω,s)
  have hu : (𝓝[A] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd z)
  have h₀ : ∀ᶠ y in 𝓝 (point z), Germ S.toRaw P y ∧ S.off y :=
    hg.near.and (S.off_open.mem_nhds ho)
  have he := (point_c.tendsto z).eventually h₀
  refine Piece.closure P (p := z) (U := 𝓝[A] z) nhdsWithin_le_nhds
    (by change 0 < (P.M ω s).det; rw [← hg.M]; exact S.orientation ω s ho.1.le) ?_
  filter_upwards [self_mem_nhdsWithin,he.filter_mono (nhdsWithin_le_nhds (s := A))]
    with q hq hv
  exact (hv.1.law (S.orientation q.1 q.2 hv.2.1.le)).mp (hq hv.2)

end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
