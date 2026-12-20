module

public import NullPenrose.ShearedComplete.RNBeamInt

/-!
# Primitives of the charged moments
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


lemma primitive_cont {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) :
    ContinuousOn (fun s => ∫ t in (0:ℝ)..s, f t) (Ici 0) := by
  intro s hs
  have hx : 0 ≤ s + 1 := by linarith [mem_Ici.mp hs]
  have hh : IntegrableOn f (uIcc 0 (s+1)) := by
    rw [uIcc_of_le hx,integrableOn_Icc_iff_integrableOn_Ioo]
    exact hi.mono_set (fun _ ht => ht.1)
  have hc := intervalIntegral.continuousOn_primitive_interval hh
  rw [uIcc_of_le hx] at hc
  refine (hc s ⟨hs,by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show s < s+1 by linarith))] with x h1 h2 using ⟨h1,h2⟩

lemma primitive_deriv {f : ℝ → ℝ} {s T : ℝ} (hs : 0 < s) (hn : s ≠ T)
    (hi : IntegrableOn f (Ioi 0))
    (hc : ∀ t, 0 < t → t ≠ T → ContinuousAt f t) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..x, f t) (f s) s := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc s hs hn)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    exact hi.mono_set (fun _ ht => ht.1)
  · have hm : ContinuousOn f (Ioi 0 ∩ {T}ᶜ) :=
      fun _ ht => (hc _ ht.1 ht.2).continuousWithinAt
    exact hm.stronglyMeasurableAtFilter (isOpen_Ioi.inter isClosed_singleton.isOpen_compl)
      s ⟨hs,hn⟩

namespace Beam

variable (N : Beam) {s : ℝ}

lemma Ξ_cont (hs : 0 < s) (hn : s ≠ N.T) (i : Fin 2) :
    ContinuousAt (fun t => N.Ξ t i) s := by
  rcases lt_or_gt_of_ne hn with h|h
  · refine ((N.insert_cont i).continuousAt (Ici_mem_nhds hs)).congr ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    simp only [Ξ,Beam.t,ite_eq_left (mem_Iio.mp ht)]
  · refine ((N.insert_tail_cont i).continuousAt (Ici_mem_nhds hs)).congr ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [N.Ξ_tail ht.le]

lemma IX_cont (i : Fin 2) : ContinuousOn (fun s => N.IX s i) (Ici 0) :=
  primitive_cont (N.srcX_int i)

lemma IY_cont (i : Fin 2) : ContinuousOn (fun s => N.IY s i) (Ici 0) :=
  primitive_cont (N.srcY_int i)

lemma Cy_cont (i : Fin 2) : ContinuousOn (fun s => N.Cy s i) (Ici 0) :=
  continuousOn_const.add ((primitive_cont (N.srcB_int i)).sub continuousOn_const)

lemma IX_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i : Fin 2) :
    HasDerivAt (fun t => N.IX t i) (N.srcX i s) s :=
  primitive_deriv hs (N.X.at_break_ne hn) (N.srcX_int i)
    (fun _ ht _ => (N.srcX_cont i).continuousAt (Ici_mem_nhds ht))


lemma IY_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i : Fin 2) :
    HasDerivAt (fun t => N.IY t i) (N.srcY i s) s := by
  refine primitive_deriv hs (N.X.at_break_ne hn) (N.srcY_int i) ?_
  intro t ht hnt
  exact ((N.h.K_cont.mul (N.M_cont 1 i)).continuousAt (Ici_mem_nhds ht)).add
    (((N.G_cont.mul N.l_cont).continuousAt (Ici_mem_nhds ht)).mul (N.Ξ_cont ht hnt i))

lemma Cy_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (i : Fin 2) :
    HasDerivAt (fun t => N.Cy t i) (N.srcB i s) s := by
  have hh : HasDerivAt (fun t => N.IB t i) (N.srcB i s) s := by
    refine primitive_deriv hs (N.X.at_break_ne hn) (N.srcB_int i) ?_
    intro t ht hnt
    exact (((((continuousOn_const (c := (2:ℝ))).mul N.Λ_cont).mul N.G_cont).mul
      (N.M_cont 1 i)).continuousAt (Ici_mem_nhds ht)).add
        ((N.G_cont.continuousAt (Ici_mem_nhds ht)).mul (N.Ξ_cont ht hnt i))
  exact (hh.sub_const _).const_add _

lemma IX_tends (i : Fin 2) : Tendsto (fun s => N.IX s i) atTop (𝓝 (N.TX i)) :=
  intervalIntegral_tendsto_integral_Ioi _ (N.srcX_int i) tendsto_id

lemma IY_tends (i : Fin 2) : Tendsto (fun s => N.IY s i) atTop (𝓝 (N.TY i)) :=
  intervalIntegral_tendsto_integral_Ioi _ (N.srcY_int i) tendsto_id

lemma Cy_tends (i : Fin 2) : Tendsto (fun s => N.Cy s i) atTop (𝓝 (N.Cylim i)) := by
  have hh : Tendsto (fun s => N.IB s i) atTop (𝓝 (N.TB i)) :=
    intervalIntegral_tendsto_integral_Ioi _ (N.srcB_int i) tendsto_id
  simpa [Cy] using ((hh.sub_const (N.TB i)).const_add (N.Cylim i))

end Beam

end RN


end

end NullPenrose.ShearedFit
