module

public import NullPenrose.ShearedComplete.CutWeighted

/-!
# Recovering a regular representative of an extremizing Maxwell current

The representative is defined globally, with a fixed angular cutoff
away from the origin. Restricting to the unit sky recovers the original
tangent covector exactly.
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


namespace Radiation

open D2.Extension

def belt (x : V3) := Real.smoothTransition (4 * radius x - 3)

lemma belt_smooth : ContDiff ℝ 2 belt :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (radius_smooth.of_le (by norm_num))).sub contDiff_const)

def physical (A : Radiation) : Radiation where
  electric := A.electric
  magnetic := A.magnetic
  star z := belt z.2 • tproj (normal z.2) (A.star (z.1,normal z.2))

lemma physical_star (A : Radiation) (s : ℝ) {x : V3} (hx : x ∈ S2) :
    A.physical.star (s,x) = tproj x (A.star (s,x)) := by
  change belt x • _ = _
  rw [belt,show radius x = 1 from hx,Real.smoothTransition.one_of_one_le (by norm_num),
    normal_eq hx,one_smul]

variable {A : Radiation} {S : D3Smooth} {θ : Voltage} {a : ℝ}

lemma physical_smooth (hs : ContDiff ℝ 2 A.star) : ContDiff ℝ 2 A.physical.star := by
  have hn : ContDiff ℝ 2 (fun z : Base => normal z.2) :=
    (normal_smooth.of_le (by norm_num)).comp contDiff_snd
  exact (belt_smooth.comp contDiff_snd).smul
    (contDiff_tproj hn (hs.comp (contDiff_fst.prodMk hn)))

open Cut

lemma tame_near (h : Cut.Profile A S θ a) (hs : ContDiff ℝ 2 A.star)
    {K : Set V3} (hK : IsCompact K) :
    Tame (K ∩ {x | 2/3 ≤ radius x}) A.physical.weighted := by
  have hc := hK.inter_right (isClosed_le (continuous_const (y := (2:ℝ)/3))
    radius_smooth.continuous)
  have hb := Tame.static hc (g := belt) (fun _ _ => belt_smooth.contDiffAt)
  have hn := Tame.static hc (g := normal) (fun _ _ =>
    (normal_smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).contDiffAt)
  have hm := (tame_model h hs).compose hn (fun _ _ x hx =>
    normal_mem ((by norm_num : (1:ℝ)/2 ≤ 2/3).trans hx.2))
  refine (hb.smul hm).congr ?_
  intro s hu x hx
  have hh : 1/2 < radius x := lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 2/3) hx.2
  filter_upwards [radius_smooth.continuous.continuousAt.eventually (Ioi_mem_nhds hh)]
    with y hy
  simp only [Function.comp_apply,weighted_eq h (normal_mem (le_of_lt hy)) hu,weighted,physical]
  exact smul_comm _ _ _


lemma tame_away (A : Radiation) :
    Tame {x : V3 | radius x < 2/3} A.physical.weighted := by
  have hz : Tame {x : V3 | radius x < 2/3} (fun _ _ => (0:V3)) := by
    refine ⟨fun _ _ _ _ => contDiffAt_const,1,le_rfl,fun _ _ _ _ => ?_⟩
    apply JetBound.of_apply zero_le_one
    · simp
    · simp
    intros
    simp
  refine hz.congr ?_
  intro s _ x hx
  change radius x < 2/3 at hx
  filter_upwards [radius_smooth.continuous.continuousAt.eventually (Iio_mem_nhds hx)]
    with y hy
  have hh : radius y < 2/3 := hy
  simp [weighted,physical,belt,Real.smoothTransition.zero_of_nonpos
    (show 4 * radius y - 3 ≤ 0 by linarith)]

theorem physical_regular (h : Cut.Profile A S θ a) (hs : ContDiff ℝ 2 A.star) :
    A.physical.Regular := by
  refine ⟨physical_smooth hs, (contDiff_const.add contDiff_fst).smul (physical_smooth hs),?_⟩
  intro K hK
  obtain ⟨C,hc,hC⟩ := (tame_near h hs hK).bounded
  obtain ⟨D,_,hD⟩ := (tame_away A).bounded
  refine ⟨max C D,hc.trans (le_max_left _ _),fun s hu x hx => ?_⟩
  rcases lt_or_ge (radius x) (2/3) with hh|hh
  · exact (hD s hu x hh).mono (le_max_right _ _)
  exact (hC s hu x ⟨hx,hh⟩).mono (le_max_left _ _)

end Radiation

end RN


end

end NullPenrose.ShearedFit
