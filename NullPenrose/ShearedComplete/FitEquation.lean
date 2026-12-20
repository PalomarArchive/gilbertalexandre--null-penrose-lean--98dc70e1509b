module

public import NullPenrose.ShearedComplete.FitSource
public import NullPenrose.ShearedComplete.ExteriorDelay
public import NullPenrose.ShearedComplete.RNFitData

/-!
# Differentiating the two normalized moment equations on the sky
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


namespace AngularRegularity

open NullPenrose.Potential.Schauder NullPenrose.SphereGreenOperator


variable {θ : Voltage} {a y ρ z : ℝ} {n : ℕ∞}

lemma dist_smooth (h : ρ < 1 / peak θ) (hz : z ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ n (dist θ).uncurry (ρ,z) := by
  refine ContDiffAt.div ?_ ((Exterior.speed_smooth h hz).pow 3)
    (pow_ne_zero _ (speed_pos h hz).ne')
  unfold factor
  fun_prop

lemma length_smooth (h : ρ < 1 / peak θ) :
    ContDiffAt ℝ n (length θ) ρ := by
  have hf : ContDiffOn ℝ n (dist θ).uncurry (Iio (1 / peak θ) ×ˢ Icc (0:ℝ) 1) :=
    fun _ hp => (dist_smooth hp.1 hp.2).contDiffWithinAt
  unfold length
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (ContDiffOn.parametric_integral (n := n) (μ := MeasureTheory.volume)
    isOpen_Iio isCompact_Icc Ioc_subset_Icc_self hf measure_Ioc_lt_top.ne).contDiffAt
    (Iio_mem_nhds h)

lemma L_smooth (h : Sub θ a y) : ContDiffAt ℝ n (Lker θ a) y :=
  ((length_smooth h.ratio_lt).comp y
    (contDiffAt_id.div contDiffAt_const (pow_ne_zero _ h.ha.ne'))).div contDiffAt_const h.ha.ne'

variable (Z : Test θ)

def divF : SF :=
  ⟨fun x => divA Z.b (pt x),(continuous_divA (Z.hb.of_le (by norm_num))).comp continuous_pt⟩

def curlF : SF :=
  ⟨fun x => curlA Z.b (pt x),(continuous_curlA (Z.hb.of_le (by norm_num))).comp continuous_pt⟩

lemma angular_source : Source Z (divF Z) (curlF Z) :=
  ⟨fun _ => divS_eq_divA .., fun _ => curlS_eq_curlA ..⟩


structure Equations (ζ : ℂ) (u : V3 → ℝ) (F G : Arg → ℝ) : Prop where
  divergence : ∀ ω : Angle, Lker θ Z.a (Z.y (sky ω)) *
    (divS Z.b ω.1 ω.2 / 2 + u (sky ω) - c θ Z.a (Z.y (sky ω)) +
      F (sky ω,Z.b (sky ω))) = ζ.re
  curl : ∀ ω : Angle, Lker θ Z.a (Z.y (sky ω)) *
    (curlS Z.b ω.1 ω.2 / 2 + G (sky ω,Z.b (sky ω))) = ζ.im

def Coefficients (n : ℕ) (u : V3 → ℝ) (F G : Arg → ℝ) : Prop :=
  ∀ x ∈ S2, ContDiffAt ℝ n u x ∧ ContDiffAt ℝ n F (x,Z.b x) ∧
    ContDiffAt ℝ n G (x,Z.b x)

variable {Z} {ζ : ℂ} {u : V3 → ℝ} {F G : Arg → ℝ} {k : ℕ} {p : Arg}

lemma c_impact (h : Sub θ a (impact p)) :
    ContDiffAt ℝ k (fun q : Arg => c θ a (impact q)) p := by
  have he : ContDiffAt ℝ k (c θ a) (impact p) := by
    simpa using Exterior.c_smooth (n := k) h
  exact he.comp p (f := impact) (g := c θ a)
    ((contDiff_dot contDiff_snd contDiff_snd).contDiffAt)

lemma L_impact (h : Sub θ a (impact p)) :
    ContDiffAt ℝ k (fun q : Arg => Lker θ a (impact q)) p := by
  have he : ContDiffAt ℝ k (Lker θ a) (impact p) := by
    simpa using L_smooth (n := k) h
  exact he.comp p (f := impact) (g := Lker θ a)
    ((contDiff_dot contDiff_snd contDiff_snd).contDiffAt)


lemma Equations.formulas (e : Equations Z ζ u F G) (r : Coefficients Z k u F G) :
    Formula k Z (divF Z) ∧ Formula k Z (curlF Z) := by
  have hs (x : V3) (hx : x ∈ S2) : Sub θ Z.a (impact (x,Z.b x)) := Z.sub_at hx
  constructor
  · refine Formula.local_eq
      (Φ := fun p => 2*(ζ.re / Lker θ Z.a (impact p) - u p.1 +
        c θ Z.a (impact p) - F p)) (fun x hx => ?_) (fun y => ?_)
    · obtain ⟨hu,hF,-⟩ := r x hx
      exact contDiffAt_const.mul ((((contDiffAt_const.div
        (L_impact (hs x hx)) (hs x hx).L_pos.ne').sub
        (hu.comp _ contDiffAt_fst)).add (c_impact (hs x hx))).sub hF)
    obtain ⟨a,b,he⟩ := exists_nVec_eq (pt_dot_self y)
    change divA Z.b (pt y) = _
    rw [← he,← divS_eq_divA]
    let ω : Angle := (a,b)
    change divS Z.b ω.1 ω.2 = 2*(ζ.re / Lker θ Z.a (Z.y (sky ω)) - u (sky ω) +
      c θ Z.a (Z.y (sky ω)) - F (sky ω,Z.b (sky ω)))
    rw [← e.divergence]
    field_simp [(Z.domain ω).L_pos.ne']
    ring
  refine Formula.local_eq (Φ := fun p => 2*(ζ.im / Lker θ Z.a (impact p) - G p))
    (fun x hx => ?_) (fun y => ?_)
  · exact contDiffAt_const.mul ((contDiffAt_const.div
      (L_impact (hs x hx)) (hs x hx).L_pos.ne').sub (r x hx).2.2)
  obtain ⟨a,b,he⟩ := exists_nVec_eq (pt_dot_self y)
  change curlA Z.b (pt y) = _
  rw [← he,← curlS_eq_curlA]
  let ω : Angle := (a,b)
  change curlS Z.b ω.1 ω.2 = 2*(ζ.im / Lker θ Z.a (Z.y (sky ω)) - G (sky ω,Z.b (sky ω)))
  rw [← e.curl]
  field_simp [(Z.domain ω).L_pos.ne']
  ring

end AngularRegularity

end RN


end

end NullPenrose.ShearedFit
