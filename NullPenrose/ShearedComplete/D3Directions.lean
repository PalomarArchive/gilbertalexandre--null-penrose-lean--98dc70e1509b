module

public import NullPenrose.ShearedComplete.D3Inequality
public import NullPenrose.ShearedComplete.ScreenMetric

/-!
# Change of sky coordinates and intrinsic angular limits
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


open NullPenrose.ShearedSkyTransport (divZS)

def direction (ω : Angle) : S2 := ⟨sky ω,nVec_dot_self _ _⟩

lemma tr_continuous : Continuous (fun p : V3 × Endo => Screen.tr p.1 p.2) :=
  (Screen.tr_smooth (k := 2) contDiff_fst contDiff_snd).continuous

lemma det_continuous : Continuous (fun p : V3 × Endo => Screen.det p.1 p.2) :=
  (Screen.det_smooth (k := 2) contDiff_fst contDiff_snd).continuous

lemma divergence_trace (F : V3 → V3) (ω : Angle) :
    divS F ω.1 ω.2 = Screen.tr (sky ω) (fderiv ℝ F (sky ω)) := by
  rw [sky,Screen.tr_eq (axes_frame ω)]
  rfl

lemma determinant_value (F : V3 → V3) (ω : Angle) :
    detS F ω.1 ω.2 = Screen.det (sky ω) (tangentPart (sky ω) (fderiv ℝ F (sky ω))) := by
  have he : Hframe F ω.1 ω.2 = block (axes ω) (fderiv ℝ F (sky ω)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← det_Hframe,he,sky,det_block (axes_frame ω)]

namespace Test

variable {θ : Voltage} (Z : Test θ) {ω : Angle} {w : ℕ → Angle}

def intrinsic (F : ℝ → V3 → V3) (x : S2) (s : ℝ) :=
  Screen.tr x.val (fderiv ℝ (F s) x.val)

lemma intrinsic_cont {F : ℝ → V3 → V3} (h : Regular (Maxwell.domain Z) F) :
    Continuous (intrinsic F).uncurry := by
  have hc := h.derivative.comp_continuous
    ((continuous_subtype_val.comp (continuous_fst (X := S2) (Y := ℝ))).prodMk continuous_snd)
    (by
      rintro ⟨⟨x,hx⟩,t⟩
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      exact ⟨(Z.domain (θ,φ)).lt,trivial⟩)
  exact tr_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk hc)


lemma intrinsic_sky (F : ℝ → V3 → V3) (t : ℝ) (ω : Angle) :
    divZS F t ω = intrinsic F (direction ω) t :=
  divergence_trace (F t) ω

lemma tendsto_div {F : ℝ → V3 → V3} (h : Regular (Maxwell.domain Z) F)
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) (s : ℝ) :
    Tendsto (fun n => divZS F s (w n)) atTop (𝓝 (divZS F s ω)) := by
  have ht : Tendsto (fun n => direction (w n)) atTop (𝓝 (direction ω)) :=
    tendsto_subtype_rng.mpr hw
  simp only [intrinsic_sky]
  exact ((Z.intrinsic_cont h).tendsto _).comp (ht.prodMk_nhds tendsto_const_nhds)

section
variable (Z : Test uncharged)

lemma tendsto_patch (Q : Shape)
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => ∫ t in Ioi (0:ℝ), Patch.divergence Q Z (w n) t) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), Patch.divergence Q Z ω t)) := by
  have ht : Tendsto (fun n => direction (w n)) atTop (𝓝 (direction ω)) :=
    tendsto_subtype_rng.mpr hw
  have hc : Continuous (fun x : S2 =>
      ∫ s in (0:ℝ)..Q.T x, intrinsic (Patch.flow Q Z) x s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (Z.intrinsic_cont (Patch.regular Q Z))
      (Q.time.continuous.comp continuous_subtype_val)
  simp only [Patch.integrated,intrinsic_sky]
  exact (hc.tendsto _).comp ht


lemma tendsto_majorant (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)))
    (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n => Z.majorant (w n) s) atTop (𝓝 (Z.majorant ω s)) := by
  have hy := (Z.smooth_y.continuous.tendsto _).comp hw
  have hp := (tendsto_const_nhds (x := Z.a)).prodMk_nhds
    (hy.prodMk_nhds (tendsto_const_nhds (x := s)))
  have hk := ((Z.domain ω).smooth_kY hs).continuousAt.tendsto.comp hp
  have hh := ((Z.domain ω).smooth_hY hs).continuousAt.tendsto.comp hp
  exact (hk.add (hk.add (hy.mul hh))).mul_const (s+1)

end

lemma tendsto_scalar {f : ℝ → ℝ → ℝ}
    (h : ContinuousAt f.uncurry (Z.a,Z.y (sky ω)))
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => f Z.a (Z.y (sky (w n)))) atTop
      (𝓝 (f Z.a (Z.y (sky ω)))) :=
  h.tendsto.comp ((tendsto_const_nhds (x := Z.a)).prodMk_nhds
    ((Z.smooth_y.continuous.tendsto _).comp hw))

lemma tendsto_c (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => c θ Z.a (Z.y (sky (w n)))) atTop
      (𝓝 (c θ Z.a (Z.y (sky ω)))) :=
  Z.tendsto_scalar (f := c θ) (Z.domain ω).smooth_c.continuousAt hw

lemma tendsto_L (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => Lker θ Z.a (Z.y (sky (w n)))) atTop
      (𝓝 (Lker θ Z.a (Z.y (sky ω)))) :=
  Z.tendsto_scalar (f := Lker θ) (Z.domain ω).smooth_L.continuousAt hw


section
variable (Z : Test uncharged)

lemma tendsto_majorant_int (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => ∫ t in Ioi (0:ℝ), Z.majorant (w n) t) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), Z.majorant ω t)) := by
  have he (η : Angle) : (∫ t in Ioi (0:ℝ), Z.majorant η t) =
      2 + 2 * Lker uncharged Z.a (Z.y (sky η)) *
        (1 - c uncharged Z.a (Z.y (sky η))) :=
    ((Z.domain η).massKernel_shift 1).2
  simp only [he]
  exact tendsto_const_nhds.add
    ((tendsto_const_nhds.mul (Z.tendsto_L hw)).mul (tendsto_const_nhds.sub (Z.tendsto_c hw)))

end

lemma tendsto_divergence (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => divS Z.b (w n).1 (w n).2) atTop (𝓝 (divS Z.b ω.1 ω.2)) := by
  simp only [divergence_trace]
  exact (tr_continuous.tendsto _).comp
    (hw.prodMk_nhds (((Z.hb.continuous_fderiv (by norm_num)).tendsto _).comp hw))

lemma tendsto_correction (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => Z.correction (w n)) atTop (𝓝 (Z.correction ω)) := by
  have hd := ((Z.hb.continuous_fderiv (by norm_num)).tendsto _).comp hw
  have hc : Continuous (fun p : V3 × Endo => tangentPart p.1 p.2) :=
    (smooth_tangentPart (k := 2) contDiff_fst contDiff_snd).continuous
  have he : Tendsto (fun n => detS Z.b (w n).1 (w n).2) atTop
      (𝓝 (detS Z.b ω.1 ω.2)) := by
    simp only [determinant_value]
    have H := (det_continuous.tendsto _).comp
      (hw.prodMk_nhds ((hc.tendsto _).comp (hw.prodMk_nhds hd)))
    simpa only [Function.comp_def] using H
  simp only [correction,H,det_Hadapt]
  exact ((Z.tendsto_c hw).sub tendsto_const_nhds).add ((Z.tendsto_L hw).mul he)


end Test

end RN


end

end NullPenrose.ShearedFit
