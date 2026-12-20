module

public import NullPenrose.ShearedComplete.AtomPrice
public import NullPenrose.ShearedComplete.D3Pointwise

/-!
# Equality on every atom-free generator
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


namespace Sheet

variable (S : Sheet) {w : ℕ → Angle} {ω : Angle} {s : ℝ}

lemma tendsto_area (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) (s : ℝ) :
    Tendsto (fun n => (S.X (w n)).ρ s) atTop (𝓝 ((S.X ω).ρ s)) := by
  simp only [S.X_ρ,← S.area_formula]
  have ht := (S.C_smooth.continuous.tendsto _).comp
    ((tendsto_const_nhds (x := s)).prodMk_nhds hw)
  have hd := (det_continuous.tendsto _).comp (hw.prodMk_nhds ht)
  simpa only [Function.comp_def] using hd

lemma tendsto_price (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)))
    (ho : S.off (s,sky ω)) :
    Tendsto (fun n => S.complete.price (w n) s) atTop (𝓝 (S.complete.price ω s)) := by
  simp only [S.intrinsic,S.area_formula,← S.X_ρ]
  have ht := (tendsto_const_nhds (x := s)).prodMk_nhds hw
  have hm : ∀ᶠ n in atTop, (s,sky (w n)) ∈ Ici (0:ℝ) ×ˢ S2 :=
    Eventually.of_forall fun _ => ⟨ho.1.le,nVec_dot_self _ _⟩
  have hk := S.kinetic_cont (s,sky ω) ⟨ho.1.le,nVec_dot_self _ _⟩
  have he := (S.regular (s,sky ω) (nVec_dot_self _ _) ho).2.2.1.continuousAt
  exact (hk.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hm⟩)).add
    ((S.tendsto_area hw s).mul (he.tendsto.comp ht))

end Sheet


namespace Sheet

variable (S : Sheet) (Z : Test uncharged) (C : ℝ) (ω : Angle)

def principal :=
  Z.a/2 - S.u (sky ω) + Z.correction ω - divS Z.b ω.1 ω.2 +
    (S.X ω).ρ 0 / (2*Z.a)

def endpoint :=
  S.principal Z ω +
    C * ∫ t in Ioi (0:ℝ), Z.majorant ω t

def positiveCost (s : ℝ) :=
  S.complete.price ω s - S.complete.angular Z ω s + C*Z.majorant ω s

lemma principal_eq (hf : S.complete.Matched Z 0) :
    S.principal Z ω =
      (S.complete.beam Z ω).operatorFar - (S.complete.beam Z ω).loss +
        (S.X ω).ρ 0 / (2*Z.a) := by
  rw [principal,Beam.operatorFar,hf.plus ω,S.complete.beam_c,
    S.complete.beam_L,Test.correction,
    show (S.complete.beam Z ω).θ.val = 0 from rfl,
    show (S.complete.beam Z ω).a = Z.a from rfl,
    show (S.complete.beam Z ω).u = S.u (sky ω) from S.complete.radius ω,
    show (S.complete.beam Z ω).H = Z.H ω from rfl,Z.plus_H]
  simp [pair]
  ring


lemma principal_limit {w : ℕ → Angle}
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => S.principal Z (w n)) atTop (𝓝 (S.principal Z ω)) :=
  (((tendsto_const_nhds.sub ((S.delay.continuous.tendsto _).comp hw)).add
    (Z.tendsto_correction hw)).sub (Z.tendsto_divergence hw)).add
      ((S.tendsto_area hw 0).div_const _)

lemma endpoint_limit {w : ℕ → Angle}
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => S.endpoint Z C (w n)) atTop (𝓝 (S.endpoint Z C ω)) :=
  (S.principal_limit Z ω hw).add
      ((Z.tendsto_majorant_int hw).const_mul C)


end Sheet

namespace Exterior

variable {S : Sheet} (B : Exterior S) (Z : Test uncharged) (C : ℝ) (ω : Angle)
include B


lemma integral_eq (hf : S.complete.Matched Z 0) :
    IntegrableOn (S.positiveCost Z C ω) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), S.positiveCost Z C ω t) =
      S.endpoint Z C ω + S.complete.gap Z ω := by
  have hb : IntegrableOn (S.complete.angular Z ω) (Ioi 0) := B.free.cancellation.radial Z ω
  have hm : IntegrableOn (Z.majorant ω) (Ioi 0) := ((Z.domain ω).massKernel_shift 1).1
  have hr := (S.complete.radial Z ω S.laws B.free.slow hb).2
  have hz := Integrable.const_mul hm C
  refine ⟨((S.laws.radial ω).fun_sub hb).fun_add hz,?_⟩
  simp only [Sheet.positiveCost,Sheet.endpoint]
  rw [integral_add ((S.laws.radial ω).fun_sub hb) hz,integral_sub (S.laws.radial ω) hb,
    integral_const_mul,S.principal_eq Z ω hf]
  rw [Complete.cost] at hr
  rw [hr,add_right_comm]
  rfl

omit B in
lemma positive_ae
    (hC : ∀ η t, 0 < t → |S.complete.angular Z η t| ≤ C*Z.majorant η t) :
    0 ≤ᵐ[MeasureTheory.volume.restrict (Ioi 0)] S.positiveCost Z C ω := by
  filter_upwards [S.off_ae ω] with t ht
  have hρ := ((S.X ω).ρ_pos ht.1.le).le
  have hp : 0 ≤ S.complete.price ω t :=
    add_nonneg (div_nonneg (sq_nonnegative _) hρ) (mul_nonneg hρ (S.cone ω t ht).1)
  rw [Pi.zero_apply,Sheet.positiveCost]
  linarith [(le_abs_self _).trans (hC ω t ht.1)]


lemma positive_limit {w : ℕ → Angle}
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi 0),
      Tendsto (fun n => S.positiveCost Z C (w n) t) atTop (𝓝 (S.positiveCost Z C ω t)) := by
  filter_upwards [S.off_ae ω] with t ht
  have hd := Z.tendsto_div (B.free.regular Z) hw t
  simp only [← B.free.angular_eq Z _ ht.1.le] at hd
  exact ((S.tendsto_price hw ht).sub hd).add ((Z.tendsto_majorant hw t ht.1.le).const_mul C)

theorem exact_all (hp : S.complete.InitialPressure) (hf : S.complete.Matched Z 0)
    (h : 2*S.complete.energy = S.complete.area) :
    S.complete.Exact Z ω := by
  obtain ⟨C,hC⟩ := B.free.majorant Z
  have hz := (hf.gap_zero S.laws B.free.cancellation hp h).2.2.2
  refine S.complete.exact_of_gap Z ω S.laws B.free.cancellation (hf.plus ω) ?_
  exact zero_gap (F := S.positiveCost Z C) (H := S.endpoint Z C)
    (fun η => (B.integral_eq Z C η hf).1) (fun η => positive_ae (S := S) Z C η hC)
    (fun η _ => B.positive_limit Z C η)
    (fun η _ => S.endpoint_limit Z C η) (fun η => (B.integral_eq Z C η hf).2)
    (fun η => S.complete.gap_nonneg Z η S.laws) hz ω

end Exterior


namespace Sheet

variable (S : Sheet) (ω : Angle)

lemma Dm_cont (i j) : Continuous (fun s => (S.X ω).Dm s i j) := by
  simp only [S.X_V]
  exact S.Vc ω i j

lemma j_cont : ContinuousOn (S.X ω).j (S.openRay ω) := by
  intro s hs
  obtain ⟨P,hp⟩ := S.exists_piece ω hs
  refine ((P.focus_cont ω (S.pointwise hp hs).1).congr ?_).continuousWithinAt
  filter_upwards [S.near ω hp hs,(S.openRay_open ω).mem_nhds hs] with t ht hn
  exact (S.j_eq ω ht.1 hn).symm

lemma e_cont : ContinuousOn (fun s => S.e (s,sky ω)) (S.openRay ω) :=
  fun t ht => ((S.regular (t,sky ω) (nVec_dot_self _ _) ht).2.2.1.continuousAt.comp
    (f := fun s => (s,sky ω)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

lemma Jm_cont : ContinuousOn (fun s => S.Jm (s,sky ω)) (S.openRay ω) :=
  fun t ht => ((S.regular (t,sky ω) (nVec_dot_self _ _) ht).2.2.2.continuousAt.comp
    (f := fun s => (s,sky ω)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

lemma branches {Z : Test uncharged} (h : S.complete.Exact Z ω) :
    ∀ s ∈ S.openRay ω, (S.X ω).j s = 0 ∧ S.e (s,sky ω) = 0 ∧ S.complete.mixed ω s = 0 ∧
      S.complete.Aligned Z ω s := by
  exact S.complete.exact_branch Z ω h (S.openRay_open ω) (fun _ hs => hs.1)
    ((S.along ω).mono (fun _ hs => hs.1.le)) (S.j_cont ω)
    (S.e_cont ω) (S.Jm_cont ω) (fun i j => (S.Dm_cont ω i j).continuousOn)
end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
