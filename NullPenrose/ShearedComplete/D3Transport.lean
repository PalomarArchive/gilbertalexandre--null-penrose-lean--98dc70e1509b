module

public import NullPenrose.ShearedComplete.D3Control

/-!
# Angular transport of the complete smooth end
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
open NullPenrose.SkyTransport (divD integral_divD_skyProb)

namespace Test

variable {θ : Voltage} (Z : Test θ)

lemma derivative_cont {F : ℝ → V3 → V3} (h : Regular (Maxwell.domain Z) F) :
    Continuous (fun p : Angle × ℝ => fderiv ℝ (F p.2) (sky p.1)) :=
  h.derivative.comp_continuous ((continuous_nVec.comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨(Z.domain p.1).lt,trivial⟩)

lemma div_cont {F : ℝ → V3 → V3} (h : Regular (Maxwell.domain Z) F) :
    Continuous (fun p : Angle × ℝ => divZS F p.2 p.1) := by
  have hd := Z.derivative_cont h
  have hθ := continuous_eθ.comp (continuous_fst (Y := ℝ))
  have hφ := continuous_eφ.comp (continuous_fst (Y := ℝ))
  exact ((hd.clm_apply hθ).dotProduct hθ).add ((hd.clm_apply hφ).dotProduct hφ)

lemma div_zero {F : ℝ → V3 → V3} (h : Regular (Maxwell.domain Z) F)
    (s : ℝ) (ht : ∀ ω, F s (sky ω) ⬝ᵥ sky ω = 0) :
    (∫ ω, divZS F s ω ∂skyProb) = 0 := by
  have hd : Continuous (fun ω => fderiv ℝ (F s) (sky ω)) :=
    (Z.derivative_cont h).comp (continuous_id.prodMk continuous_const)
  exact integral_divD_skyProb
    (fun θ φ => (h.diff s _ (Z.domain (θ,φ)).lt).hasFDerivAt)
    (hd.clm_apply continuous_eθ) (hd.clm_apply continuous_eφ) (fun θ φ => ht (θ,φ))

end Test


namespace Residual

variable (B : Residual) {u : V3 → ℝ} (Z : Test uncharged)

def flow (u : V3 → ℝ) (s : ℝ) (x : V3) :=
  B.tangential.C u s x (Z.field (max s 0) x)

def divergence (u : V3 → ℝ) (ω : Angle) (s : ℝ) := divZS (B.flow Z u) s ω

lemma regular (hu : ContDiff ℝ 2 u) : Regular (Maxwell.domain Z) (B.flow Z u) :=
  (Maxwell.regular_of_smooth (ψ := B.tangential.C u) (r := id) continuous_id
    (fun _ _ _ => (B.tangential.C_smooth hu).contDiffAt)).apply Z.field_regular

lemma tangent (u : V3 → ℝ) (s : ℝ) (ω : Angle) :
    B.flow Z u s (sky ω) ⬝ᵥ sky ω = 0 := by
  have ht := Z.htan (sky ω) (nVec_dot_self _ _)
  simp only [flow,C,B.tangential_apply,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,add_dotProduct,smul_dotProduct,tangentPart_apply,
    tproj_tangent (show sky ω ⬝ᵥ sky ω = 1 from nVec_dot_self _ _),Test.field,ht,smul_zero,
    zero_add]


def blockM (u : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  adj (block (Z.basis ω) (B.tangential.C u s (sky ω)))

lemma represents (u : V3 → ℝ) (ω : Angle) (s : ℝ) :
    Represents (Z.basis ω) (sky ω) (B.tangential.C u s (sky ω))
      (B.blockM Z u ω s) := by
  have hx : sky ω ⬝ᵥ sky ω = 1 := nVec_dot_self _ _
  have ht (i : Fin 2) : Z.basis ω i ⬝ᵥ sky ω = 0 := ehat_tan _ _ _ _
  constructor
  · rw [blockM,adj_adj]
  · intro i
    have he : tproj (sky ω) (sky ω) = 0 := by simp [tproj,hx]
    simp only [C,B.tangential_apply,_root_.add_apply,_root_.smul_apply,
      ContinuousLinearMap.id_apply,add_dotProduct,smul_dotProduct,tangentPart_apply,
      he,map_zero,tproj_dot_tan (ht i),dotProduct_comm (sky ω),ht i,smul_zero,zero_dotProduct,
      zero_add]
  · intro i
    simp only [C,B.tangential_apply,_root_.add_apply,_root_.smul_apply,
      ContinuousLinearMap.id_apply,add_dotProduct,smul_dotProduct,tangentPart_apply,
      tproj_tangent hx,ht i,smul_zero,zero_add]


lemma div_eq (hu : ContDiff ℝ 2 u) (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    B.divergence Z u ω s =
      linear (B.blockM Z u ω s) (Z.H ω) (Z.d ω) (kY uncharged Z.a (Z.y (sky ω)) s)
        (KY uncharged Z.a (Z.y (sky ω)) s)
        (L (Momentum.jet (Z.basis ω) (sky ω) (B.tangential.C u s)) 0) := by
  have hd := (B.tangential.C_fixed hu s).differentiable (by norm_num) (sky ω)
  have he : B.flow Z u s = fun x => B.tangential.C u s x (Z.field s x) := by
    funext x
    rw [flow,max_eq_left hs]
  exact (congrArg (fun F => divS F ω.1 ω.2) he).trans
    (Z.div_linear ω hs hd (B.represents Z u ω s))

lemma majorant (hu : ContDiff ℝ 2 u) :
    ∃ C : ℝ, ∀ ω t, 0 < t → |B.divergence Z u ω t| ≤ C*Z.majorant ω t := by
  obtain ⟨d,_,hd⟩ := scale_bound Z
  obtain ⟨h,_,hh⟩ := H_bound Z
  obtain ⟨C,_,hC⟩ := B.tangential.derivative_bound hu
  obtain ⟨M,_,hM⟩ := B.tangential.growth hu
  refine ⟨d*(6*C) + 2*(3*M)*h,fun ω t ht => ?_⟩
  rw [B.div_eq Z hu ω ht.le]
  refine linear_estimate ht.le ((Z.domain ω).kY_nonneg ht.le)
    ((Z.domain ω).KY_nonneg ht.le) (hd ω) ?_ ?_ (hh ω)
  · exact (columns_bound (hat_frame Z.b ω.1 ω.2) (B.tangential.C u t) 0).trans
      (mul_le_mul_of_nonneg_left (hC t ht.le _ (nVec_dot_self _ _)) (by norm_num))
  · intro i j
    apply adj_bound
    intro k l
    rw [mul_assoc 3 M]
    exact (block_bound (unit_basis (hat_frame Z.b ω.1 ω.2)) _ k l).trans
      (mul_le_mul_of_nonneg_left (hM t ht.le _ (nVec_dot_self _ _)) (by norm_num))


theorem transport (hu : ContDiff ℝ 2 u) :
    (∀ ω, IntegrableOn (B.divergence Z u ω) (Ioi 0)) ∧
    HasMean (fun ω => ∫ s in Ioi (0:ℝ), B.divergence Z u ω s) 0 := by
  have hr := B.regular Z hu
  obtain ⟨hi,hf⟩ := Z.transport_int (F := B.divergence Z u)
    (Z.div_cont hr).continuousOn (B.majorant Z hu)
  refine ⟨hi,hf.integral_prod_left,?_⟩
  rw [integral_integral_swap hf]
  apply integral_eq_zero_of_ae
  filter_upwards with s using Z.div_zero hr s (B.tangent Z u s)

end Residual

end RN


end

end NullPenrose.ShearedFit
