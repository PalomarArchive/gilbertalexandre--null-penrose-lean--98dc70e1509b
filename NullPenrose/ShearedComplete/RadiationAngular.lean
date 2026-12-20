module

public import NullPenrose.ShearedComplete.RadiationDecay
public import NullPenrose.ShearedComplete.RadiationData
public import NullPenrose.ShearedComplete.D3Angular

/-!
# Angular cancellation for a charged complete comparison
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

open NullPenrose.ShearedSkyTransport (divZS)

variable {θ : Voltage} (Z : Test θ)

def angular (S : Complete) (ω : Angle) (s : ℝ) :=
  linear (active S Z ω s) (Z.H ω) (Z.d ω)
    (kY θ Z.a (Z.y (sky ω)) s) (KY θ Z.a (Z.y (sky ω)) s)
    (Turn.vec (Z.angle ω) (S.columns ω s) 0)

variable (S : D3Smooth) (ω : Angle) {s : ℝ}

def flow (s : ℝ) (x : V3) := S.B.C S.u s x (Z.field (max s 0) x)

lemma regular : Momentum.Regular (Maxwell.domain Z) (flow Z S) :=
  (Maxwell.regular_of_smooth (ψ := S.B.C S.u) (r := id) continuous_id
    (fun _ _ _ => (S.B.C_smooth S.delay).contDiffAt)).apply Z.field_regular

lemma represents (hs : 0 ≤ s) :
    Represents (Z.basis ω) (sky ω) (S.B.C S.u s (sky ω))
      (active S.toComplete Z ω s) :=
  Turn.represents (Z.angle ω) (S.realize ω s hs)

lemma tangent (hs : 0 ≤ s) : flow Z S s (sky ω) ⬝ᵥ sky ω = 0 := by
  rw [flow,max_eq_left hs,Z.field_at,map_smul,smul_dotProduct,
    (represents Z S ω hs).tangent,smul_zero]


lemma angular_eq (hs : 0 ≤ s) :
    angular Z S.toComplete ω s = divZS (flow Z S) s ω := by
  have hd := (S.B.C_fixed S.delay s).differentiable (by norm_num) (sky ω)
  have he : flow Z S s = fun x => S.B.C S.u s x (Z.field s x) := by
    funext x
    rw [flow,max_eq_left hs]
  have hh := Z.div_linear ω hs hd (represents Z S ω hs)
  rw [S.B.col_turn S.delay Z ω,← S.jet ω s hs] at hh
  exact hh.symm.trans (congrArg (fun F => divS F ω.1 ω.2) he.symm)

lemma majorant :
    ∃ C : ℝ, ∀ ω t, 0 < t → |angular Z S.toComplete ω t| ≤ C/(1+t)^2 := by
  obtain ⟨d,hd₀,hd⟩ := scale_bound Z
  obtain ⟨h,hh₀,hh⟩ := H_bound Z
  obtain ⟨C,hC₀,hC⟩ := S.B.derivative_bound S.delay
  obtain ⟨M,hM₀,hM⟩ := S.B.growth S.delay
  obtain ⟨K,_,hK⟩ := Z.charged_decay
  refine ⟨(d*(6*C) + 2*(3*M)*h)*K,fun ω t ht => ?_⟩
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK ω t ht.le) (by positivity))
  rw [angular,S.jet ω t ht.le,← S.B.col_turn S.delay Z ω]
  refine linear_abs_estimate ht.le (hd ω) ?_ ?_ (hh ω)
  · exact (columns_bound (hat_frame Z.b ω.1 ω.2) (S.B.C S.u t) 0).trans
      (mul_le_mul_of_nonneg_left (hC t ht.le _ (nVec_dot_self _ _)) (by norm_num))
  · intro i j
    have he := congrArg adj (represents Z S ω ht.le).matrix
    rw [adj_adj] at he
    rw [← he]
    apply adj_bound
    intro k l
    rw [mul_assoc 3 M]
    exact (block_bound (unit_basis (hat_frame Z.b ω.1 ω.2)) _ k l).trans
      (mul_le_mul_of_nonneg_left (hM t ht.le _ (nVec_dot_self _ _)) (by norm_num))


theorem cancellation :
    (∀ ω, IntegrableOn (angular Z S.toComplete ω) (Ioi 0)) ∧
    HasMean (fun ω => ∫ s in Ioi (0:ℝ), angular Z S.toComplete ω s) 0 := by
  have hc : ContinuousOn (angular Z S.toComplete).uncurry (univ ×ˢ Ioi 0) :=
    (Z.div_cont (regular Z S)).continuousOn.congr (fun p hp => angular_eq Z S p.1 hp.2.le)
  obtain ⟨hi,hf⟩ := Tail.angular_integral hc (majorant Z S)
  refine ⟨hi,hf.integral_prod_left,?_⟩
  rw [integral_integral_swap hf]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [angular_eq Z S _ (le_of_lt ht)]
  exact Z.div_zero (regular Z S) t (fun ω => tangent Z S ω ht.le)

end Radiation

end RN


end

end NullPenrose.ShearedFit
