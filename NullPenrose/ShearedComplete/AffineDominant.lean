module

public import NullPenrose.ShearedComplete.AffineProfile

/-!
# Vanishing null current of the sharpness family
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


namespace AffineSphere

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner

namespace Profile

variable (P : Profile)

lemma initial (ν : ℝ) {x : V3} (hx : x ∈ S2) : P.p ν (0,x) = 0 := by
  have hz : (0,x) ∈ tube P.S.T := ⟨hx,le_rfl,P.time.le⟩
  rw [p,(P.germ hz).self_of_nhds]
  exact seven_p0 _ _ (P.factor_pos hx).ne'

lemma W_at {s : ℝ} {x : V3} (hx : x ∈ S2) (hs : s ∈ Icc 0 P.T) :
    P.W (s,x) = wx7 P.δ P.ε s (x 2) • axis := by
  have hz : (s,x) ∈ tube P.S.T := ⟨hx,hs⟩
  rw [W,(P.germ hz).self_of_nhds]

lemma W_deriv {s : ℝ} {x : V3} (hx : x ∈ S2) (hs : s ∈ Icc 0 P.T) :
    radial P.W (s,x) = (-(2/r7 P.δ P.ε s (x 2)) * wx7 P.δ P.ε s (x 2) +
      -(2*P.δ*P.ε*(1+P.ε*x 2)) / r7 P.δ P.ε s (x 2)^2) • axis := by
  have hz : (s,x) ∈ tube P.S.T := ⟨hx,hs⟩
  have he := (P.germ hz).comp_tendsto
    (show Tendsto (fun y => (y,x)) (𝓝 s) (𝓝 (s,x)) from
      (continuous_id.prodMk continuous_const).continuousAt)
  apply (radial_deriv (P.W_smooth.differentiable one_ne_zero (s,x))).unique
  apply ((seven_momentum P.scale (P.rpos hx hs.1).ne').2.smul_const axis).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  change P.t (y,x) = y at hy
  rw [W,hy]

lemma derivative (x v : V3) : fderiv ℝ P.family.u x v =
    2*P.δ*P.ε*(1+P.ε*x 2) * v 2 := by
  have h := ((((CapFamily.hasFDerivAt_dot axis x).const_mul P.ε).const_add 1).pow 2).const_mul P.δ
  have e : P.family.u = fun y => P.δ*(1+P.ε*(y ⬝ᵥ axis))^2 := by
    funext y
    rw [height]
    rfl
  rw [e,h.fderiv]
  norm_num [CapFamily.dotL_apply,height]
  ring

lemma current (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 P.T) : P.S.Jm P.W ω s = 0 := by
  have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 ω.1 ω.2
  funext j
  dsimp only [ScreenMetric.Jm,S]
  rw [P.W_at hx hs,P.W_deriv hx hs,P.family.expansion ω hs.1,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,P.family.beta ω hs.1,Family.du,P.derivative]
  simp only [project,smul_dotProduct,smul_eq_mul,Pi.zero_apply,
    dotProduct_comm axis,height,r7,Family.r,family]
  ring

theorem dominant : P.S.Dominant P.W 0 := by
  intro ω s hs
  dsimp only
  rw [P.current ω hs,P.family.focus ω hs.1]
  simp

end Profile

end AffineSphere

end

end NullPenrose.ShearedFit
