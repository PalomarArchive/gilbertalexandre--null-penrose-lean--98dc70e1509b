module

public import NullPenrose.ShearedComplete.AffineCut

/-!
# The full measured density of every member of the sharpness family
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

lemma Z_smooth : ContDiff ℝ 1 (P.S.rawZ P.W) := by
  have he : P.S.rawZ P.W = fun y => tproj y (P.W (P.T,y)) +
      tgrad (fun x => Real.log (P.S.R x)) y := by
    funext x
    dsimp only [ScreenMetric.rawZ]
    rw [P.log_grad,P.slope_zero,Pi.zero_apply]
    have h₀ (M : Endo) : tproj x (dual M 0) = 0 := by
      ext i; simp [tproj,dual,Screen.trans,dotProduct]
    rw [h₀,smul_zero,sub_zero]
    rfl
  rw [he]
  exact (contDiff_tproj contDiff_id (P.W_smooth.comp (contDiff_const.prodMk contDiff_id))).add
    (contDiff_tgrad (P.S.size.log fun y => (P.Rpos y).ne'))

lemma Z_div (θ φ : ℝ) :
    divS (P.S.rawZ P.W) θ φ = divZ7 P.δ P.ε P.T (nVec θ φ 2) := by
  have h := (P.large (nVec θ φ 2)).ne'
  apply axial_div (P.Z_smooth.differentiable one_ne_zero _) _ (fun _ hx => P.terminal_Z hx)
    (seven_div P.scale h).1
  unfold Zx7 Zx6
  fun_prop (disch := exact pow_ne_zero _ (r6_ne_of P.scale h))

lemma Z_sq {x : V3} (hx : x ∈ S2) :
    P.S.rawZ P.W x ⬝ᵥ P.S.rawZ P.W x = Zsq7 P.δ P.ε P.T (x 2) := by
  rw [P.terminal_Z hx,smul_dotProduct,dotProduct_smul,CapFamily.tproj_sq hx,axis_unit]
  simp only [smul_eq_mul,height,Zsq7,Zsq6,Zx7]
  ring

lemma pressure (ν θ φ : ℝ) :
    P.S.rawPg P.W (P.p ν) θ φ = p7 ν P.δ P.ε P.T (nVec θ φ 2) := by
  have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 θ φ
  have hz : (P.T,nVec θ φ) ∈ tube P.S.T := ⟨hx,P.time.le,le_rfl⟩
  have hl : lapS P.S.T θ φ = 0 := by
    rw [lapS_div (P.S.time.of_le (by norm_num)), P.slope_zero]
    simp [divS]
  dsimp only [ScreenMetric.rawPg]
  rw [hl,P.slope_zero,Pi.zero_apply,zero_dotProduct,zero_dotProduct]
  change P.p ν (P.T,nVec θ φ) + _ = _
  rw [p,(P.germ hz).eq_of_nhds]
  simp

def reading (τ ν : ℝ) (ω : ℝ × ℝ) : ℝ :=
  let x := nVec ω.1 ω.2
  let Z := P.S.rawZ P.W x
  P.S.rawMeasured P.W (P.p ν) ν ω.1 ω.2 + (τ - 1/3) * P.S.R x * (Z ⬝ᵥ Z)

theorem measured (τ ν : ℝ) (ω : ℝ × ℝ) :
    P.reading τ ν ω = dens7 τ ν P.δ P.ε P.T (nVec ω.1 ω.2 2) := by
  dsimp only [reading,ScreenMetric.rawMeasured]
  rw [P.pressure,P.curvature,P.Z_div,P.Z_sq (nVec_dot_self _ _)]
  rw [dens7,F7,show P.S.R (nVec ω.1 ω.2) = r7 P.δ P.ε P.T (nVec ω.1 ω.2 2) from rfl]
  have h := P.large (nVec ω.1 ω.2 2)
  field_simp
  ring

end Profile

end AffineSphere

end

end NullPenrose.ShearedFit
