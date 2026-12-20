module

public import NullPenrose.Restart.Cutoff

/-!
# Smooth radial rays realizing the focusing-layer cutoff

The area radius is affine outside the layer. Matching to the prescribed
coframe and its derivative is exact at the terminal graph.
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Layer

namespace Parameters

variable (L : Parameters)

def ray : ShearRay where
  T := L.δ
  hT := L.hδ
  u := L.b
  hTu := add_pos L.hδ (L.ha.trans_le L.hab)
  α s := (L.radius s : ℂ)
  α₁ s := (L.speed s : ℂ)
  α₂ s := (L.acceleration s : ℂ)
  β _ := 0
  β₁ _ := 0
  β₂ _ := 0
  j := L.density
  hα s _ := (cutoff.hasDerivAt_rδ (aC := L.a) (bS := L.b) (δ := L.δ) s).ofReal_comp
  hα₁c := (Complex.continuous_ofReal.comp L.speed_smooth.continuous).continuousOn
  hα₂ s _ := (cutoff.hasDerivAt_rδ' (aC := L.a) (bS := L.b) (δ := L.δ) s).ofReal_comp
  hβ s _ := hasDerivAt_const s 0
  hβc := continuousOn_const
  hβ₁c := continuousOn_const
  hβ₂ s _ := hasDerivAt_const s 0
  hαtail s hs := by rw [L.radius_outer hs]
  hβtail _ _ := rfl
  hβ₁tail _ _ := rfl
  hdet s hs := by
    rw [map_zero,Complex.normSq_ofReal]
    exact mul_pos (L.radius_pos hs) (L.radius_pos hs)
  hcof s _ := by simp
  htwist s hs := by
    have hn := (L.radius_pos hs.1.le).ne'
    simp only [density,L.positive_eq hs.1.le, Complex.normSq_ofReal,map_zero,zero_mul,sub_zero,
      Complex.conj_ofReal,← Complex.ofReal_mul]
    congr 1
    field_simp
  hjc := L.density_smooth.continuous.continuousOn
  hj0 s := by
    unfold density acceleration ConvexCutoff.rδ''
    rw [neg_neg]
    exact div_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr L.hab) (cutoff.convex _))
      (sq_nonneg _)) (L.positive_pos s).le
  hjtail _ hs := L.density_outer hs.le

theorem ray_r {s : ℝ} (hs : 0 ≤ s) : L.ray.r s = L.radius s := by
  apply (sq_eq_sq₀ (L.ray.r_pos hs).le (L.radius_pos hs).le).mp
  rw [L.ray.r_sq hs]
  change Complex.normSq (L.radius s : ℂ) - Complex.normSq 0 = _
  rw [map_zero,sub_zero,Complex.normSq_ofReal,_root_.sq]

theorem ray_E (s : ℝ) : E L.ray s = L.radius s • (1:M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E,ofPM,ray]

def D (s : ℝ) (_ : V3) := L.correction s • ContinuousLinearMap.id ℝ V3

theorem D_smooth : ContDiff ℝ ∞ L.D.uncurry :=
  (L.correction_smooth.comp contDiff_fst).smul contDiff_const

theorem C_eq (s : ℝ) (x : V3) :
    innerMap (fun _ => L.b) (fun _ => L.δ) L.D s x =
      L.radius s • ContinuousLinearMap.id ℝ V3 := by
  rw [innerMap,D,smul_smul,← add_smul,L.radius_eq]

theorem axes_id (η : Angle) : block (axes η) (ContinuousLinearMap.id ℝ V3) = 1 := by
  have h := axes_frame η
  ext i j
  fin_cases i <;> fin_cases j
  · exact h.hu
  · exact (dotProduct_comm _ _).trans h.huv
  · exact h.huv
  · exact h.hv


theorem realization (η : Angle) (s : ℝ) :
    Represents (axes η) (sky η) (innerMap (fun _ => L.b) (fun _ => L.δ) L.D s (sky η))
      (E L.ray s) := by
  rw [L.C_eq,L.ray_E]
  have h := axes_frame η
  have ht (i : Fin 2) : axes η i ⬝ᵥ sky η = 0 := by
    fin_cases i
    · exact h.hux
    · exact h.hvx
  constructor
  · rw [block_smul,axes_id]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj]
  · intro i
    rw [_root_.smul_apply,ContinuousLinearMap.id_apply,smul_dotProduct,dotProduct_comm]
    rw [ht,smul_zero]
  · intro i
    rw [_root_.smul_apply,ContinuousLinearMap.id_apply,smul_dotProduct]
    rw [ht,smul_zero]

def polar : Polar where
  T _ := L.δ
  D := L.D
  time := contDiff_const
  positive _ _ := L.hδ
  smooth := L.D_smooth.of_le (by norm_num)
  u _ := L.b
  delay := contDiff_const
  X _ := L.ray
  hα₂c _ := (Complex.continuous_ofReal.comp L.acceleration_smooth.continuous).continuousOn
  hβ₂c _ := continuousOn_const
  radius _ := rfl
  graph _ := rfl
  realize η s _ := L.realization η s

theorem jet_zero (η : Angle) (s : ℝ) : L.polar.d η s = 0 := by
  change Momentum.jet (axes η) (sky η) (innerMap (fun _ => L.b) (fun _ => L.δ) L.D s) = 0
  rw [show innerMap (fun _ => L.b) (fun _ => L.δ) L.D s =
    (fun _ : V3 => L.radius s • ContinuousLinearMap.id ℝ V3) from funext (L.C_eq s)]
  ext i j k
  fin_cases j <;> fin_cases k <;> simp [Momentum.jet,block,adj]

theorem momentum :
    L.polar.MomentumEquation (fun _ _ => 0) (fun _ _ => 0) := by
  apply L.polar.momentum_of_vector contDiff_const
  intro η s _ i
  have hz (s : ℝ) : components (fun _ _ => 0) η s = 0 := by
    ext j
    simp [components,project]
  have hc (s : ℝ) : Momentum.L (L.polar.d η s) = 0 := by
    rw [L.jet_zero]; ext j; fin_cases j <;> simp [Momentum.L]
  have hv (s : ℝ) : P (E (L.polar.X η) s) (components (fun _ _ => 0) η s) = 0 := by
    rw [hz]; ext j; fin_cases j <;> simp [P]
  simp only [hc,hv,Pi.zero_apply,sub_zero,zero_add,Matrix.mulVec_zero]
  exact hasDerivAt_const s 0


variable (q : ℝ)

def coulomb (s : ℝ) := q / L.positive s ^ 2

theorem coulomb_smooth : ContDiff ℝ ∞ (L.coulomb q) :=
  contDiff_const.div (L.positive_smooth.pow 2) fun _ => pow_ne_zero 2 (L.positive_pos _).ne'

def physical : Physical where
  toPolar := L.polar
  W _ _ := 0
  Jm _ _ := 0
  e t _ := L.coulomb q t ^ 2
  p _ := 0
  hW := contDiff_const
  he := ((L.coulomb_smooth q).continuous.comp continuous_fst).pow 2
  hpc := continuous_const
  hp _ _ := le_rfl
  cone := by
    intro η s hs
    refine ⟨sq_nonneg _,?_⟩
    have hj := (L.polar.X η).hj0 s
    simp [components,project,NullConstraints.evF,NullConstraints.tinv]
    positivity
  momentum := L.momentum

theorem area : (L.physical q).aC = L.a := by
  change Real.sqrt (∫ _ : Angle, L.ray.r 0 ^ 2 ∂skyProb) = L.a
  rw [L.ray_r le_rfl,L.radius_zero,integral_const,probReal_univ,one_smul,
    Real.sqrt_sq L.ha.le]

theorem trace_zero (x : V3) : (L.physical q).outerTrace x = 0 := by
  rw [Physical.outerTrace]
  change 0 - _ • Screen.trans _ (tgrad (fun _ => L.δ) x) = 0
  ext i
  simp [tgrad_const,Screen.trans]

theorem outer_zero (η : Angle) : (L.physical q).outerCost η = 0 := by
  rw [Physical.outerCost]
  have h0 : tgrad (L.physical q).u = 0 := tgrad_const L.b
  simp [L.trace_zero,h0,project,tailEnergy]

theorem cost_eq (η : Angle) {s : ℝ} (hs : 0 ≤ s) :
    (L.physical q).cost η s = q ^ 2 / L.radius s ^ 2 := by
  rw [Physical.cost]
  have hv : components (L.physical q).W η s = 0 := by
    change components (fun _ _ => 0) η s = 0
    ext i
    simp [components,project]
  simp only [hv,show ((L.physical q).X η).r s = L.radius s from L.ray_r hs,
    show (L.physical q).e s (nVec η.1 η.2) = L.coulomb q s ^ 2 from rfl]
  have hn := L.radius_pos hs
  simp [P,coulomb,L.positive_eq hs]
  field_simp

end Parameters

end Layer

end RN


end

end NullPenrose.ShearedFit
