module

public import NullPenrose.ShearedComplete.GraphSlope

/-!
# From a finite parallel coframe to the normalized optical datum

The coframe is given as a smooth ambient tensor restricted to tangent planes.
The assumptions concern the physical interval, the terminal normalization,
the symmetry of the optical map, and the sign of null Ricci curvature.
The angular graph factor and exterior coframe are both constructed.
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

def skyBlock (M : Base → Endo) (ω : ℝ × ℝ) (s : ℝ) : M2 :=
  block (axes ω) (M (s,nVec ω.1 ω.2))

lemma block_cont {M : Base → Endo} (hM : Continuous M) (ω : ℝ × ℝ) (i j : Fin 2) :
    Continuous (fun t => skyBlock M ω t i j) :=
  ((hM.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).dotProduct
    continuous_const

lemma block_sub (U : Fin 2 → V3) (M N : Endo) :
    block U (M-N) = block U M - block U N := by
  ext i j
  simp [block,sub_dotProduct]

lemma block_identity {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x) :
    block U (ContinuousLinearMap.id ℝ V3) = 1 := by
  ext i j
  exact Tensor.unit F i j

lemma adj_scalar (r : ℝ) : adj (r • (1 : M2)) = r • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

lemma adj_normal {x : V3} (hx : x ∈ S2) (M : Endo) : Tensor.adjugate x M x = 0 := by
  have hp : tproj x x = 0 := by rw [tproj, show x ⬝ᵥ x = 1 from hx, one_smul, sub_self]
  rw [Tensor.adjugate,tangentPart_apply,hp,map_zero]
  simp [tproj]

lemma adj_tangent {x : V3} (hx : x ∈ S2) (M : Endo) (v : V3) :
    Tensor.adjugate x M v ⬝ᵥ x = 0 := by
  rw [Tensor.adjugate,tangentPart_apply,tproj_tangent hx]

/-- The input coframe Q has physical metric QᵀQ. The argument s refers to
the affine parameter from the initial cut. Off the segment only the
regularity of the ambient representatives is used. -/
structure FiniteCoframe where
  T : V3 → ℝ
  R : V3 → ℝ
  Q : Base → Endo
  time : ContDiff ℝ 2 T
  size : ContDiff ℝ 2 R
  smooth : ContDiff ℝ 3 Q
  hT : ∀ x ∈ S2, 0 < T x
  hR : ∀ x ∈ S2, 0 < R x
  orientation : ∀ ω, ∀ s ∈ Icc 0 (T (nVec ω.1 ω.2)), 0 < (skyBlock Q ω s).det
  gauge : ∀ ω, skyBlock Q ω (T (nVec ω.1 ω.2)) = R (nVec ω.1 ω.2) • (1 : M2)
  norm : ∀ ω, Matrix.trace (skyBlock (radial Q) ω (T (nVec ω.1 ω.2))) = 2
  parallel : ∀ ω, ∀ s ∈ Ioo 0 (T (nVec ω.1 ω.2)),
    let A := skyBlock (radial Q) ω s * inverse (skyBlock Q ω s)
    A 1 0 = A 0 1
  nonneg : ∀ ω, ∀ s ∈ Icc 0 (T (nVec ω.1 ω.2)),
    0 ≤ focusing (skyBlock Q ω s) (skyBlock (radial (radial Q)) ω s)

namespace FiniteCoframe

variable (S : FiniteCoframe)

def pencil (ω : ℝ × ℝ) : Pencil where
  T := S.T (nVec ω.1 ω.2)
  R := S.R (nVec ω.1 ω.2)
  M := skyBlock S.Q ω
  V := skyBlock (radial S.Q) ω
  A := skyBlock (radial (radial S.Q)) ω
  time := S.hT _ (nVec_dot_self _ _)
  size := S.hR _ (nVec_dot_self _ _)
  dM _ := block_radial (S.smooth.of_le (by norm_num)) (axes ω)
  dV _ := block_radial ((radial_smooth (k := 2) S.smooth).of_le (by norm_num)) (axes ω)
  cont := block_cont (radial_C1 (radial_smooth (k := 2) S.smooth)).continuous _
  orientation := S.orientation ω
  gauge := S.gauge ω
  norm := S.norm ω
  parallel := S.parallel ω
  nonneg := S.nonneg ω

def u (x : V3) : ℝ := S.R x - S.T x

def factor (z : Base) : Endo :=
  z.1 • ContinuousLinearMap.id ℝ V3 - Tensor.adjugate z.2 (S.Q z)

def D : ℝ → V3 → Endo := graphSlope S.factor S.T

lemma factor_smooth : ContDiff ℝ 3 S.factor :=
  (contDiff_fst.smul contDiff_const).sub (smooth_adjugate contDiff_snd S.smooth)

lemma D_smooth : ContDiff ℝ 2 S.D.uncurry := graphSlope_smooth S.factor_smooth S.time

lemma inner_eq (x : V3) (s : ℝ) :
    innerMap S.u S.T S.D s x = Tensor.adjugate x (S.Q (s,x)) +
      (S.R x • ContinuousLinearMap.id ℝ V3 - Tensor.adjugate x (S.Q (S.T x,x))) := by
  have hd : (s - S.T x) • S.D s x = _ := graphSlope_eq S.factor_smooth S.T s x
  rw [factor,factor] at hd
  rw [innerMap,u]
  dsimp only at hd
  linear_combination (norm := module) -hd

lemma realize (ω : ℝ × ℝ) (s : ℝ) (hs : s ≤ (S.pencil ω).T) :
    Represents (axes ω) (nVec ω.1 ω.2) (innerMap S.u S.T S.D s (nVec ω.1 ω.2))
      (E (S.pencil ω).ray s) := by
  rw [S.inner_eq, (S.pencil ω).ray_M hs]
  have hx : nVec ω.1 ω.2 ∈ S2 := nVec_dot_self _ _
  have F := axes_frame ω
  constructor
  · rw [block_add, block_sub, block_smul, block_identity F, block_adjugate F,
      block_adjugate F, show block (axes ω) (S.Q (S.T (nVec ω.1 ω.2),nVec ω.1 ω.2)) = _
        from S.gauge ω, adj_scalar, sub_self, add_zero]
    rfl
  · intro i
    simp [adj_normal hx, smul_dotProduct,
      dotProduct_comm (nVec ω.1 ω.2) (axes ω i), Screen.tangent F i]
  · intro i
    simp [add_dotProduct, sub_dotProduct, smul_dotProduct, Screen.tangent F i, adj_tangent hx]

def shape : Shape where
  T := S.T
  D := S.D
  time := S.time
  positive := S.hT
  smooth := S.D_smooth

/-- The constructed optical datum, including the complete round tail. -/
def polar : Polar where
  toShape := S.shape
  u := S.u
  delay := S.size.sub S.time
  X ω := (S.pencil ω).ray
  hα₂c ω := (cont_plus (S.pencil ω).cont).continuousOn
  hβ₂c ω := (cont_minus (S.pencil ω).cont).continuousOn
  radius _ := rfl
  graph _ := rfl
  realize ω s hs := S.realize ω s hs.2

end FiniteCoframe


end

end NullPenrose.ShearedFit
