module

public import NullPenrose.ShearedComplete.AngularJets

/-!
# The angular product rule, transpose and adjugate

All calculations use ambient derivatives in a fixed round normal basis.
The terms from varying tangent projections have vanishing tangential block.
The parallel quarter-turn is used to differentiate the two-dimensional
adjugate without extending a tangent basis over the sky.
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

namespace Angular

def product (M N : Base → Endo) (z : Base) : Endo := (restrict M z).comp (restrict N z)
def transpose (M : Base → Endo) (z : Base) : Endo := dual (restrict M z)
def quarter (z : Base) : Endo := crossBL z.2

lemma product_smooth {M N : Base → Endo} (h : ContDiff ℝ 1 M) (g : ContDiff ℝ 1 N) :
    ContDiff ℝ 1 (product M N) := (smooth h).clm_comp (smooth g)

lemma transpose_smooth {M : Base → Endo} (h : ContDiff ℝ 1 M) :
    ContDiff ℝ 1 (transpose M) := smooth_dual (smooth h)

lemma quarter_smooth : ContDiff ℝ 1 quarter := crossBL.contDiff.comp contDiff_snd

lemma restrict_zero {x : V3} (hx : x ∈ S2) (M : Endo) : tangentPart x M x = 0 := by
  have he : tproj x x = 0 := by rw [tproj, show x ⬝ᵥ x = 1 from hx,one_smul,sub_self]
  rw [tangentPart_apply,he,map_zero]
  simp [tproj]

lemma product_split {x : V3} (hx : x ∈ S2) (M N : Base → Endo) (s : ℝ) :
    Split x (product M N (s,x)) where
  normal v _ := by
    simp only [product,restrict,ContinuousLinearMap.comp_apply,restrict_zero hx,map_zero,
      zero_dotProduct]
  tangent _ _ := by
    rw [product,restrict,ContinuousLinearMap.comp_apply,tangentPart_apply,tproj_tangent hx]

lemma transpose_split {x : V3} (hx : x ∈ S2) (M : Base → Endo) (s : ℝ) :
    Split x (transpose M (s,x)) where
  normal _ _ := by rw [transpose,restrict,dual_dot,tangentPart_apply,tproj_tangent hx]
  tangent _ _ := by rw [transpose,restrict,dual_dot,restrict_zero hx,zero_dotProduct]

lemma quarter_split (x : V3) (s : ℝ) : Split x (quarter (s,x)) where
  normal v _ := by simp [quarter,crossBL_apply]
  tangent v _ := by
    rw [quarter,crossBL_apply,dotProduct_comm]
    exact dot_self_cross _ _

lemma product_block (M N : Base → Endo) (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock (product M N) ω s = skyBlock M ω s * skyBlock N ω s := by
  rw [skyBlock,product,block_comp (axes_frame ω) _ (restrict N (s,nVec ω.1 ω.2)) (fun i =>
    (split_restrict (nVec_dot_self _ _) _).tangent _ (Screen.tangent (axes_frame ω) i))]
  exact congrArg₂ (· * ·) (block_eq M ω s) (block_eq N ω s)

lemma transpose_block (M : Base → Endo) (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock (transpose M) ω s = (skyBlock M ω s)ᵀ := by
  rw [skyBlock,transpose,block_dual]
  exact congrArg Matrix.transpose (block_eq M ω s)

lemma block_left {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x) {M : Endo}
    (h : M x = 0) (N : Endo) : block U (M.comp N) = block U M * block U N := by
  ext i j
  have he : M (tproj x (N (U j))) = M (N (U j)) := by simp [tproj,h]
  change M (N (U j)) ⬝ᵥ U i = _
  rw [← he]
  change project U (M (tproj x (N (U j)))) i = _
  rw [block_apply F _ (tproj_tangent F.hxx _),project_tangent F]
  rfl

lemma product_jet {M N : Base → Endo} (h : ContDiff ℝ 1 M) (g : ContDiff ℝ 1 N)
    (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet (product M N) ω s i =
      angularJet M ω s i * skyBlock N ω s + skyBlock M ω s * angularJet N ω s i := by
  let x := nVec ω.1 ω.2
  let v := axes ω i
  have hx : x ∈ S2 := nVec_dot_self _ _
  have hd := derivative (contDiff_slice (smooth h) s) x v
  have he := derivative (contDiff_slice (smooth g) s) x v
  have hf := derivative (contDiff_slice (product_smooth h g) s) x v
  have hu := hf.unique (hd.clm_comp he)
  simp only [probe_zero] at hu
  rw [jet_raw (product_smooth h g) ω s (product_split hx M N _),hu,block_add,
    block_comp (axes_frame ω) _ (restrict N (s,x)) (fun j =>
      (split_restrict hx _).tangent _ (Screen.tangent (axes_frame ω) j)),
    block_left (M := restrict M (s,x)) (axes_frame ω) (restrict_zero hx _)]
  rw [← block_eq M ω s,← block_eq N ω s]
  rfl

lemma transpose_jet {M : Base → Endo} (h : ContDiff ℝ 1 M)
    (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet (transpose M) ω s i = (angularJet M ω s i)ᵀ := by
  let x := nVec ω.1 ω.2
  let v := axes ω i
  have hx : x ∈ S2 := nVec_dot_self _ _
  have hd := deriv_block (derivative (contDiff_slice (smooth h) s) x v) (axes ω)
  have he := deriv_block (derivative (contDiff_slice (transpose_smooth h) s) x v) (axes ω)
  rw [jet_raw (transpose_smooth h) ω s (transpose_split hx M _)]
  exact he.unique (hd.transpose.congr fun _ => (block_dual _ _).symm)

lemma quarter_jet (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet quarter ω s i = 0 := by
  rw [jet_raw quarter_smooth ω s (quarter_split _ _)]
  change block (axes ω) (fderiv ℝ crossBL _ (axes ω i)) = 0
  rw [crossBL.hasFDerivAt.fderiv]
  ext a b
  change (axes ω i ⨯₃ axes ω b) ⬝ᵥ axes ω a = 0
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [dot_cross_self, dotProduct_comm, dot_self_cross]

def cofactorField (M : Base → Endo) :=
  product (product quarter (transpose M)) (transpose quarter)

lemma adj_turn (M : M2) : Matrix2x2.J * Mᵀ * Matrix2x2.Jᵀ = adj M := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix2x2.J, adj]

lemma cofactor_block (M : Base → Endo) (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock (cofactorField M) ω s = adj (skyBlock M ω s) := by
  have hq : skyBlock quarter ω s = Matrix2x2.J := cross_block ω
  rw [cofactorField,product_block,product_block,transpose_block,transpose_block,hq,adj_turn]

lemma cofactor_smooth {M : Base → Endo} (h : ContDiff ℝ 1 M) :
    ContDiff ℝ 1 (cofactorField M) :=
  product_smooth (product_smooth quarter_smooth (transpose_smooth h))
    (transpose_smooth quarter_smooth)

lemma cofactor_jet {M : Base → Endo} (h : ContDiff ℝ 1 M) (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet (cofactorField M) ω s i = adj (angularJet M ω s i) := by
  have hq : skyBlock quarter ω s = Matrix2x2.J := cross_block ω
  rw [cofactorField, product_jet (product_smooth quarter_smooth (transpose_smooth h))
    (transpose_smooth quarter_smooth), product_jet quarter_smooth (transpose_smooth h),
    transpose_jet h, transpose_jet quarter_smooth, quarter_jet, transpose_block quarter, hq,
    Matrix.zero_mul, zero_add, Matrix.transpose_zero, Matrix.mul_zero, add_zero, adj_turn]

end Angular


end

end NullPenrose.ShearedFit
