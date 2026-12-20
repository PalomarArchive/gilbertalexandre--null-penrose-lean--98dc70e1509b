module

public import NullPenrose.ShearedComplete.ScreenTensor

/-!
# Closed-segment optical regularity

The positive area-density extension permits global smooth representatives
for both optical maps. Their tangent blocks identify the actual interior
derivative and its one-sided values at both endpoints.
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

def radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Base → F) (z : Base) : F := fderiv ℝ f z (1,0)

lemma radial_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Base → F} {s : ℝ} {x : V3} (hf : DifferentiableAt ℝ f (s,x)) :
    HasDerivAt (fun t => f (t,x)) (radial f (s,x)) s := by
  have ht : HasDerivAt (fun t => (t,x)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  exact hf.hasFDerivAt.comp_hasDerivAt s ht

lemma radial_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Base → F} (hf : ContDiff ℝ 1 f) : Continuous (radial f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma radial_C1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Base → F} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (radial f) :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma close_eq {f g : ℝ → ℝ} {T : ℝ} (ht : 0 < T) (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (h : EqOn f g (Ioo 0 T)) :
    EqOn f g (Icc 0 T) :=
  h.of_subset_closure hf hg Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])

lemma block_radial {M : Base → Endo} (hM : ContDiff ℝ 1 M) (U : Fin 2 → V3)
    {x : V3} {s : ℝ} (i j : Fin 2) :
    HasDerivAt (fun t => block U (M (t,x)) i j) (block U (radial M (s,x)) i j) s := by
  have h := (radial_deriv (hM.differentiable one_ne_zero (s,x))).clm_apply
    (hasDerivAt_const s (U j))
  exact (hasDerivAt_dot h (hasDerivAt_const s (U i))).congr_deriv (by simp [block])

lemma block_radial_eq {M : Base → Endo} (hM : ContDiff ℝ 1 M) {U : Fin 2 → V3}
    {x : V3} {T : ℝ} (ht : 0 < T) {B D : ℝ → M2}
    (he : ∀ s ∈ Icc 0 T, block U (M (s,x)) = B s)
    (hd : ∀ s ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => B t i j) (D s i j) s)
    (hc : ∀ i j, ContinuousOn (fun s => D s i j) (Icc 0 T)) :
    ∀ s ∈ Icc 0 T, block U (radial M (s,x)) = D s := by
  intro s hs
  ext i j
  have hm := (radial_cont hM).comp (continuous_id.prodMk (continuous_const (y := x)))
  have h1 : Continuous (fun t => block U (radial M (t,x)) i j) :=
    (hm.clm_apply continuous_const).dotProduct continuous_const
  refine close_eq ht h1.continuousOn (hc i j) (fun t ht' => ?_) hs
  exact (block_radial (x := x) hM U i j).unique
    ((hd t ht' i j).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ht')
      (fun z hz => congrArg (fun m : M2 => m i j) (he z (Ioo_subset_Icc_self hz)))))


lemma det_E (X : ShearRay) (s : ℝ) : (E X s).det = X.ρ s := by
  rw [E, Matrix2x2.det_eq, GeneralCoframeReduction.plus_ofPM,
    GeneralCoframeReduction.minus_ofPM]
  rfl

def inverse (M : M2) : M2 := M.det⁻¹ • adj M

lemma inverse_right (M : M2) (hm : M.det ≠ 0) : M * inverse M = 1 := by
  have hh : M * adj M = M.det • (1 : M2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, adj, Matrix.det_fin_two,
      Fin.sum_univ_two] <;> ring
  rw [inverse, Matrix.mul_smul, hh, smul_smul, inv_mul_cancel₀ hm, one_smul]

lemma inverse_left (M : M2) (hm : M.det ≠ 0) : inverse M * M = 1 := by
  have hh : adj M * M = M.det • (1 : M2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, adj, Matrix.det_fin_two,
      Fin.sum_univ_two] <;> ring
  rw [inverse, Matrix.smul_mul, hh, smul_smul, inv_mul_cancel₀ hm, one_smul]

namespace Polar

variable (S : Polar)

def C : Base → Endo := S.fittedOptics.C
def q : Base → ℝ := S.fittedOptics.q
def Eamb (z : Base) : Endo := adjugate z.2 (S.C z)
def inv (z : Base) : Endo := (1 / S.q z) • tangentPart z.2 (S.C z)
def velocity (z : Base) : Endo := tangentPart z.2 (radial S.Eamb z)
def A (z : Base) : Endo := (S.velocity z).comp (S.inv z)
def B (z : Base) : Endo := (S.inv z).comp (S.velocity z)
def hInv (z : Base) : Endo :=
  (1 / S.q z) • tangentPart z.2 ((S.C z).comp (dual (S.C z)))

lemma q_pos (z : Base) : 0 < S.q z := S.fittedOptics.q_pos z

lemma C_C2 : ContDiff ℝ 2 S.C :=
  ((contDiff_fst.add (S.delay.comp contDiff_snd)).smul contDiff_const).add
    (((S.time.comp contDiff_snd).sub contDiff_fst).smul S.smooth)

lemma q_C2 : ContDiff ℝ 2 S.q :=
  contDiff_const.mul (contDiff_Fid.comp ((Screen.det_smooth contDiff_snd S.C_C2).div_const _))

lemma Eamb_C2 : ContDiff ℝ 2 S.Eamb := smooth_adjugate contDiff_snd S.C_C2

lemma inv_C2 : ContDiff ℝ 2 S.inv :=
  (contDiff_const.div S.q_C2 (fun z => (S.q_pos z).ne')).smul
    (smooth_tangentPart contDiff_snd S.C_C2)

lemma velocity_C1 : ContDiff ℝ 1 S.velocity :=
  smooth_tangentPart contDiff_snd (radial_C1 S.Eamb_C2)

lemma A_C1 : ContDiff ℝ 1 S.A :=
  S.velocity_C1.clm_comp (S.inv_C2.of_le (by norm_num))

lemma B_C1 : ContDiff ℝ 1 S.B :=
  (S.inv_C2.of_le (by norm_num)).clm_comp S.velocity_C1

lemma B_dual_C1 : ContDiff ℝ 1 (fun z => dual (S.B z)) := smooth_dual S.B_C1

lemma hInv_C2 : ContDiff ℝ 2 S.hInv :=
  (contDiff_const.div S.q_C2 (fun z => (S.q_pos z).ne')).smul
    (smooth_tangentPart contDiff_snd (S.C_C2.clm_comp (smooth_dual S.C_C2)))

variable {x : V3} {s : ℝ}

lemma inv_tan (hx : x ∈ S2) (s : ℝ) (v : V3) : S.inv (s,x) v ⬝ᵥ x = 0 := by
  simp [inv, tangentPart_apply, smul_dotProduct, tproj_tangent hx]

lemma velocity_tan (hx : x ∈ S2) (s : ℝ) (v : V3) : S.velocity (s,x) v ⬝ᵥ x = 0 :=
  tproj_tangent hx _

lemma B_tan (hx : x ∈ S2) (s : ℝ) (v : V3) : S.B (s,x) v ⬝ᵥ x = 0 := S.inv_tan hx s _

lemma hInv_tan (hx : x ∈ S2) (s : ℝ) (v : V3) : S.hInv (s,x) v ⬝ᵥ x = 0 := by
  simp [hInv, tangentPart_apply, smul_dotProduct, tproj_tangent hx]

variable (ω : ℝ × ℝ)

lemma q_eq (hs : s ∈ Icc 0 (S.X ω).T) : S.q (s,nVec ω.1 ω.2) = (S.X ω).r s ^ 2 := by
  rw [q, S.fittedOptics.q_eq ω hs]
  exact congrArg (fun r : ℝ => r ^ 2) (S.comparison_radius _ ω s)

lemma block_E (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (S.Eamb (s,nVec ω.1 ω.2)) = E (S.X ω) s := by
  rw [Eamb, block_adjugate (axes_frame ω)]
  exact (congrArg adj (S.realize ω s hs).matrix).trans (adj_adj _)

lemma block_velocity (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (S.velocity (s,nVec ω.1 ω.2)) = E₁ (S.X ω) s := by
  rw [velocity, block_tangentPart (axes_frame ω)]
  exact block_radial_eq (S.Eamb_C2.of_le (by norm_num)) (S.X ω).hT
    (fun _ h => S.block_E ω h)
    (fun t ht => NonzeroImpactRay.hasDerivAt_ofPM ((S.X ω).hα t ht.1.le)
      ((S.X ω).hβ t ⟨ht.1.le,ht.2⟩))
    (NonzeroImpactRay.continuousOn_ofPM ((S.X ω).hα₁c.mono Icc_subset_Ici_self)
      (S.X ω).hβ₁c) _ hs


lemma q_det (hs : s ∈ Icc 0 (S.X ω).T) :
    S.q (s,nVec ω.1 ω.2) = (E (S.X ω) s).det := by
  rw [S.q_eq ω hs, (S.X ω).r_sq hs.1, det_E]

lemma block_inv (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (S.inv (s,nVec ω.1 ω.2)) = inverse (E (S.X ω) s) := by
  rw [inv, block_smul, block_tangentPart (axes_frame ω), S.q_det ω hs, one_div]
  exact congrArg (fun M => (E (S.X ω) s).det⁻¹ • M) (S.realize ω s hs).matrix

lemma block_A (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (S.A (s,nVec ω.1 ω.2)) = expansion (S.X ω) s := by
  rw [A, block_comp (axes_frame ω) _ _ (fun _ => S.inv_tan (nVec_dot_self _ _) _ _),
    S.block_inv ω hs, S.block_velocity ω hs, inverse, Matrix.mul_smul]
  rfl

lemma block_B (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (S.B (s,nVec ω.1 ω.2)) = inverse (E (S.X ω) s) * E₁ (S.X ω) s := by
  rw [B, block_comp (axes_frame ω) _ _ (fun _ => S.velocity_tan (nVec_dot_self _ _) _ _),
    S.block_inv ω hs, S.block_velocity ω hs]

lemma block_B_dual (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (dual (S.B (s,nVec ω.1 ω.2))) = (inverse (E (S.X ω) s) * E₁ (S.X ω) s)ᵀ := by
  rw [block_dual, S.block_B ω hs]

lemma block_hInv (hs : s ∈ Icc 0 (S.X ω).T) :
    block (axes ω) (S.hInv (s,nVec ω.1 ω.2)) =
      (1 / (E (S.X ω) s).det) • (adj (E (S.X ω) s) * (adj (E (S.X ω) s))ᵀ) := by
  have h : Represents (axes ω) (nVec ω.1 ω.2) (S.C (s,nVec ω.1 ω.2)) (E (S.X ω) s) :=
    S.realize ω s hs
  rw [hInv, block_smul, block_tangentPart (axes_frame ω), block_comp (axes_frame ω) _ _
    (fun i => (dual_dot _ _ _).trans (h.normal i)), block_dual, h.matrix, S.q_det ω hs]

end Polar


end

end NullPenrose.ShearedFit
