module

public import NullPenrose.ShearedComplete.PolarCurrent
public import NullPenrose.ShearedComplete.LawEquivalence

/-!
# Changing the polar axes and recovering the coordinate momentum equation

The moving-frame divergence and the cofactor current transform as genuine
vectors under rotation. For arbitrary smooth inner fields, the differentiated
difference equation already implies both coordinate momentum equations.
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

namespace Turn

variable (a : ℝ)

lemma basis_frame {U : Fin 2 → V3} {x : V3} (h : Frame (U 0) (U 1) x) :
    Frame (basis a U 0) (basis a U 1) x := by
  simpa [basis] using rotated_frame h (cos_sq_add_sin_sq a)

lemma jet_turn {U : Fin 2 → V3} {x : V3} (h : Frame (U 0) (U 1) x)
    {C : Base → Endo} (hC : ContDiff ℝ 2 C) (s : ℝ) :
    L (Momentum.jet (basis a U) x (fun y => C (s,y))) =
      vec a (L (Momentum.jet U x (fun y => C (s,y)))) := by
  have he : ∀ V : Fin 2 → V3, Frame (V 0) (V 1) x →
      L (Momentum.jet V x (fun y => C (s,y))) = project V (Screen.columns C (s,x)) :=
    fun _ hv => funext fun i => (Screen.columns_jet hC s hv i).symm
  rw [he _ (basis_frame a h), he _ h, project_basis]

lemma ev_eq (M : M2) (v : Plane) (i : Fin 2) :
    NullConstraints.evF M v i = P M v i / M.det := by
  fin_cases i <;> simp [NullConstraints.evF, NullConstraints.tinv, cof, P, div_eq_mul_inv] <;>
    ring

lemma dominant (M : M2) (v : Plane) :
    NullConstraints.evF (matrix a M) (vec a v) 0 ^ 2 +
      NullConstraints.evF (matrix a M) (vec a v) 1 ^ 2 =
    NullConstraints.evF M v 0 ^ 2 + NullConstraints.evF M v 1 ^ 2 := by
  have hd : (matrix a M).det = M.det := det_conj_rot _ _
  simp only [ev_eq, vec_P, hd, div_pow, ← add_div, vec_norm]

lemma vec_deriv {f : ℝ → Plane} {D : Plane} {s : ℝ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (D i) s) (i : Fin 2) :
    HasDerivAt (fun t => vec a (f t) i) (vec a D i) s := by
  fin_cases i
  · simp only [Fin.zero_eta, vec_zero]
    exact ((h 0).const_mul _).add ((h 1).const_mul _)
  · simp only [Fin.mk_one, vec_one]
    exact ((h 0).const_mul _).add ((h 1).const_mul _)

end Turn

lemma jet_smooth {C : Base → Endo} (hC : ContDiff ℝ 2 C)
    (U : Fin 2 → V3) (x : V3) (i j k : Fin 2) :
    ContDiff ℝ 1 (fun s => Momentum.jet U x (fun y => C (s,y)) i j k) := by
  have he : ∀ s, fderiv ℝ (fun y => C (s,y)) x (U i) = fderiv ℝ C (s,x) (0,U i) :=
    fun s => fderiv_slice (hC.differentiable (by norm_num) (s,x)) _
  have hb (u v : Fin 2) :
      ContDiff ℝ 1 (fun s => block U (fderiv ℝ C (s,x) (0,U i)) u v) := by
    have hm := hC.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hc : ContDiff ℝ 1 (fun s => fderiv ℝ C (s,x)) :=
      hm.comp (contDiff_id.prodMk contDiff_const)
    exact contDiff_dot ((hc.clm_apply contDiff_const).clm_apply contDiff_const) contDiff_const
  simp only [Momentum.jet, he]
  fin_cases j <;> fin_cases k
  · exact hb 1 1
  · exact (hb 0 1).neg
  · exact (hb 1 0).neg
  · exact hb 0 0

lemma project_smooth {W : ℝ → V3 → V3} (hw : ContDiff ℝ 1 W.uncurry)
    (U : Fin 2 → V3) (x : V3) (i : Fin 2) :
    ContDiff ℝ 1 (fun s => project U (W s x) i) :=
  contDiff_dot (hw.comp (contDiff_id.prodMk contDiff_const)) contDiff_const

namespace Polar

variable (S : Polar)

lemma jet_turn (a : ℝ) (ω : ℝ × ℝ) (s : ℝ) :
    L (Momentum.jet (Turn.basis a (axes ω)) (nVec ω.1 ω.2) (innerMap S.u S.T S.D s)) =
    Turn.vec a (L (S.d ω s)) :=
  Turn.jet_turn a (axes_frame ω) S.C_C2 s

theorem momentum_of_vector {W Jm : ℝ → V3 → V3} (hw : ContDiff ℝ 1 W.uncurry)
    (h : ∀ ω, ∀ s ∈ Ioo 0 (S.X ω).T, ∀ i,
      HasDerivAt (fun t => L (S.d ω t) i - P (E (S.X ω) t) (components W ω t) i)
        ((expansion (S.X ω) s *ᵥ (L (S.d ω s) + P (E (S.X ω) s) (components W ω s))) i -
          P (E (S.X ω) s) (components Jm ω s) i) s) :
    S.MomentumEquation W Jm := by
  intro ω s hs
  let M := E (S.X ω)
  let A := expansion (S.X ω) s
  let D : Jet := fun i => Matrix.of fun j k => deriv (fun t => S.d ω t i j k) s
  let dA : Jet := fun i => (D i - A * S.d ω s i) * (M s)⁻¹
  have he : (M s).det ≠ 0 := (det_E_pos _ hs.1.le).ne'
  have hm : mixed (M s) A (S.d ω s) dA = D := mixed_inverse he _ _ _
  have hd : ∀ i j k, HasDerivAt (fun t => S.d ω t i j k)
      (mixed (M s) A (S.d ω s) dA i j k) s := by
    rw [hm]
    exact fun i j k => ((jet_smooth S.C_C2 (axes ω) (nVec ω.1 ω.2) i j k).differentiable
      one_ne_zero s).hasDerivAt
  refine ⟨dA, hd, recover_rhs (E := M) (d := S.d ω) (w := components W ω)
    he (expansion_symm hs) (physical_derivative hs) hd ?_ ?_⟩
  · exact fun i => (project_smooth hw (axes ω) (nVec ω.1 ω.2) i).differentiable one_ne_zero s
  · intro i
    have hv := h ω s hs i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv
    exact hv

end Polar


end

end NullPenrose.ShearedFit
