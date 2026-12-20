module

public import NullPenrose.Characteristic.SkyChain

/-!
# Transformation of the relative Cartan connection

The two occurrences of the skew connection in the covariant angular
derivative cancel the redshift gradient up to the coframe applied to
that gradient. The radial term is the cofactor of the velocity.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open Screen Optics

namespace Observer

variable (O : Observer)

lemma rotation_sum {a c u : V3} (h : Frame a c u) (M : Endo) {z : V3} (hz : z ⬝ᵥ u = 0) :
    O.rotation u a M z a + O.rotation u c M z c =
      (O.b u ⬝ᵥ z) * (M a ⬝ᵥ a + M c ⬝ᵥ c) - M (O.b u) ⬝ᵥ z := by
  have hz' := h.dot_eq (M (O.b u)) z
  rw [hz, mul_zero, add_zero] at hz'
  have hb := h.dot_eq (M z) (O.b u)
  rw [O.btan h.hxx, mul_zero, add_zero] at hb
  simp only [rotation, Q, map_sub, map_smul, sub_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, h.hu, h.hv,
    dotProduct_comm a z, dotProduct_comm c z, hb, hz']
  ring

lemma rotation_matrix {V : Fin 2 → V3} {u : V3} {M : Endo} {A : M2}
    (h : Frame (V 0) (V 1) u) (hM : Represents V u M A) (i : Fin 2) :
    O.rotation u (V 0) M (V i) (V 0) + O.rotation u (V 1) M (V i) (V 1) =
      (A *ᵥ project V (O.b u)) i := by
  rw [O.rotation_sum h M (tangent h i), hM.entries, hM.entries, hM.components h]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, project, adj] <;> ring

lemma radial_pair {V : Fin 2 → V3} {u : V3} (h : Frame (V 0) (V 1) u) (M : Endo) (z : V3) :
    (O.b u ⬝ᵥ V 0) * (M z ⬝ᵥ V 0) + (O.b u ⬝ᵥ V 1) * (M z ⬝ᵥ V 1) =
      M z ⬝ᵥ O.b u := by
  rw [dotProduct_comm (M z) (O.b u), h.dot_eq (O.b u) (M z), O.btan h.hxx, zero_mul, add_zero]

variable (S : Polar) (ω : ℝ × ℝ)

lemma radial_matrix {s : ℝ} (hs : s ∈ Ioo 0 (S.X ω).T) (i : Fin 2) :
    radial S.C (s,n ω) (axes ω i) ⬝ᵥ O.b (n ω) =
      P (E₁ (S.X ω) s) (project (axes ω) (O.b (n ω))) i := by
  have hc := radial_deriv (S.C_C2.differentiable (by norm_num) (s,n ω))
  have hd := hasDerivAt_dot (hc.clm_apply (hasDerivAt_const s (axes ω i)))
    (hasDerivAt_const s (O.b (n ω)))
  rw [map_zero, add_zero, dotProduct_zero, add_zero] at hd
  have hp := hasDerivAt_pi.mp (p_deriv hs (project (axes ω) (O.b (n ω)))) i
  rw [← p_deriv_algebra (symmetric (Ioo_subset_Icc_self hs)),
    velocity _ _ hs.1.le] at hp
  refine hd.unique (hp.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  have he := trans_component (axes_frame ω) (S.realize ω t (Ioo_subset_Icc_self ht)) (O.b (n ω)) i
  change Screen.trans _ (tproj (n ω) _) ⬝ᵥ _ = _ at he
  rw [trans_dot, tproj, O.btan (n_unit _), zero_smul, sub_zero] at he
  exact he

def shift (ω : ℝ × ℝ) := project (axes ω) (O.b (n ω))

theorem column_eq {s : ℝ} (hs : s / O.f (n ω) ∈ Ioo 0 (S.X ω).T) (i : Fin 2) :
    let t := s / O.f (n ω)
    let u := n ω
    Screen.columns (O.polar S).C (s,O.y u) ⬝ᵥ O.U u (axes ω i) =
      O.f u ^ 2 * (L (S.d ω t) i + Tilt.angular (S.X ω) (O.shift ω) t i) := by
  let t := s / O.f (n ω)
  have h : Frame (axes ω 0) (axes ω 1) (n ω) := axes_frame ω
  have h' : Frame (O.U (n ω) (axes ω 0)) (O.U (n ω) (axes ω 1)) (O.y (n ω)) :=
    Lift.frame O.unit O.t h
  have hM : Represents (axes ω) (n ω) (S.C (t,n ω)) (E (S.X ω) t) :=
    S.realize ω t (Ioo_subset_Icc_self hs)
  have hd (j : Fin 2) (hj : axes ω j ⬝ᵥ axes ω j = 1) :=
    O.derivative_coframe S s h.hxx (tangent h j) hj (tangent h i) (tangent h j)
      (hM.normal j) (hM.tangent i)
  have hr := O.rotation_matrix h hM i
  have hb := O.radial_pair h (radial S.C (t,n ω)) (axes ω i)
  rw [O.radial_matrix S ω hs] at hb
  have hL : Screen.columns S.C (t,n ω) ⬝ᵥ axes ω i = L (S.d ω t) i :=
    columns_jet S.C_C2 t h i
  rw [columns_eq _ t h] at hL
  dsimp only
  rw [columns_eq _ _ h', hd 0 h.hu, hd 1 h.hv]
  simp only [Tilt.angular, shift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [t] at hr hb hL
  linear_combination (O.f (n ω))^2 * hL + (O.f (n ω))^2 * hr -
    ((O.f (n ω))^2 * (s / O.f (n ω))) * hb

theorem L_eq (η : ℝ × ℝ) {s : ℝ} (hs : s ∈ Ioo 0 ((O.polar S).X η).T) :
    let ω := O.source η
    let t := s / O.factor η
    L ((O.polar S).d η s) =
      O.factor η ^ 2 • Turn.vec (O.angle η) (L (S.d ω t) + Tilt.angular (S.X ω) (O.shift ω) t) := by
  let ω := O.source η
  let V := Screen.columns (O.polar S).C (s,O.y (n ω))
  have hp : project (axes η) V = L ((O.polar S).d η s) := by
    unfold V ω
    rw [O.y_eq]
    exact funext fun i => columns_jet (O.polar S).C_C2 s (axes_frame η) i
  have hq : project (axes ω) (dual (O.U (n ω)) V) =
      O.factor η ^ 2 • (L (S.d ω (s / O.factor η)) +
        Tilt.angular (S.X ω) (O.shift ω) (s / O.factor η)) := by
    ext i
    rw [project, dual_dot, dotProduct_comm]
    exact O.column_eq S ω (O.interior S η hs) i
  dsimp only
  rw [← hp, ← Turn.vec_smul, ← hq, ← Turn.project_basis]
  ext i
  rw [project, project, dual_dot, dotProduct_comm V, O.axes_eq]

end Observer

end

end NullPenrose.ShearedFit
