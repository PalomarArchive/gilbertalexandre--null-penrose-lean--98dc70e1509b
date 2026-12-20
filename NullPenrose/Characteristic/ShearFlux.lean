module

public import NullPenrose.Characteristic.ShearPrice
public import NullPenrose.Characteristic.ShearedWeighted

/-!
# Matching radial and angular work terms

The cofactor appears both in the radial difference equation and in
the angular divergence. This identification makes the endpoint and
integrability statements independent of the polar chart.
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

open Optics Polar Screen

namespace Tilt

lemma flux_dot {U : Fin 2 → V3} {x : V3} {A : Endo} {M : M2}
    (h : Frame (U 0) (U 1) x) (hA : Represents U x A M) (q : ℝ) (v : V3)
    {b : V3} (hb : b ⬝ᵥ x = 0) :
    flux x A q v ⬝ᵥ b = project U v ⬝ᵥ P M (project U b) / q := by
  rw [h.dot_eq, hb, mul_zero, add_zero, flux_component h hA, flux_component h hA]
  simp [project, P, adj, dotProduct, Fin.sum_univ_two]
  ring

variable (S : Physical) (ω : ℝ × ℝ) {b : V3} {s : ℝ}

lemma area (hs : s ∈ Icc 0 (S.X ω).T) :
    S.q (s,nVec ω.1 ω.2) = (S.X ω).ρ s := (S.q_det ω hs).trans (det_E _ _)

lemma angular_pair (hs : s ∈ Icc 0 (S.X ω).T) (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    S.fitted.H (s,nVec ω.1 ω.2) ⬝ᵥ b =
      L (S.d ω s) ⬝ᵥ P (E (S.X ω) s) (project (axes ω) b) / (S.X ω).ρ s := by
  have h := flux_dot (axes_frame ω) (S.realize ω s hs)
    (S.q (s,nVec ω.1 ω.2)) (Screen.columns S.C (s,nVec ω.1 ω.2)) hb
  erw [area S ω hs, ← project_tangent (axes_frame ω) (Screen.columns _ _),
    S.columns_eq ω s] at h
  change flux _ _ (S.q (s,nVec ω.1 ω.2)) _ ⬝ᵥ b = _
  rw [area S ω hs]
  exact h

lemma torsion_pair (hs : s ∈ Icc 0 (S.X ω).T) (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    S.fitted.J S.fitted.torsion (s,nVec ω.1 ω.2) ⬝ᵥ b =
      P (E (S.X ω) s) (components S.W ω s) ⬝ᵥ
        P (E (S.X ω) s) (project (axes ω) b) / (S.X ω).ρ s := by
  have h := flux_dot (axes_frame ω) (S.realize ω s hs)
    (S.q (s,nVec ω.1 ω.2))
    (Screen.trans (S.C (s,nVec ω.1 ω.2)) (tproj (nVec ω.1 ω.2) (S.W s (nVec ω.1 ω.2)))) hb
  erw [area S ω hs, ← project_tangent (axes_frame ω) (Screen.trans _ _),
    S.weight_eq ω hs] at h
  change flux _ _ (S.q (s,nVec ω.1 ω.2)) _ ⬝ᵥ b = _
  rw [area S ω hs]
  exact h

lemma square_pair (hs : s ∈ Icc 0 (S.X ω).T) (b : V3) :
    S.hInv (s,nVec ω.1 ω.2) b ⬝ᵥ b =
      P (E (S.X ω) s) (project (axes ω) b) ⬝ᵥ
        P (E (S.X ω) s) (project (axes ω) b) / (S.X ω).ρ s := by
  have h := gram_project S.toPolar ω hs b b
  rw [area S ω hs, gram, det_E] at h
  have hp := (S.X ω).ρ_pos hs.1
  field_simp at h ⊢
  exact h

lemma work_eq (hs : s ∈ Icc 0 (S.X ω).T) (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    work S ω (project (axes ω) b) s =
      S.fitted.H (s,nVec ω.1 ω.2) ⬝ᵥ b +
        S.fitted.J S.fitted.torsion (s,nVec ω.1 ω.2) ⬝ᵥ b := by
  rw [angular_pair S ω hs hb, torsion_pair S ω hs hb, work, Physical.plusForm,
    add_dotProduct, add_div]

lemma primitive_eq (hs : s ∈ Icc 0 (S.X ω).T) (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    primitive S ω (project (axes ω) b) s =
      s * (S.fitted.H (s,nVec ω.1 ω.2) ⬝ᵥ b -
        S.fitted.J S.fitted.torsion (s,nVec ω.1 ω.2) ⬝ᵥ b) +
      (s - s^2 * (expansion (S.X ω) s).trace / 2) *
        (S.hInv (s,nVec ω.1 ω.2) b ⬝ᵥ b) := by
  rw [angular_pair S ω hs hb, torsion_pair S ω hs hb, square_pair S ω hs, primitive, num,
    Physical.derivativeForm, sub_dotProduct]
  ring

lemma H_cont : Continuous (fun s => S.fitted.H (s,nVec ω.1 ω.2)) :=
  S.fitted_smooth.H_C1.continuous.comp (continuous_id.prodMk continuous_const)

lemma J_cont : Continuous (fun s => S.fitted.J S.fitted.torsion (s,nVec ω.1 ω.2)) :=
  S.fitted_smooth.J_C1.continuous.comp (continuous_id.prodMk continuous_const)

lemma primitive_cont (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    ContinuousOn (primitive S ω (project (axes ω) b)) (Icc 0 (S.X ω).T) := by
  have h₁ := (H_cont S ω).dotProduct (continuous_const (y := b))
  have h₂ := (J_cont S ω).dotProduct (continuous_const (y := b))
  have h₃ := (trace_cont (S.X ω)).mono (Icc_subset_Ici_self :
    Icc 0 (S.X ω).T ⊆ Ici 0)
  have h₄ : Continuous fun s => S.hInv (s,nVec ω.1 ω.2) b ⬝ᵥ b :=
    ((S.hInv_C2.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).dotProduct continuous_const
  exact (((continuous_id.mul (h₁.sub h₂)).continuousOn).add
    ((continuousOn_id.sub (((continuousOn_id.pow 2).mul h₃).div_const 2)).mul
      h₄.continuousOn)).congr fun _ hs => primitive_eq S ω hs hb

lemma work_integral (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    IntervalIntegrable (work S ω (project (axes ω) b)) volume 0 (S.X ω).T ∧
    (∫ s in (0:ℝ)..(S.X ω).T, work S ω (project (axes ω) b) s) =
      S.fitted.bulk (nVec ω.1 ω.2) ⬝ᵥ b := by
  have h₁ := (H_cont S ω).dotProduct (continuous_const (y := b))
  have h₂ := (J_cont S ω).dotProduct (continuous_const (y := b))
  have he : EqOn (work S ω (project (axes ω) b)) (fun s =>
      S.fitted.H (s,nVec ω.1 ω.2) ⬝ᵥ b +
      S.fitted.J S.fitted.torsion (s,nVec ω.1 ω.2) ⬝ᵥ b) (uIcc 0 (S.X ω).T) := by
    rw [uIcc_of_le (S.X ω).hT.le]
    exact fun _ hs => work_eq S ω hs hb
  constructor
  · exact (ContinuousOn.congr (h₁.add h₂).continuousOn he).intervalIntegrable
  · rw [intervalIntegral.integral_congr he, intervalIntegral.integral_add
      (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      ← integral_dot ((H_cont S ω).intervalIntegrable _ _),
      ← integral_dot ((J_cont S ω).intervalIntegrable _ _), ← add_dotProduct, S.graph]
    rfl

lemma P_end (X : ShearRay) (p : Plane) : P (E X X.T) p = (X.T + X.u) • p := by
  ext i
  fin_cases i <;> simp [P, E, ofPM, X.α_T, X.β_T]

lemma square_end (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    S.hInv ((S.X ω).T,nVec ω.1 ω.2) b ⬝ᵥ b = b ⬝ᵥ b := by
  have hr := (S.X ω).hTu
  rw [square_pair S ω ⟨(S.X ω).hT.le, le_rfl⟩, P_end, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← project_dot (axes_frame ω) hb, (S.X ω).ρ_tail le_rfl]
  field_simp

lemma seam_difference {K : FittedMomentumCone} (h : Smooth K.T K.u K.D K.fields)
    (θ φ : ℝ) (hb : b ⬝ᵥ nVec θ φ = 0) :
    let x := nVec θ φ
    K.H (K.T x,x) ⬝ᵥ b - K.J K.torsion (K.T x,x) ⬝ᵥ b =
      (K.du x ⬝ᵥ b) / K.R x - K.traceW x ⬝ᵥ b := by
  have ht := K.data.trace_tangent (θ,φ) hb
  dsimp only at ht ⊢
  rw [sub_dotProduct] at ht
  rw [h.H_seam θ φ hb, K.J_seam _ θ φ hb, FittedMomentumCone.traceW,
    tproj_dot_tan hb, FittedMomentumCone.torsion]
  have hr := K.R_pos (nVec θ φ)
  field_simp
  linarith

lemma primitive_zero :
    primitive S ω (project (axes ω) b) 0 = 0 := by simp [primitive, num]

lemma primitive_end (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0) :
    let x := nVec ω.1 ω.2
    let T := S.T x
    let u := S.u x
    primitive S ω (project (axes ω) b) (S.X ω).T =
      T * ((tgrad S.u x ⬝ᵥ b) / (T + u) - S.outerTrace x ⬝ᵥ b) +
        T * u / (T + u) * (b ⬝ᵥ b) := by
  have h := seam_difference S.fitted_smooth ω.1 ω.2 hb
  dsimp only at h ⊢
  rw [primitive_eq S ω ⟨(S.X ω).hT.le, le_rfl⟩ hb, square_end S ω hb, trace_end,
    S.graph, S.radius]
  change _ * (S.fitted.H (S.fitted.T _,_) ⬝ᵥ b -
    S.fitted.J S.fitted.torsion (S.fitted.T _,_) ⬝ᵥ b) + _ = _
  rw [h, S.fitted.R_eq, FittedMomentumCone.traceW, tproj_dot_tan hb]
  let x := nVec ω.1 ω.2
  have hr : 0 < S.T x + S.u x := by
    rw [show S.T x = (S.X ω).T from (S.graph ω).symm,
      show S.u x = (S.X ω).u from (S.radius ω).symm]
    exact (S.X ω).hTu
  change S.T x * ((tgrad S.u x ⬝ᵥ b) / (S.T x + S.u x) -
    S.tail (S.T x) x ⬝ᵥ b) + _ = _
  rw [S.tail_at_graph]
  dsimp only [x] at hr ⊢
  field_simp
  ring

theorem integral_variation (hb : b ⬝ᵥ nVec ω.1 ω.2 = 0)
    (hi : IntervalIntegrable (tiltedCost S ω (project (axes ω) b)) volume 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    let T := S.T x
    let u := S.u x
    (∫ s in (0:ℝ)..(S.X ω).T, tiltedCost S ω (project (axes ω) b) s) =
      (∫ s in (0:ℝ)..(S.X ω).T, S.cost ω s) +
        T * ((tgrad S.u x ⬝ᵥ b) / (T + u) - S.outerTrace x ⬝ᵥ b) +
        T * u / (T + u) * (b ⬝ᵥ b) - S.fitted.bulk x ⬝ᵥ b := by
  have hi₀ := S.cost_integrable ω
  obtain ⟨hw, hw'⟩ := work_integral S ω hb
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (S.X ω).hT.le
    (primitive_cont S ω hb) (fun s hs => primitive_deriv S ω (project (axes ω) b) hs)
    (hw.add (hi.sub hi₀))
  rw [intervalIntegral.integral_add hw (hi.sub hi₀), intervalIntegral.integral_sub hi hi₀,
    hw', primitive_zero, primitive_end S ω hb] at h
  dsimp only at h ⊢
  linarith

end Tilt

end

end NullPenrose.ShearedFit
