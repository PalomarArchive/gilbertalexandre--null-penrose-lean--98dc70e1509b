module

public import NullPenrose.ShearedComplete.WitnessCoframe
public import NullPenrose.ShearedComplete.LawEquivalence

/-!
# A fitted cone satisfying the two physical momentum equations

On the simultaneous sheared witness we use the actual normalized current of the diagonal
calculation. Its physical connection is the ambient covector `W = Eᵀ 𝔴 / r`.
Both components of the coordinate momentum law, including those at the poles, follow
by the equivalence with the vector-valued moving-frame law.
-/

@[expose] public section

namespace NullPenrose.ShearedComplete.ShearedWitness

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedComplete.Diag
open NullPenrose.NonzeroImpactWitness (nVec_two)
open NullPenrose.GeneralCoframeReduction (ofPM)

/-- The numerator of the normalized current in ambient coordinates. -/
def flux (s : ℝ) (x : V3) : V3 :=
  let H := ph (uW x) (μSky x)
  let Λ := (κSky x * -(1 / 4 * x 2)) • bW x
  bW x + (2 * H 0 - H s) • skyGradient uW x + (H s * pp s - 2 * P2 (μSky x) s) • Λ

def connectionSky (s : ℝ) (x : V3) : V3 :=
  (ph (uW x) (μSky x) s * (s + uW x))⁻¹ • flux s x

/-- These data have nonzero null focusing. The other three matter components vanish. -/
def physical : Fields where
  W := connectionSky
  Wout := connectionSky
  Jm := fun _ _ => 0
  e := fun _ _ => 0

lemma connection_continuous :
    Continuous fun p : ℝ × (ℝ × ℝ) => connectionSky (max p.1 0) (nVec p.2.1 p.2.2) := by
  let X (p : ℝ × (ℝ × ℝ)) := nVec p.2.1 p.2.2
  let t (p : ℝ × (ℝ × ℝ)) := max p.1 0
  have hx : Continuous X := continuous_nVec.comp continuous_snd
  have ht : Continuous t := continuous_fst.max continuous_const
  have hμ := continuous_μSky.comp hx
  have hb := hb1.continuous.comp hx
  have hu := contDiff_uW.continuous.comp hx
  have hh : Continuous fun p => ph (uW (X p)) (μSky (X p)) (t p) :=
    (ht.add hu).sub (hμ.mul (continuous_pp.comp ht))
  have hh0 : Continuous fun p => ph (uW (X p)) (μSky (X p)) 0 :=
    (continuous_const.add hu).sub (hμ.mul continuous_const)
  have hm := ZeroImpact.continuous_hm.comp ht
  have hp : Continuous fun p => P2 (μSky (X p)) (t p) :=
    ((continuous_const.sub (hm.pow 3)).div_const 3).add
      ((hμ.mul (continuous_const.sub (hm.pow 4))).div_const 2)
  have hΛ : Continuous fun p => (κSky (X p) * -(1 / 4 * X p 2)) • bW (X p) :=
    ((continuous_κSky.comp hx).mul
      (continuous_const.mul ((continuous_apply 2).comp hx)).neg).smul hb
  have hf : Continuous fun p => flux (t p) (X p) :=
    (hb.add (((continuous_const.mul hh0).sub hh).smul
      ((continuous_skyGradient contDiff_uW).comp hx))).add
      (((hh.mul (continuous_pp.comp ht)).sub (continuous_const.mul hp)).smul hΛ)
  exact ((hh.mul (ht.add hu)).inv₀ (fun p =>
    let hpos := phSky_pos (le_max_right p.1 0) (nVec_dot_self p.2.1 p.2.2)
    (mul_pos hpos.1 hpos.2).ne')).smul hf

lemma grad_component (θ φ : ℝ) (i : Fin 2) :
    skyGradient uW (nVec θ φ) ⬝ᵥ ehat bW θ φ i = graphCoframe.slopeU (θ, φ) i := by
  rw [skyGradient_nVec]
  change gradS uW θ φ ⬝ᵥ ehat bW θ φ i = fderiv ℝ uW (nVec θ φ) (ehat bW θ φ i)
  fin_cases i <;> simp [gradS, ehat, dotProduct_add, dotProduct_smul, add_dotProduct,
    smul_dotProduct, eθ_dot_self, eφ_dot_self, eθ_dot_eφ,
    dotProduct_comm (eφ _ _) (eθ _ _)]

/-- Scalar flux in the adapted direction. -/
def radialFlux (ω : ℝ × ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (sqS bW ω.1 ω.2) + (2 * h ω 0 - h ω s) * along ω +
    (h ω s * pp s - 2 * P2 (μSky (nVec ω.1 ω.2)) s) * extra ω

lemma flux_components (ω : ℝ × ℝ) (s : ℝ) :
    project (ehat bW ω.1 ω.2) (flux s (nVec ω.1 ω.2)) = ![radialFlux ω s, 0] := by
  have h0 : bW (nVec ω.1 ω.2) ⬝ᵥ ehat bW ω.1 ω.2 0 = Real.sqrt (sqS bW ω.1 ω.2) := by
    rw [bW_hat, smul_dotProduct, ehat_dot]; simp
  have h1 : bW (nVec ω.1 ω.2) ⬝ᵥ ehat bW ω.1 ω.2 1 = 0 := by
    rw [bW_hat, smul_dotProduct, ehat_dot]; simp
  funext i
  fin_cases i <;> simp [project, flux, radialFlux, h, along, extra, add_dotProduct,
    smul_dotProduct, h0, h1, nVec_two, grad_component, (slope_orth ω).1]

lemma w_components (ω : ℝ × ℝ) (s : ℝ) :
    physical.w graphCoframe ω s = ![radialFlux ω s / (h ω s * σ ω s), 0] := by
  have he : physical.w graphCoframe ω s =
      project (ehat bW ω.1 ω.2) (connectionSky s (nVec ω.1 ω.2)) := by
    unfold Fields.w
    split <;> rfl
  rw [he]
  have he' : project (ehat bW ω.1 ω.2) (connectionSky s (nVec ω.1 ω.2)) =
      (h ω s * σ ω s)⁻¹ • project (ehat bW ω.1 ω.2) (flux s (nVec ω.1 ω.2)) := by
    funext i
    exact smul_dotProduct _ _ _
  rw [he', flux_components]
  ext i
  fin_cases i <;> simp [div_eq_mul_inv, mul_comm]

lemma P_components (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P (frame (graphCoframe.ray ω) s) (physical.w graphCoframe ω s) =
      ![radialFlux ω s / h ω s, 0] := by
  have hp := σ_pos ω hs
  have hh := h_pos ω hs
  change P (frame (witness.ray ω) s) _ = _
  rw [w_components, witness_frame]
  ext i
  fin_cases i <;> simp [P]
  field_simp

lemma optical_eq (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    optical (graphCoframe.ray ω) s = !![h₁ ω s / h ω s, 0; 0, 1 / σ ω s] := by
  let N := witness.ray ω
  have hD := witness.isDiag ω
  have hx : N.x₁ s 0 = h₁ ω s := by
    rw [x₁_apply, h₁, μSky_nVec]
    unfold N
    rw [hD.hα₁, hD.hβ₁]
    simp [ofPM, witness_κ, witness_b]
    ring
  have hx' : N.x₁ s 1 = 0 := by
    rw [x₁_apply]
    unfold N
    rw [hD.hα₁, hD.hβ₁]
    simp [ofPM]
  have he := frame_optical (witness.ray ω) hs 0
  have hf := frame_optical (witness.ray ω) hs 1
  simp only [witness_frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    zero_add, add_zero, hD.y₁0, hD.y₁1] at he hf
  have hh := (h_pos ω hs).ne'
  have hp := (σ_pos ω hs).ne'
  change optical N s = _
  ext i j
  fin_cases i <;> fin_cases j
  · exact (eq_div_iff hh).mpr (he.1.trans hx)
  · exact (mul_eq_zero.mp (hf.1.trans hx')).resolve_right hp
  · exact (mul_eq_zero.mp he.2).resolve_right hh
  · exact (eq_div_iff hp).mpr hf.2

lemma j_zero (ω : ℝ × ℝ) (s : ℝ) : physical.j graphCoframe ω s = 0 := by
  ext
  simp [Fields.j, project, physical]

lemma flux_deriv (ω : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (radialFlux ω)
      (-h₁ ω s * along ω + (h ω s * (-2 * ZeroImpact.hm s) - h₁ ω s * pp s) * extra ω) s := by
  have hp : HasDerivAt (h ω) (h₁ ω s) s := hasDerivAt_ph _ _ _
  have hpp : HasDerivAt pp (-2 * ZeroImpact.hm s) s := ZeroImpact.hasDerivAt_hm_sq s
  have hd := ((((hp.const_sub (2 * h ω 0)).mul_const (along ω)).const_add
    (Real.sqrt (sqS bW ω.1 ω.2)))).add
    (((hp.mul hpp).sub ((hasDerivAt_P2 (μSky (nVec ω.1 ω.2)) s).const_mul 2)).mul_const
      (extra ω))
  refine hd.congr_deriv ?_
  simp only [h₁]
  ring

lemma w_diff (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    DifferentiableAt ℝ (fun t => physical.w graphCoframe ω t i) s := by
  have hp : HasDerivAt (h ω) (h₁ ω s) s := hasDerivAt_ph _ _ _
  have hσ : HasDerivAt (σ ω) 1 s := (hasDerivAt_id' s).add_const _
  fin_cases i <;> simp only [w_components, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · exact ((flux_deriv ω _).div (hp.mul hσ) (mul_pos (h_pos ω hs) (σ_pos ω hs)).ne').differentiableAt
  · exact differentiableAt_const _

lemma scalar_law (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => along ω + pp t * extra ω - radialFlux ω t / h ω t)
      (h₁ ω s / h ω s * (along ω + pp s * extra ω + radialFlux ω s / h ω s)) s := by
  have hp : HasDerivAt (h ω) (h₁ ω s) s := hasDerivAt_ph _ _ _
  have hpp : HasDerivAt pp (-2 * ZeroImpact.hm s) s := ZeroImpact.hasDerivAt_hm_sq s
  have hh := (h_pos ω hs).ne'
  refine ((((hpp.mul_const (extra ω)).const_add (along ω))).sub
    ((flux_deriv ω s).div hp hh)).congr_deriv ?_
  field_simp
  ring

theorem witnessVectorLaw (ω : ℝ × ℝ) : VectorLaw (graphCoframe.ray ω) (graphCoframe.d ω)
    (physical.w graphCoframe ω) (physical.j graphCoframe ω) := by
  intro s hs _
  refine ⟨graph_differentiable ω s, w_diff ω hs.le, ?_⟩
  intro i
  have h0 : P (frame (graphCoframe.ray ω) s) 0 = 0 := by
    ext i
    fin_cases i <;> simp [P]
  rw [P_components ω hs.le, graph_L, optical_eq ω hs.le, j_zero, h0]
  fin_cases i
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply, Pi.zero_apply, mul_zero, add_zero, sub_zero, Fin.zero_eta]
    refine (scalar_law ω hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t (ht : 0 < t)
    rw [graph_L, P_components ω ht.le]
    rfl
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply, Pi.zero_apply, zero_mul, mul_zero, add_zero, sub_zero, Fin.mk_one]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t (ht : 0 < t)
    rw [graph_L, P_components ω ht.le]
    simp

theorem witnessLaw (ω : ℝ × ℝ) : Law (graphCoframe.ray ω) (graphCoframe.d ω)
    (physical.w graphCoframe ω) (physical.j graphCoframe ω) :=
  (law_iff_vector _ _ _ _).mpr (witnessVectorLaw ω)

theorem admissible : physical.Admissible graphCoframe where
  hW := connection_continuous
  hWout := connection_continuous
  cone ω s _ := by
    rw [j_zero]
    simp [NullConstraints.evF, Fields.energy, physical]
  law := witnessLaw
  trace ω i := by
    have hT : graphCoframe.slopeT ω = 0 := by
      ext
      simp [GraphCoframe.slopeT, graphCoframe]
    rw [hT]
    simp [Fields.outer, Fields.angular, physical]
  he := measurable_const
  end_bound := ⟨0, integrable_zero _ _ _, fun _ _ _ => by
    simp [Fields.energyDensity, Fields.energy, physical]⟩

/-- A physical sheared one-break cone with nonzero impact and both fitting equations
solved. In particular the full pair of angular momentum equations has a solution. -/
def fitted : FittedMomentumCone where
  toGraphCoframe := graphCoframe
  fields := physical
  data := admissible
  p := fun _ => 0
  hp _ _ := le_rfl
  hpc := continuous_const
  ζ := ζW
  fit_mean := fit_mean_W
  fit_plus := fit_plus_W

/-- Reconstruct the normalized connection of the original simultaneous witness from
the same physical one-form that enters the momentum law. -/
lemma current_eq (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P (frame (graphCoframe.ray ω) s) (physical.w graphCoframe ω s) =
      (witness.ray ω).X.r s • project (ehat bW ω.1 ω.2) (witness.w s ω) := by
  have hr := (witness.ray ω).X.r_pos hs
  have hp := h_pos ω hs
  have he : project (ehat bW ω.1 ω.2) (witness.w s ω) =
      (Real.sqrt (h ω s * σ ω s) * h ω s)⁻¹ •
        project (ehat bW ω.1 ω.2) (flux s (nVec ω.1 ω.2)) := by
    rw [← currentSky_nVec]
    funext i
    exact smul_dotProduct _ _ _
  rw [he, ← ray_sq ω hs, Real.sqrt_sq hr.le, flux_components, P_components ω hs]
  ext i
  fin_cases i <;> simp
  field_simp

lemma connection_ne : physical.w graphCoframe (π / 2, 0) 0 ≠ 0 := by
  intro h0
  let ω : ℝ × ℝ := (π / 2, 0)
  have hh : P (frame (graphCoframe.ray ω) 0) (physical.w graphCoframe ω 0) = 0 := by
    rw [show physical.w graphCoframe ω 0 = 0 from h0]
    ext i
    fin_cases i <;> simp [P]
  rw [current_eq _ le_rfl] at hh
  have hz := (smul_eq_zero.mp hh).resolve_left ((witness.ray ω).X.r_pos le_rfl).ne'
  have hd := (hat_frame bW ω.1 ω.2).decomp (witness.w 0 ω)
  have h := congrFun hz 0
  have h' := congrFun hz 1
  simp only [project, Pi.zero_apply] at h h'
  rw [witness_w_tangent, h, h', zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hd
  exact witness_w_ne hd

theorem exists_fitted_sheared_impact : ∃ K : FittedMomentumCone,
    (∃ ω, K.b (nVec ω.1 ω.2) ≠ 0 ∧ (K.ray ω).X.β 0 ≠ 0 ∧
      K.fields.w K.toGraphCoframe ω 0 ≠ 0) ∧
    K.ζ ≠ 0 ∧ K.aC < K.Estar2 := by
  refine ⟨fitted, ⟨(π / 2, 0), ?_, witness_shear, connection_ne⟩,
    witness_ζ_ne, fitted.strict_of_shift witness_ζ_ne⟩
  intro hb
  have hh := bW_dot_eθ (π / 2) 0
  change bW (nVec (π / 2) 0) = 0 at hb
  rw [hb, zero_dotProduct, Real.sin_pi_div_two] at hh
  norm_num at hh

end

end NullPenrose.ShearedComplete.ShearedWitness
