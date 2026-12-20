module

public import NullPenrose.ShearedComplete.RNMotion

/-!
# Translating a sheared characteristic ray past any affine level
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

section Translation

theorem shift_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {v : F} {τ s : ℝ} (h : HasDerivAt f v (τ + s)) :
    HasDerivAt (fun t => f (τ + t)) v s := by
  simpa only [one_smul, Function.comp_def] using h.scomp s ((hasDerivAt_id' s).const_add τ)

variable (X : ShearRay) (τ : ℝ) (hτ : 0 ≤ τ)

/-- Translation before the join transports the full optical data, including
the jump of the first derivative of the antilinear component. -/
def before (h : τ < X.T) (h₀ : 0 ≤ τ) : ShearRay where
  T := X.T - τ
  hT := sub_pos.mpr h
  u := X.u + τ
  hTu := by linarith [X.hTu]
  α := fun s => X.α (τ+s)
  α₁ := fun s => X.α₁ (τ+s)
  α₂ := fun s => X.α₂ (τ+s)
  β := fun s => X.β (τ+s)
  β₁ := fun s => X.β₁ (τ+s)
  β₂ := fun s => X.β₂ (τ+s)
  j := fun s => X.j (τ+s)
  hα := fun _ hs => shift_derivative (X.hα _ (add_nonneg h₀ hs))
  hα₁c := X.hα₁c.comp (continuous_const.add continuous_id).continuousOn
    (fun _ hs => add_nonneg h₀ hs)
  hα₂ := fun _ hs => shift_derivative (X.hα₂ _ ⟨add_pos_of_nonneg_of_pos h₀ hs.1,
    by linarith [hs.2]⟩)
  hβ := fun _ hs => shift_derivative (X.hβ _ ⟨add_nonneg h₀ hs.1,
    by linarith [hs.2]⟩)
  hβc := X.hβc.comp (continuous_const.add continuous_id).continuousOn
    (fun _ hs => ⟨add_nonneg h₀ hs.1,by linarith [hs.2]⟩)
  hβ₁c := X.hβ₁c.comp (continuous_const.add continuous_id).continuousOn
    (fun _ hs => ⟨add_nonneg h₀ hs.1,by linarith [hs.2]⟩)
  hβ₂ := fun _ hs => shift_derivative (X.hβ₂ _ ⟨add_pos_of_nonneg_of_pos h₀ hs.1,
    by linarith [hs.2]⟩)
  hαtail := fun s hs => by rw [X.hαtail _ (by linarith), show τ + s + X.u = s + (X.u + τ) by ring]
  hβtail := fun _ hs => X.hβtail _ (by linarith)
  hβ₁tail := fun _ hs => X.hβ₁tail _ (by linarith)
  hdet := fun _ hs => X.hdet _ (add_nonneg h₀ hs)
  hcof := fun _ hs => X.hcof _ ⟨add_pos_of_nonneg_of_pos h₀ hs.1, by linarith [hs.2]⟩
  htwist := fun _ hs => X.htwist _ ⟨add_pos_of_nonneg_of_pos h₀ hs.1, by linarith [hs.2]⟩
  hjc := X.hjc.comp (continuous_const.add continuous_id).continuousOn
    (fun _ hs => ⟨add_nonneg h₀ hs.1,by linarith [hs.2]⟩)
  hj0 := fun _ => X.hj0 _
  hjtail := fun _ hs => X.hjtail _ (by linarith)

/-- The affine case uses the existing round generator. Its auxiliary subdivision
at one carries no jump and no matter source. -/
def translated (h₀ : 0 ≤ τ) : ShearRay :=
  if h : τ < X.T then before X τ h h₀
  else RoundRay.roundShear (X.u + τ) (by linarith [X.hTu])

include hτ

theorem translated_inner (h : τ < X.T) : translated X τ hτ = before X τ h hτ :=
  dite_eq_left h

theorem translated_outer (h : X.T ≤ τ) :
    translated X τ hτ = RoundRay.roundShear (X.u + τ) (by linarith [X.hTu]) :=
  dite_eq_right h.not_gt

theorem translated_graph (h : τ < X.T) : (translated X τ hτ).T = X.T - τ := by
  rw [translated_inner X τ hτ h]
  rfl

theorem translated_u : (translated X τ hτ).u = X.u + τ := by
  unfold translated
  split <;> rfl

theorem translated_α₂ (hα : ContinuousOn X.α₂ (Icc 0 X.T)) :
    ContinuousOn (translated X τ hτ).α₂ (Icc 0 (translated X τ hτ).T) := by
  rcases lt_or_ge τ X.T with h | h
  · rw [translated_inner X τ hτ h]
    exact hα.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hs => ⟨add_nonneg hτ hs.1, by have ha : _ ≤ X.T - τ := hs.2; linarith⟩)
  · rw [translated_outer X τ hτ h]
    exact continuousOn_const

theorem translated_β₂ (hβ : ContinuousOn X.β₂ (Icc 0 X.T)) :
    ContinuousOn (translated X τ hτ).β₂ (Icc 0 (translated X τ hτ).T) := by
  rcases lt_or_ge τ X.T with h | h
  · rw [translated_inner X τ hτ h]
    exact hβ.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hs => ⟨add_nonneg hτ hs.1, by have ha : _ ≤ X.T - τ := hs.2; linarith⟩)
  · rw [translated_outer X τ hτ h]
    exact continuousOn_const

theorem translated_components {s : ℝ} (hs : 0 ≤ s) :
    (translated X τ hτ).α s = X.α (τ+s) ∧ (translated X τ hτ).β s = X.β (τ+s) := by
  rcases lt_or_ge τ X.T with h | h
  · rw [translated_inner X τ hτ h]
    exact ⟨rfl,rfl⟩
  · rw [translated_outer X τ hτ h, X.hαtail _ (by linarith), X.hβtail _ (by linarith),
      show τ+s+X.u = s+(X.u+τ) by ring]
    exact ⟨rfl,rfl⟩

theorem translated_coframe {s : ℝ} (hs : 0 ≤ s) : E (translated X τ hτ) s = E X (τ+s) := by
  obtain ⟨hα,hβ⟩ := translated_components X τ hτ hs
  rw [E,hα,hβ]
  rfl

theorem translated_radius {s : ℝ} (hs : 0 ≤ s) : (translated X τ hτ).r s = X.r (τ+s) := by
  obtain ⟨hα,hβ⟩ := translated_components X τ hτ hs
  simp only [ShearRay.r, ShearRay.ρ, hα,hβ]

theorem translated_expansion {s : ℝ} (hs : 0 < s) :
    expansion (translated X τ hτ) s = expansion X (τ+s) := by
  rcases lt_or_ge τ X.T with h | h
  · rw [translated_inner X τ hτ h]
    rfl
  · rw [expansion, translated_coframe X τ hτ hs.le, translated_outer X τ hτ h,
      expansion, E₁, E₁, X.α₁_tail (by linarith), X.hβ₁tail _ (by linarith)]
    rfl

theorem translated_focus {s : ℝ} (hs : 0 < s) :
    (translated X τ hτ).j s = X.j (τ+s) := by
  rcases lt_or_ge τ X.T with h | h
  · rw [translated_inner X τ hτ h]
    rfl
  · rw [translated_outer X τ hτ h, X.hjtail _ (by linarith)]
    rfl

theorem translated_ne {s : ℝ} (hs : 0 < s) (ht : s ≠ (translated X τ hτ).T) :
    τ+s ≠ X.T := by
  intro h
  rw [translated_graph X τ hτ (by linarith)] at ht
  exact ht (by linarith)

end Translation

/-- Auxiliary constant trial fixing the original polar axes. No fitting,
positivity or area hypothesis at the translated cut is imposed. -/
def axesTrial : Trial where
  a := 1
  b := fun _ => 0
  ha := one_pos
  hb := contDiff_const
  htan := fun _ _ => zero_dotProduct _
  sub := by
    intro θ φ
    simpa [sqS] using dc_pos one_pos

theorem axes_angle (ω : Angle) : axesTrial.angle ω = 0 := by
  simp [Trial.angle, axesTrial, ψ, bC]
  exact Complex.arg_zero

theorem axes_vec (ω : Angle) (v : Plane) : Turn.vec (axesTrial.angle ω) v = v := by
  rw [axes_angle]
  ext i
  fin_cases i <;> simp [Turn.vec, Rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem axes_matrix (ω : Angle) (M : M2) : Turn.matrix (axesTrial.angle ω) M = M := by
  have hr : Rot (axesTrial.angle ω) = 1 := by
    rw [axes_angle]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rot]
  simp [Turn.matrix,hr]

variable (S : Physical) (ω : Angle)

abbrev basisCoframe : GraphCoframe := S.comparison axesTrial

theorem axes_frame_eq (s : ℝ) : frame ((basisCoframe S).ray ω) s = E (S.X ω) s :=
  (S.tested_frame axesTrial ω s).trans (axes_matrix ω _)

theorem axes_optical_eq (s : ℝ) : optical ((basisCoframe S).ray ω) s = expansion (S.X ω) s :=
  (S.tested_optical axesTrial ω s).trans (axes_matrix ω _)

theorem axes_outer (s : ℝ) :
    S.fields.outer (basisCoframe S) ω s = components S.tail ω s :=
  (Turn.project_basis (axesTrial.angle ω) (axes ω) (S.tail s (sky ω))).trans (axes_vec ω _)

theorem axes_slope : (basisCoframe S).slopeU ω = project (axes ω) (tgrad S.u (sky ω)) :=
  (S.slope_projection axesTrial ω).trans (axes_vec ω _)

theorem axes_w {s : ℝ} (hs : s ≠ (S.X ω).T) :
    S.fields.w (basisCoframe S) ω s = w S 0 ω s := by
  rw [w,zero_add]
  rcases lt_or_gt_of_ne hs with h | h
  · rw [ite_eq_left h]
    exact (S.inner_connection axesTrial ω h.le).trans (axes_vec ω _)
  · rw [ite_eq_right h.not_gt, ← S.fields.w_out (basisCoframe S) ω s h]
    exact axes_outer S ω s

theorem axes_mixed {s : ℝ} (hs : s ≠ (S.X ω).T) :
    S.fields.j (basisCoframe S) ω s = mixed S 0 ω s := by
  rw [mixed,zero_add]
  rcases lt_or_gt_of_ne hs with h | h
  · rw [ite_eq_left h]
    exact (S.inner_current axesTrial ω h.le).trans (axes_vec ω _)
  · rw [ite_eq_right h.not_gt]
    exact S.outer_current axesTrial ω h

theorem axes_col {s : ℝ} (hs : s ≠ (S.X ω).T) :
    L ((basisCoframe S).d ω s) = col S 0 ω s := by
  rw [col,zero_add]
  rcases lt_or_gt_of_ne hs with h | h
  · rw [ite_eq_left h]
    exact (S.inner_columns axesTrial ω h.le).trans (axes_vec ω _)
  · rw [ite_eq_right h.not_gt, (basisCoframe S).L_tail ω s h]
    exact axes_slope S ω

/-- The geometric flux has one value at the graph. This uses the graph
jump of the angular derivative and the connection with opposite signs. -/
theorem axes_flux (s : ℝ) (i : Fin 2) :
    let G := basisCoframe S
    L (G.d ω s) i - P (frame (G.ray ω) s) (S.fields.w G ω s) i = flux S 0 ω s i := by
  let G := basisCoframe S
  dsimp only
  by_cases hs : s = (S.X ω).T
  · subst s
    have hj : ∀ k, G.outerJet ω k =
        G.d ω (G.ray ω).X.T k - G.slopeT ω k • jump (G.ray ω) := by
      intro k
      rw [GraphCoframe.d, ite_eq_left le_rfl, G.innerJet_T,add_sub_cancel_right]
    have hw : ∀ k, ((G.ray ω).X.T + (G.ray ω).X.u) *
        (S.fields.outer G ω (G.ray ω).X.T k - S.fields.w G ω (G.ray ω).X.T k) =
          jump (G.ray ω) 0 k * G.slopeT ω 0 + jump (G.ray ω) 1 k * G.slopeT ω 1 := by
      intro k
      rw [Fields.w,ite_eq_left le_rfl]
      exact S.trace axesTrial ω k
    have hm := (trace_match (G.ray ω) (G.d ω) (S.fields.w G ω) hj hw i).symm
    refine hm.trans ?_
    have hl : L (G.outerJet ω) = G.slopeU ω := by
      ext k
      fin_cases k <;> simp [L, GraphCoframe.outerJet]
    change L (G.outerJet ω) i - P (frame (G.ray ω) (S.X ω).T)
      (S.fields.outer G ω (S.X ω).T) i = _
    dsimp [G] at hl ⊢
    rw [hl,axes_slope,axes_frame_eq,axes_outer]
    simp [flux,col,w]
  · rw [axes_col S ω hs,axes_w S ω hs,axes_frame_eq]
    simp [flux]

theorem flux_continuous : ContinuousOn (flux S 0 ω) (Ici 0) := by
  have hj := (basisCoframe S).joint ω ((S.admissible axesTrial).connection ω)
  apply continuousOn_pi.mpr
  intro i
  exact (Joint.matching _ _ _ hj i).congr fun s _ => (axes_flux S ω s i).symm

theorem flux_deriv {s : ℝ} (hs : 0 < s) (ht : s ≠ (S.X ω).T) (i : Fin 2) :
    HasDerivAt (fun t => flux S 0 ω t i)
      ((expansion (S.X ω) s *ᵥ total S 0 ω s) i -
        P (E (S.X ω) s) (mixed S 0 ω s) i) s := by
  let G := basisCoframe S
  have h := (law_iff_vector _ _ _ _).mp (S.completed_law axesTrial ω) s hs ht
  have hd := h.2.2 i
  change HasDerivAt (fun t => L (G.d ω t) i - P (frame (G.ray ω) t) (S.fields.w G ω t) i)
    (optical (G.ray ω) s i 0 *
        (L (G.d ω s) 0 + P (frame (G.ray ω) s) (S.fields.w G ω s) 0) +
     optical (G.ray ω) s i 1 *
        (L (G.d ω s) 1 + P (frame (G.ray ω) s) (S.fields.w G ω s) 1) -
     P (frame (G.ray ω) s) (S.fields.j G ω s) i) s at hd
  unfold G at hd
  rw [axes_optical_eq, axes_col S ω ht, axes_frame_eq, axes_w S ω ht,
    axes_mixed S ω ht] at hd
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,total,zero_add]
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => (axes_flux S ω t i).symm)

theorem w_limit : Tendsto (w S 0 ω) atTop (𝓝 0) := by
  let G := basisCoframe S
  apply tendsto_pi_nhds.mpr
  intro i
  let u := (S.X ω).u
  let T := (S.X ω).T
  let g := G.slopeU ω i
  let C := (T+u)^2 * S.fields.outer G ω T i + (T+u)*g
  have hs := tendsto_atTop_add_const_right _ u (tendsto_id (α := ℝ))
  have hl := ((tendsto_const_nhds (x := C)).div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hs)).sub
    ((tendsto_const_nhds (x := g)).div_atTop hs)
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop T] with s h
  rw [← axes_w S ω h.ne', ← S.fields.w_out G ω s h, S.outer_eq axesTrial ω h.le]
  have hp : 0 < s+u := by
    have hu : 0 < T+u := (S.X ω).hTu
    linarith
  change C / (s+u)^2 - g / (s+u) =
    ((T+u)^2 * S.fields.outer G ω T i - (s-T)*g)/(s+u)^2
  unfold C
  field_simp
  ring

variable (τ : ℝ)

theorem w_translate (s : ℝ) : w S τ ω s = w S 0 ω (τ+s) := by simp [w]
theorem col_translate (s : ℝ) : col S τ ω s = col S 0 ω (τ+s) := by simp [col]
theorem mixed_translate (s : ℝ) : mixed S τ ω s = mixed S 0 ω (τ+s) := by simp [mixed]
theorem flux_translate (s : ℝ) : flux S τ ω s = flux S 0 ω (τ+s) := by
  rw [flux,flux,col_translate,w_translate,zero_add]
theorem total_translate (s : ℝ) : total S τ ω s = total S 0 ω (τ+s) := by
  rw [total,total,col_translate,w_translate,zero_add]

/-- Restarted radial problem with the same graph-trace law, its full
piecewise momentum equation and the translated intercept. -/
def motion (S : Physical) (τ : ℝ) (hτ : 0 ≤ τ) (ω : Angle) : Motion S τ ω where
  X := translated (S.X ω) τ hτ
  hα₂c := translated_α₂ _ _ _ (S.hα₂c ω)
  hβ₂c := translated_β₂ _ _ _ (S.hβ₂c ω)
  u := translated_u _ _ _
  graph := translated_graph _ _ _
  coframe _ := translated_coframe _ _ _
  trace _ := translated_radius _ _ _
  focus _ hs _ := translated_focus _ _ _ hs
  continuous := by
    refine ((flux_continuous S ω).comp
      (continuous_const.add continuous_id).continuousOn
      (fun s hs => add_nonneg hτ hs)).congr ?_
    exact fun s _ => flux_translate S ω τ s
  momentum := by
    intro s hs ht i
    rw [translated_expansion _ _ _ hs, translated_coframe _ _ _ hs.le, total_translate,
      mixed_translate]
    have h := flux_deriv S ω (add_pos_of_nonneg_of_pos hτ hs)
      (translated_ne (S.X ω) τ hτ hs ht) i
    exact (shift_derivative h).congr_of_eventuallyEq
      (Eventually.of_forall fun t => congrFun (flux_translate S ω τ t) i)
  decay := by
    apply ((w_limit S ω).comp (tendsto_atTop_add_const_left _ τ (tendsto_id (α := ℝ)))).congr'
    exact Eventually.of_forall fun s => (w_translate S ω τ s).symm

end RN


end

end NullPenrose.ShearedFit
