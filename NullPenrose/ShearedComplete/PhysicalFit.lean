module

public import NullPenrose.ShearedComplete.MomentumCompletion
public import NullPenrose.Characteristic.ShearedBalance

/-!
# The fitted comparison and the physical energy

The two fitting equations admit a solution, and every solution gives the
same physical energy on the left of the identity. The area and energy below
are evaluated directly in the original polar frame. All integrals defining
them are over compact sets.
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

lemma vec_dot (a : ℝ) (v w : Plane) :
    vec a v 0 * vec a w 0 + vec a v 1 * vec a w 1 = v 0 * w 0 + v 1 * w 1 := by
  simp only [vec_zero, vec_one]
  linear_combination (v 0 * w 0 + v 1 * w 1) * cos_sq_add_sin_sq a

lemma tail_energy (a r : ℝ) (v w : Plane) :
    tailEnergy r (vec a v) (vec a w) = tailEnergy r v w := by
  rw [tailEnergy, tailEnergy, vec_norm, vec_norm, vec_dot]

end Turn

namespace Physical

open Polar

variable (S : Physical)

/-- Area radius of the original cut. -/
def aC : ℝ := Real.sqrt (∫ ω, (S.X ω).r 0 ^ 2 ∂skyProb)

/-- Kinetic and matter density on the finite sheet. -/
def cost (ω : ℝ × ℝ) (s : ℝ) : ℝ :=
  let p := P (E (S.X ω) s) (components S.W ω s)
  (p 0 ^ 2 + p 1 ^ 2) / (S.X ω).r s ^ 2 + (S.X ω).r s ^ 2 * S.e s (nVec ω.1 ω.2)

/-- The integrated vacuum tail in the fixed axes. -/
def outerCost (ω : ℝ × ℝ) : ℝ :=
  let x := nVec ω.1 ω.2
  tailEnergy ((S.X ω).T + (S.X ω).u)
    (project (axes ω) (S.outerTrace x)) (project (axes ω) (tgrad S.u x))

def flatPrice (ω : ℝ × ℝ) : ℝ :=
  (∫ s in (0:ℝ)..(S.X ω).T, S.cost ω s) + S.outerCost ω

def rayEnergy (ω : ℝ × ℝ) : ℝ :=
  (S.X ω).u + (S.X ω).r 0 ^ 2 * S.p (nVec ω.1 ω.2) + S.flatPrice ω

/-- Twice the comparison energy computed entirely from the input. -/
def Estar2 : ℝ := ∫ ω, S.rayEnergy ω ∂skyProb

/-- A precisely fitted scale, impact field and moment shift. -/
structure Fits (Q : Trial) (ζ : ℂ) : Prop where
  mean : (∫ ω, intercept Q.a (Real.sqrt (sqS Q.b ω.1 ω.2)) ∂skyProb) =
    ∫ ω, (S.X ω).u ∂skyProb
  plus : ∀ ω, (S.tested Q ω).ζr = ζ

lemma fits : S.Fits S.solution.trial S.solution.ζ := ⟨S.fit_mean,S.fit_plus⟩

def assemble (Q : Trial) (ζ : ℂ) (h : S.Fits Q ζ) : FittedMomentumCone where
  toGraphCoframe := S.comparison Q
  fields := S.fields
  data := S.admissible Q
  p := S.p
  hp := S.hp
  hpc := S.hpc.comp continuous_nVec
  ζ := ζ
  fit_mean := h.mean
  fit_plus := h.plus

def fitted : FittedMomentumCone := S.assemble S.solution.trial S.solution.ζ S.fits

lemma fitted_smooth : Smooth S.fitted.T S.fitted.u S.fitted.D S.fitted.fields :=
  S.smooth_fields

variable (Q : Trial) (ω : ℝ × ℝ)

lemma determinant {s : ℝ} (hs : 0 ≤ s) :
    Dt ((S.comparison Q).ray ω) s = (S.X ω).r s ^ 2 := by
  rw [Dt_eq, ← ((S.comparison Q).ray ω).X.r_sq hs, S.comparison_radius]

lemma cost_eq {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let G := S.comparison Q
    flat (G.ray ω) (S.fields.w G ω) (S.fields.energy ω) s = S.cost ω s := by
  have he : S.fields.energy ω s = S.e s (nVec ω.1 ω.2) :=
    ite_eq_left (hs.2.trans (S.graph ω).le)
  dsimp only [flat, cost]
  rw [S.inner_weight Q ω hs.2, Turn.vec_norm, he, S.determinant Q ω hs.1]

lemma trace_projection :
    S.fields.outer (S.comparison Q) ω (S.X ω).T =
    Turn.vec (Q.angle ω) (project (axes ω) (S.outerTrace (nVec ω.1 ω.2))) := by
  change project (Turn.basis (Q.angle ω) (axes ω)) (S.tail (S.X ω).T (nVec ω.1 ω.2)) = _
  rw [S.graph, S.tail_at_graph, Turn.project_basis]

lemma slope_projection : (S.comparison Q).slopeU ω =
    Turn.vec (Q.angle ω) (project (axes ω) (tgrad S.u (nVec ω.1 ω.2))) := by
  rw [← Turn.project_basis]
  ext i
  exact (tgrad_dot_tan (Screen.tangent ((S.comparison Q).basis ω) i) S.u).symm

lemma tail_eq_cost :
    let G := S.comparison Q
    (∫ s in Ioi (S.X ω).T, flat (G.ray ω) (S.fields.w G ω) (S.fields.energy ω) s) =
      S.outerCost ω := by
  let G := S.comparison Q
  have ht := ((S.admissible Q).kinetic_tail_eval ω).2
  refine (setIntegral_congr_fun measurableSet_Ioi (f := _) (g := kinetic (G.ray ω)
    (S.fields.w G ω)) ?_).trans (ht.trans ?_)
  · intro s hs
    simp only [flat, S.energy_outer ω hs, mul_zero, add_zero]
    rfl
  · change tailEnergy ((S.X ω).T + (S.X ω).u)
      (S.fields.outer (S.comparison Q) ω (S.X ω).T) ((S.comparison Q).slopeU ω) = _
    rw [S.trace_projection, S.slope_projection, Turn.tail_energy]
    rfl

lemma price_eq : S.fields.flatRay (S.comparison Q) ω = S.flatPrice ω := by
  have hi := (S.admissible Q).flat_integrable ω
  have hT := (S.X ω).hT.le
  rw [Fields.flatRay, flatPrice, intervalIntegral.integral_of_le hT,
    ← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hT)), S.tail_eq_cost]
  exact congrArg (· + _) (setIntegral_congr_fun measurableSet_Ioc fun _ hs =>
    S.cost_eq Q ω (Ioc_subset_Icc_self hs))

lemma cost_integrable : IntervalIntegrable (S.cost ω) volume 0 (S.X ω).T := by
  have hi := (S.admissible S.solution.trial).flat_integrable ω
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (S.X ω).hT.le]
  exact (hi.mono_set Ioc_subset_Ioi_self).congr_fun
    (fun _ hs => S.cost_eq _ ω (Ioc_subset_Icc_self hs)) measurableSet_Ioc

variable (ζ : ℂ) (h : S.Fits Q ζ)

lemma assembled_area : (S.assemble Q ζ h).aC = S.aC := by
  change Real.sqrt (∫ ω, ((S.comparison Q).ray ω).X.r 0 ^ 2 ∂skyProb) = _
  simp_rw [S.comparison_radius]
  rfl

lemma assembled_energy : (S.assemble Q ζ h).Estar2 = S.Estar2 := by
  change (∫ ω, ((S.X ω).u + ((S.comparison Q).ray ω).X.r 0 ^ 2 * S.p (nVec ω.1 ω.2) +
    S.fields.flatRay (S.comparison Q) ω) ∂skyProb) = _
  simp_rw [S.comparison_radius, S.price_eq]
  rfl

lemma fitted_area : S.fitted.aC = S.aC := S.assembled_area _ _ S.fits

lemma fitted_energy : S.fitted.Estar2 = S.Estar2 := S.assembled_energy _ _ S.fits

lemma area_integrable : Integrable (fun ω => (S.X ω).r 0 ^ 2) skyProb :=
  S.fitted.int_ri.congr (Eventually.of_forall fun ω =>
    congrArg (fun r : ℝ => r ^ 2) (S.comparison_radius _ ω 0))

lemma energy_integrable : Integrable S.rayEnergy skyProb := by
  have hu := S.fitted.u_continuous
  have hi := ((integrable_skyProb hu.continuousOn).add S.fitted.int_p0).add S.fitted.int_Cflat
  refine hi.congr (Eventually.of_forall fun ω => ?_)
  have hr : (S.fitted.ray ω).X.r 0 = (S.X ω).r 0 := S.comparison_radius _ ω 0
  have he : S.fitted.Cflat ω = S.flatPrice ω := S.price_eq _ ω
  simp only [Pi.add_apply, hr, he]
  rfl

/-- The squares formula for every fitted triple. -/
theorem squares_for :
    S.Estar2 - S.aC = (Q.a - S.aC) ^ 2 / (2 * Q.a) + Q.a / 2 * Complex.normSq ζ +
      ∫ ω, (S.assemble Q ζ h).density ω ∂skyProb := by
  rw [← S.assembled_energy Q ζ h, ← S.assembled_area Q ζ h]
  exact (S.assemble Q ζ h).squares

/-- A fitted comparison and its integrable square density exist for every input. -/
theorem squares :
    ∃ (Q : Trial) (ζ : ℂ) (h : S.Fits Q ζ),
      Integrable (S.assemble Q ζ h).density skyProb ∧
      S.Estar2 - S.aC = (Q.a - S.aC) ^ 2 / (2 * Q.a) + Q.a / 2 * Complex.normSq ζ +
        ∫ ω, (S.assemble Q ζ h).density ω ∂skyProb :=
  ⟨_,_,S.fits,S.fitted.int_density,S.squares_for _ _ S.fits⟩

theorem energy_ge : S.aC ≤ S.Estar2 := by
  rw [← S.fitted_area, ← S.fitted_energy]
  exact S.fitted.energy_ge

/-- The finite inequality for this observer, computed on the physical graph. -/
theorem fixed_bound {ν : ℝ} (hν : 0 ≤ ν) :
    FiniteInequality.mν ν S.aC ≤ S.fitted.fixedEnergy ν := by
  rw [← S.fitted_area]
  exact FittedMomentumCone.fixed_bound S.fitted_smooth hν

end Physical


end

end NullPenrose.ShearedFit
