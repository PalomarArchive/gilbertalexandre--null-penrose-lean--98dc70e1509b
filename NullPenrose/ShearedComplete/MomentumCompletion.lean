module

public import NullPenrose.ShearedComplete.VacuumEnd

/-!
# Physical momentum on the completed sky

The angular axes can be chosen independently along each generator. Their
rotation need not be a smooth function of the direction. The differentiated
divergence uses fixed-s covariant derivatives before rotating, including where
the impact vanishes. On the round end the explicit vacuum solution gives the
full two-component equation.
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

lemma vacuum_solution {w : ℝ → ℝ} {s u T C g : ℝ} (hs : T < s) (hu : 0 < T + u)
    (h : ∀ t, T < t → w t = (C - (t - T) * g) / (t + u)^2) :
    DifferentiableAt ℝ w s ∧ HasDerivAt (fun t => g - (t + u) * w t)
      ((s + u)⁻¹ * (g + (s + u) * w s)) s := by
  have hp : 0 < s + u := by linarith
  have hd := (hasDerivAt_id' s).add_const u
  have hn := (hasDerivAt_const s C).sub (((hasDerivAt_id' s).sub_const T).mul_const g)
  have hw := (hn.div (hd.pow 2) (pow_ne_zero 2 hp.ne')).congr_of_eventuallyEq
    (show w =ᶠ[𝓝 s] _ from eventually_of_mem (lt_mem_nhds hs) h)
  refine ⟨hw.differentiableAt, ((hasDerivAt_const s g).sub (hd.mul hw)).congr_deriv ?_⟩
  rw [h s hs]
  simp only [Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

namespace Physical

open Polar

variable (S : Physical) (Q : Trial) (ω : ℝ × ℝ) {s : ℝ}

lemma inner_current (hs : s ≤ (S.X ω).T) :
    S.fields.j (S.comparison Q) ω s = Turn.vec (Q.angle ω) (components S.Jm ω s) := by
  rw [S.graph] at hs
  change project (Turn.basis (Q.angle ω) (axes ω))
    (if s ≤ S.T (nVec ω.1 ω.2) then S.Jm s (nVec ω.1 ω.2) else 0) = _
  rw [ite_eq_left hs, Turn.project_basis]
  rfl

lemma outer_current (hs : (S.X ω).T < s) :
    S.fields.j (S.comparison Q) ω s = 0 := by
  rw [S.graph] at hs
  ext i
  change (if s ≤ S.T (nVec ω.1 ω.2) then S.Jm s (nVec ω.1 ω.2) else 0) ⬝ᵥ _ = 0
  rw [ite_eq_right hs.not_ge, zero_dotProduct]

lemma inner_connection (hs : s ≤ (S.X ω).T) :
    S.fields.w (S.comparison Q) ω s = Turn.vec (Q.angle ω) (components S.W ω s) := by
  have ht : s ≤ ((S.comparison Q).ray ω).X.T := hs
  rw [Fields.w, ite_eq_left ht]
  exact Turn.project_basis (Q.angle ω) (axes ω) (S.W s (nVec ω.1 ω.2))

lemma inner_columns (hs : s ≤ (S.X ω).T) :
    L ((S.comparison Q).d ω s) = Turn.vec (Q.angle ω) (L (S.d ω s)) := by
  have ht : s ≤ ((S.comparison Q).ray ω).X.T := hs
  rw [GraphCoframe.d, ite_eq_left ht]
  exact S.jet_turn _ ω _

lemma inner_force (hs : s ≤ (S.X ω).T) :
    let G := S.comparison Q
    P (frame (G.ray ω) s) (S.fields.j G ω s) =
      Turn.vec (Q.angle ω) (P (E (S.X ω) s) (components S.Jm ω s)) := by
  dsimp only
  rw [S.inner_current Q ω hs]
  exact (congrArg (fun M => P M _) (S.tested_frame Q ω s)).trans (Turn.vec_P _ _ _)

lemma inner_weight (hs : s ≤ (S.X ω).T) :
    let G := S.comparison Q
    P (frame (G.ray ω) s) (S.fields.w G ω s) =
      Turn.vec (Q.angle ω) (P (E (S.X ω) s) (components S.W ω s)) := by
  dsimp only
  rw [S.inner_connection Q ω hs]
  exact (congrArg (fun M => P M _) (S.tested_frame Q ω s)).trans (Turn.vec_P _ _ _)

lemma inner_difference (hs : s ≤ (S.X ω).T) :
    let G := S.comparison Q
    L (G.d ω s) - P (frame (G.ray ω) s) (S.fields.w G ω s) =
      Turn.vec (Q.angle ω) (S.derivativeForm ω s) := by
  dsimp only
  rw [S.inner_columns Q ω hs, S.inner_weight Q ω hs, derivativeForm, Turn.vec_sub]

lemma inner_total (hs : s ≤ (S.X ω).T) :
    let G := S.comparison Q
    L (G.d ω s) + P (frame (G.ray ω) s) (S.fields.w G ω s) =
      Turn.vec (Q.angle ω) (S.plusForm ω s) := by
  dsimp only
  rw [S.inner_columns Q ω hs, S.inner_weight Q ω hs, plusForm, Turn.vec_add]

theorem completed_cone :
    let G := S.comparison Q
    Cone (G.ray ω) (S.fields.j G ω) (S.fields.energy ω) := by
  dsimp only
  intro s hs
  by_cases ht : s ≤ (S.X ω).T
  · have he : S.fields.energy ω s = S.e s (nVec ω.1 ω.2) :=
      ite_eq_left (ht.trans (S.graph ω).le)
    rw [he, S.inner_current Q ω ht]
    change _ ∧ NullConstraints.evF (frame (S.tested Q ω) s) _ 0 ^ 2 +
      NullConstraints.evF (frame (S.tested Q ω) s) _ 1 ^ 2 ≤ _
    rw [S.tested_frame, Turn.dominant]
    exact S.cone ω s ⟨hs,ht⟩
  · rw [S.energy_outer ω (lt_of_not_ge ht), S.outer_current Q ω (lt_of_not_ge ht)]
    simp [NullConstraints.evF]

lemma inner_vector (hs : s ∈ Ioo 0 (S.X ω).T) (i : Fin 2) :
    let G := S.comparison Q
    HasDerivAt (fun t => L (G.d ω t) i - P (frame (G.ray ω) t) (S.fields.w G ω t) i)
      ((optical (G.ray ω) s *ᵥ
        (L (G.d ω s) + P (frame (G.ray ω) s) (S.fields.w G ω s))) i -
        P (frame (G.ray ω) s) (S.fields.j G ω s) i) s := by
  dsimp only
  rw [S.inner_total Q ω hs.2.le, S.inner_force Q ω hs.2.le,
    show optical ((S.comparison Q).ray ω) s = _ from S.tested_optical Q ω s,
    Turn.matrix_vec]
  have hv := Turn.vec_deriv (Q.angle ω) (f := S.derivativeForm ω)
    (D := expansion (S.X ω) s *ᵥ S.plusForm ω s -
      P (E (S.X ω) s) (components S.Jm ω s)) (S.vector_equation ω hs) i
  rw [Turn.vec_sub, Pi.sub_apply] at hv
  refine hv.congr_of_eventuallyEq ?_
  exact eventually_of_mem (gt_mem_nhds hs.2) fun _ ht =>
    congrFun (S.inner_difference Q ω (le_of_lt ht)) i

lemma outer_solution (hs : (S.X ω).T < s) (i : Fin 2) :
    let G := S.comparison Q
    let w := S.fields.w G ω
    DifferentiableAt ℝ (fun t => w t i) s ∧
    HasDerivAt (fun t => L (G.d ω t) i - P (frame (G.ray ω) t) (w t) i)
      (optical (G.ray ω) s i 0 * (L (G.d ω s) 0 + P (frame (G.ray ω) s) (w s) 0) +
       optical (G.ray ω) s i 1 * (L (G.d ω s) 1 + P (frame (G.ray ω) s) (w s) 1) -
       P (frame (G.ray ω) s) (S.fields.j G ω s) i) s := by
  let G := S.comparison Q
  let w := S.fields.w G ω
  have ht : (G.ray ω).X.T < s := hs
  have hv := vacuum_solution (w := fun t => w t i) ht (G.ray ω).X.hTu
    (g := G.slopeU ω i)
    (C := ((S.X ω).T + (S.X ω).u)^2 * S.fields.outer G ω (S.X ω).T i)
    (fun t h => (congrFun (S.fields.w_out G ω t h).symm i).trans (S.outer_eq Q ω h.le i))
  refine ⟨hv.1, (hv.2.congr_of_eventuallyEq ?_).congr_deriv ?_⟩
  · filter_upwards [lt_mem_nhds ht] with t h
    rw [G.L_tail ω _ h, P_tail (G.ray ω) h.le]
  · rw [G.L_tail ω _ ht, optical_tail (G.ray ω) ht,
      P_zero_tail (G.ray ω) (S.completed_cone Q ω) ht, P_tail (G.ray ω) ht.le,
      P_tail (G.ray ω) ht.le]
    fin_cases i <;> simp [w,G]

theorem completed_law :
    let G := S.comparison Q
    Law (G.ray ω) (G.d ω) (S.fields.w G ω) (S.fields.j G ω) := by
  let G := S.comparison Q
  apply (law_iff_vector _ _ _ _).mpr
  intro s hs ht
  rcases lt_or_gt_of_ne ht with h | h
  · refine ⟨?_, ?_, ?_⟩
    · intro i j k
      have hd := (jet_smooth S.C_C2 (G.Uhat ω) (nVec ω.1 ω.2) i j k).differentiable
        one_ne_zero s
      apply hd.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with t hh
      rw [GraphCoframe.d, ite_eq_left hh.le]
      rfl
    · intro i
      have hw := (project_smooth S.hW (G.Uhat ω) (nVec ω.1 ω.2) i).differentiable one_ne_zero s
      apply hw.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with t hh
      rw [Fields.w, ite_eq_left hh.le]
      rfl
    · intro i
      have hv := S.inner_vector Q ω ⟨hs,h⟩ i
      dsimp only at hv
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv
      exact hv
  · refine ⟨?_, fun i => (S.outer_solution Q ω h i).1, fun i => (S.outer_solution Q ω h i).2⟩
    intro i j k
    apply (differentiableAt_const (G.outerJet ω i j k)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t hh
    rw [GraphCoframe.d, ite_eq_right hh.not_ge]

theorem admissible : S.fields.Admissible (S.comparison Q) where
  hW := S.hW.continuous.comp ((continuous_fst.max continuous_const).prodMk
      (continuous_nVec.comp continuous_snd))
  hWout := S.tail_cont.comp ((continuous_fst.max continuous_const).prodMk
      (continuous_nVec.comp continuous_snd))
  cone := S.completed_cone Q
  law := S.completed_law Q
  trace := S.trace Q
  he := S.energy_measurable
  end_bound := S.end_bound Q

end Physical


end

end NullPenrose.ShearedFit
