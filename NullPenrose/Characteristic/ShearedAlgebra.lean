module

public import NullPenrose.ShearedComplete.ObservedCone
public import NullPenrose.Characteristic.RoundDivergence

/-!
# Angular operations for the moving coframe

Ambient formulas permit differentiation through the poles and at every
zero of the comparison field. All contractions are identified in an
arbitrary oriented orthonormal frame.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

namespace Screen

abbrev Base := ℝ × V3

def tr (x : V3) (A : Endo) : ℝ :=
  (∑ i, A (Pi.single i 1) i) - A x ⬝ᵥ x

def det (x : V3) (A : Endo) : ℝ := ((tr x A) ^ 2 - tr x (A.comp A)) / 2

def trans (A : Endo) (v : V3) : V3 := fun i => A (Pi.single i 1) ⬝ᵥ v

lemma trans_dot (A : Endo) (u v : V3) : trans A u ⬝ᵥ v = A v ⬝ᵥ u := by
  rw [dot3, clm_apply3 A v]
  simp only [trans, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

lemma tr_eq {u v x : V3} (h : Frame u v x) (A : Endo) :
    tr x A = A u ⬝ᵥ u + A v ⬝ᵥ v := by rw [tr, h.trace_eq]; ring

lemma det_eq {U : Fin 2 → V3} {x : V3} {A : Endo} {E : M2} (h : Frame (U 0) (U 1) x)
    (hA : Represents U x A E) : det x A = E.det := by
  rw [det, tr_eq h, tr_eq h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hA.components h (A (U 0)), hA.components h (A (U 1))]
  simp only [hA.entries, adj, Matrix.det_fin_two]
  simp
  ring

section Regularity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}
  {x u : X → V3} {A : X → Endo}

lemma tr_smooth (hx : ContDiff ℝ k x) (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun y => tr (x y) (A y)) := by
  have h (i : Fin 3) : ContDiff ℝ k (fun y => A y (Pi.single i 1) i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp (hA.clm_apply contDiff_const)
  simp only [tr, Fin.sum_univ_three]
  exact (((h 0).add (h 1)).add (h 2)).sub (contDiff_dot (hA.clm_apply hx) hx)

lemma det_smooth (hx : ContDiff ℝ k x) (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun y => det (x y) (A y)) :=
  (((tr_smooth hx hA).pow 2).sub (tr_smooth hx (hA.clm_comp hA))).div_const _

lemma trans_smooth (hA : ContDiff ℝ k A) (hu : ContDiff ℝ k u) :
    ContDiff ℝ k (fun y => trans (A y) (u y)) :=
  contDiff_pi.2 fun _ => contDiff_dot (hA.clm_apply contDiff_const) hu

end Regularity

/-- Divergence of the columns of the adjugate, traced with the round
metric at fixed affine parameter. -/
def columns (C : Base → Endo) (z : Base) : V3 :=
  fun i => tr z.2 (((fderiv ℝ C z).comp (ContinuousLinearMap.inr ℝ ℝ V3)).flip (Pi.single i 1))

lemma columns_smooth {C : Base → Endo} (hC : ContDiff ℝ 2 C) :
    ContDiff ℝ 1 (columns C) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ C) := hC.fderiv_right (by norm_num)
  apply contDiff_pi.2
  intro i
  simp only [columns, tr, Fin.sum_univ_three, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have h (i j : Fin 3) : ContDiff ℝ 1
      (fun z => fderiv ℝ C z (0, Pi.single j 1) (Pi.single i 1) j) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp
      ((hd.clm_apply contDiff_const).clm_apply contDiff_const)
  exact (((h i 0).add (h i 1)).add (h i 2)).sub
    (contDiff_dot ((hd.clm_apply (contDiff_const.prodMk contDiff_snd)).clm_apply
      contDiff_const) contDiff_snd)

lemma columns_eq (C : Base → Endo) (s : ℝ) {u v x : V3} (h : Frame u v x) (w : V3) :
    columns C (s, x) ⬝ᵥ w =
      fderiv ℝ C (s, x) (0, u) w ⬝ᵥ u + fderiv ℝ C (s, x) (0, v) w ⬝ᵥ v := by
  unfold columns
  simp only [tr_eq h, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [show (fun i => fderiv ℝ C (s, x) (0, u) (Pi.single i 1) ⬝ᵥ u +
      fderiv ℝ C (s, x) (0, v) (Pi.single i 1) ⬝ᵥ v) =
      trans (fderiv ℝ C (s, x) (0, u)) u + trans (fderiv ℝ C (s, x) (0, v)) v by rfl,
    add_dotProduct, trans_dot, trans_dot]

lemma columns_jet {C : Base → Endo} (hC : ContDiff ℝ 2 C)
    (s : ℝ) {U : Fin 2 → V3} {x : V3} (h : Frame (U 0) (U 1) x) (i : Fin 2) :
    columns C (s, x) ⬝ᵥ U i =
      L (jet U x (fun y => C (s, y))) i := by
  rw [columns_eq C s h]
  have he := fderiv_slice ((hC.differentiable (by norm_num)) (s, x))
  fin_cases i <;> simp [L, jet, adj, block, he]
  ring

def flux (x : V3) (A : Endo) (q : ℝ) (v : V3) : V3 :=
  (1 / q) • tproj x (A (tproj x v))

def star (x : V3) (A : Endo) (q : ℝ) (w : V3) : V3 :=
  flux x A q (trans A (tproj x w))

lemma flux_tan {x : V3} (hx : x ⬝ᵥ x = 1) (A : Endo) (q : ℝ) (v : V3) :
    flux x A q v ⬝ᵥ x = 0 := by rw [flux, smul_dotProduct, tproj_tangent hx, smul_zero]

lemma star_tan {x : V3} (hx : x ⬝ᵥ x = 1) (A : Endo) (q : ℝ) (v : V3) :
    star x A q v ⬝ᵥ x = 0 := flux_tan hx _ _ _

lemma flux_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}
    {x v : X → V3} {A : X → Endo} {q : X → ℝ}
    (hx : ContDiff ℝ k x) (hA : ContDiff ℝ k A) (hq : ContDiff ℝ k q)
    (hn : ∀ y, q y ≠ 0) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun y => flux (x y) (A y) (q y) (v y)) :=
  (contDiff_const.div hq hn).smul (contDiff_tproj hx (hA.clm_apply (contDiff_tproj hx hv)))

lemma star_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}
    {x v : X → V3} {A : X → Endo} {q : X → ℝ}
    (hx : ContDiff ℝ k x) (hA : ContDiff ℝ k A) (hq : ContDiff ℝ k q)
    (hn : ∀ y, q y ≠ 0) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun y => star (x y) (A y) (q y) (v y)) :=
  flux_smooth hx hA hq hn (trans_smooth hA (contDiff_tproj hx hv))

end Screen

end

end NullPenrose.Characteristic.Momentum
