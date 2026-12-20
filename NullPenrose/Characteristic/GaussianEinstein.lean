module

public import NullPenrose.Characteristic.GaussianRestriction

/-!
# Einstein contraction through the null horizon

Taking the full Ricci and scalar traces cancels all transverse second
derivatives in G(ℓ,·). This identifies the spacetime dominant energy
condition used on the horizon with the optical one.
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

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Raw

variable (M : Raw)

lemma screenRicci (y u v a : Event) :
    M.ricci y u v a a = M.R y u v u a a u + M.R y u v v a a v +
      2 * M.R y u v ell a other a := by
  rw [ricci, M.R_flip _ _ _ other a a ell, M.R_skew _ _ _ a ell other a,
    M.R_skew' _ _ _ ell a a other]
  ring

lemma screenEinstein (ν : ℝ) {y : Event} (hu : M.g y ell other = -1) (u v : Event) :
    M.einstein ν y u v ell other =
      M.R y u v u v v u + M.R y u v ell u other u + M.R y u v ell v other v + 3 * ν := by
  rw [einstein, hu, scalar, M.ricci_symm _ _ _ other ell,
    M.screenRicci y u v u, M.screenRicci y u v v, M.R_first, M.R_first _ _ _ v,
    M.R_flip _ _ _ v u u v]
  ring

lemma mixedRicci (y u v a : Event) :
    M.ricci y u v ell a = M.R y u v u ell a u + M.R y u v v ell a v -
      M.R y u v ell a ell other := by
  rw [ricci, M.R_first, sub_zero, M.R_flip _ _ _ other ell a ell,
    M.R_skew _ _ _ a ell other ell, M.R_skew' _ _ _ ell a other ell, neg_neg]

end Raw

namespace Chart

variable (C : Chart) (h : C.S.NullConvergence)
local notation "D" => C.data h

section Frame

variable {z : Base} (hz : z ∈ tube C.S.T) {u v : V3} (F : Frame u v z.2)
include hz F

lemma curvature_entry {a b c : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c)
    (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0) {w : V3} (hw : w ⬝ᵥ z.2 = 0) :
    C.M.R (atH z) (C.B z u) (C.B z v) a b c (C.B z w) =
      ((D).curvature z a b ((D).sectionV c z)).2.2 ⬝ᵥ w := by
  rw [C.restriction h hz F ha hb hc (C.B_tan hz.1 w) ha₀ hb₀,
    C.B_eq h hz hw, Data.sectionV, Data.sectionV, (D).basis_lift hz hw]
  simp [Collar.Fields.flat,horizontal]

lemma stress_ll (ν : ℝ) : C.stress ν z u v ell = (D).ricLL z u v := by
  have ht (w : V3) (hw : w ⬝ᵥ z.2 = 0) :
      C.M.R (atH z) (C.B z u) (C.B z v) ell (C.B z w) ell (C.B z w) = (D).tidal z w := by
    rw [C.curvature_entry h hz F (ell_tan _) (C.B_tan hz.1 _) (ell_tan _) rfl rfl hw,
      C.B_eq h hz hw, Data.sectionV, (D).lift_origin, Data.tidal]
    simp [ell]
  rw [stress, Raw.einstein, (C.null_product hz ell).1, ell_zero, neg_zero, mul_zero,
    sub_zero, Raw.ricci, C.M.R_first, C.M.R_last, sub_zero, sub_zero, C.M.R_skew,
    C.M.R_skew _ _ _ (C.B z v) ell, ht _ F.hux, ht _ F.hvx, Data.ricLL]
  ring

lemma stress_mixed (ν : ℝ) {a : V3} (ha : a ⬝ᵥ z.2 = 0) :
    C.stress ν z u v (horizontal a) = (D).ricLA z u v a := by
  have ht (w : V3) (hw : w ⬝ᵥ z.2 = 0) :
      C.M.R (atH z) (C.B z u) (C.B z v) (C.B z w) ell (horizontal a) (C.B z w) =
        (D).tilted z w a := by
    rw [C.curvature_entry h hz F (C.B_tan hz.1 _) (ell_tan _) (show Tan z.2 (horizontal a) from ha) rfl rfl hw,
      C.B_eq h hz hw, Data.sectionV, (D).lift_origin]
    rfl
  have hs : C.M.R (atH z) (C.B z u) (C.B z v) ell (horizontal a) ell other =
      -((D).curvature z ell (horizontal a) ell).1 := by
    rw [C.restriction h hz F (ell_tan _) (show Tan z.2 (horizontal a) from ha) (ell_tan _) (other_tan _) rfl rfl,
      Data.sectionV, Data.sectionV, (D).lift_origin, (D).lift_origin]
    simp [ell, other, Collar.Fields.flat]
  have h₀ : (horizontal a).2.1 = 0 := rfl
  rw [stress, Raw.einstein, (C.null_product hz _).1, h₀, neg_zero, mul_zero, sub_zero,
    C.M.mixedRicci, ht _ F.hux, ht _ F.hvx, hs, Data.ricLA]
  ring

lemma stress_other (ν : ℝ) : C.stress ν z u v other = (D).einstein z u v + 3 * ν := by
  have ht (w : V3) (hw : w ⬝ᵥ z.2 = 0) :
      C.M.R (atH z) (C.B z u) (C.B z v) ell (C.B z w) other (C.B z w) = (D).mixed z w := by
    rw [C.curvature_entry h hz F (ell_tan _) (C.B_tan hz.1 _) (other_tan _) rfl rfl hw,
      C.B_eq h hz hw, Data.sectionV, (D).lift_origin, Data.mixed]
    simp [other]
  have hs : C.M.R (atH z) (C.B z u) (C.B z v) (C.B z u) (C.B z v) (C.B z v) (C.B z u) =
      (D).sectional z u v := by
    rw [C.curvature_entry h hz F (C.B_tan hz.1 _) (C.B_tan hz.1 _) (C.B_tan hz.1 _)
      rfl rfl F.hux, C.B_eq h hz F.hux, C.B_eq h hz F.hvx, Data.sectionV, (D).basis_lift hz F.hvx]
    rfl
  rw [stress, C.M.screenEinstein ν (C.null_product hz other).1, hs, ht _ F.hux, ht _ F.hvx,
    Data.einstein, add_assoc ((D).sectional _ _ _)]

theorem stress_eq (ν : ℝ) {a : Event} (ha : Tan z.2 a) :
    C.stress ν z u v a = (D).stress ν z u v a := by
  have hs : C.stress ν z u v a = a.1 * C.stress ν z u v ell +
      a.2.1 * C.stress ν z u v other + C.stress ν z u v (horizontal a.2.2) :=
    C.M.einstein_split ..
  rw [hs, C.stress_ll h hz F, C.stress_other h hz F, C.stress_mixed h hz F ν (a := a.2.2) ha]
  rfl

end Frame

lemma expansion_eq {z : Base} (hz : z ∈ tube C.S.T) {u v : V3} (F : Frame u v z.2) :
    C.expansion z u v = (D).p z := by
  let U : Fin 2 → V3 := ![u,v]
  have hu : Frame (U 0) (U 1) z.2 := F
  have he := (D).expansion hz hu
  rw [Fin.sum_univ_two] at he
  rw [expansion, C.koszul h hz (C.B_tan hz.1 _) (other_tan _) (C.B_tan hz.1 _),
    C.koszul h hz (C.B_tan hz.1 _) (other_tan _) (C.B_tan hz.1 _),
    C.B_eq h hz F.hux, C.B_eq h hz F.hvx, (D).basis_lift hz F.hux, (D).basis_lift hz F.hvx]
  exact he

lemma dominant_iff (ν : ℝ) : C.Dominant ν ↔ (D).Dominant ν := by
  constructor
  · intro H z hz u v F a ha
    rw [← C.stress_eq h hz F ν ha.1]
    exact H z hz u v F a ((C.future_eq h hz a).mpr ha)
  · intro H z hz u v F a ha
    rw [C.stress_eq h hz F ν ha.1]
    exact H z hz u v F a ((C.future_eq h hz a).mp ha)

theorem admissible_iff (ν : ℝ) : C.Admissible ν ↔ (D).Admissible ν := by
  rw [show C.Admissible ν ↔ C.Dominant ν ∧
      ∀ x ∈ S2, ∀ u v, Frame u v x → 0 ≤ C.expansion (0,x) u v from
      ⟨fun h => ⟨h.dominant,h.trapped⟩,fun h => ⟨h.1,h.2⟩⟩, C.dominant_iff h ν]
  constructor
  · rintro ⟨hd,he⟩
    refine ⟨hd,?_⟩
    intro x hx
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    have hz : (0,nVec θ φ) ∈ tube C.S.T := ⟨hx,le_rfl,(C.S.hT _ hx).le⟩
    rw [← C.expansion_eq h hz (frameS θ φ)]
    exact he _ hx _ _ (frameS θ φ)
  · intro H
    refine ⟨H.dominant,?_⟩
    intro x hx u v F
    have hz : (0,x) ∈ tube C.S.T := ⟨hx,le_rfl,(C.S.hT _ hx).le⟩
    rw [C.expansion_eq h hz F]
    exact H.expansion x hx

variable {C} {ν : ℝ}

theorem Admissible.optical (H : C.Admissible ν) : (C.data H.dominant.convergence).Admissible ν :=
  (C.admissible_iff H.dominant.convergence ν).mp H

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
