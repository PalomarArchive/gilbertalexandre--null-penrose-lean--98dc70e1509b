module

public import NullPenrose.Restart.CornerConstraint

/-!
# Recentering a wave operator about its approximate solution
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}

/-- The coefficients of mixed and spatial second derivatives and the
lower-order term of a normalized wave operator. -/
structure Operator (F : Type) where
  B : Point × F → Space
  C : Point × F → Coeff
  R : Point × Bundle F → F

def spatialPart (B : Space) (C : Coeff) (u : Point → F) (p : Point) : F :=
  ∑ i, (B i • along (step i) (along time u) p +
    ∑ j, C i j • along (step i) (along (step j) u) p)

namespace Operator

variable (P : Operator F)

structure Regular : Prop where
  B : ContDiff ℝ ∞ P.B
  C : ContDiff ℝ ∞ P.C
  R : ContDiff ℝ ∞ P.R

def op (u : Point → F) (p : Point) : F :=
  along time (along time u) p -
    spatialPart (P.B (p,u p)) (P.C (p,u p)) u p - P.R (p,firstJet u p)

/-- The perturbation in the principal coefficients contributes a
lower-order term through the two-jet of the background. -/
def error (u : Point → F) (p : Point) (y : Bundle F) : F :=
  spatialPart (P.B (p,u p+y.1)) (P.C (p,u p+y.1)) u p -
    spatialPart (P.B (p,u p)) (P.C (p,u p)) u p +
    (P.R (p,firstJet u p+y) - P.R (p,firstJet u p))

def perturbation (u : Point → F) : Equation F F where
  B x := P.B (x.1,u x.1+x.2)
  C x := P.C (x.1,u x.1+x.2)
  R q := P.error u q.1 q.2.1 + q.2.2

@[simp] theorem error_zero (u : Point → F) (p : Point) : P.error u p 0 = 0 := by
  simp [error]

@[simp] theorem perturbation_zero (u : Point → F) (p : Point) :
    (P.perturbation u).R (p,0,0) = 0 := by simp [perturbation]

end Operator

theorem firstJet_add (hu : ContDiffAt ℝ ∞ u p) (hw : ContDiffAt ℝ ∞ w p) :
    firstJet (u+w) p = firstJet u p + firstJet w p := by
  simp only [firstJet,along,Pi.add_apply,
    fderiv_add (hu.differentiableAt (by simp)) (hw.differentiableAt (by simp)),add_apply]
  rfl

theorem second_add (hu : ContDiffAt ℝ ∞ u p) (hw : ContDiffAt ℝ ∞ w p) (v y : Point) :
    along v (along y (u+w)) p = along v (along y u) p + along v (along y w) p := by
  have he : along y (u+w) =ᶠ[𝓝 p] along y u + along y w := by
    have h₁ := hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    have h₂ := hw.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with q hu' hw'
    simp only [along,Pi.add_apply,fderiv_add (hu'.differentiableAt one_ne_zero)
      (hw'.differentiableAt one_ne_zero),add_apply]
  rw [along_congr he,along,fderiv_add ((along_smooth hu _).differentiableAt (by simp))
    ((along_smooth hw _).differentiableAt (by simp)),add_apply]
  rfl

theorem spatialPart_add (hu : ContDiffAt ℝ ∞ u p) (hw : ContDiffAt ℝ ∞ w p)
    (B : Space) (C : Coeff) :
    spatialPart B C (u+w) p = spatialPart B C u p + spatialPart B C w p := by
  unfold spatialPart
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [second_add hu hw,smul_add,Finset.sum_add_distrib]
    abel

namespace Operator

variable (P : Operator F)

theorem residual_identity (hu : ContDiffAt ℝ ∞ u p) (hw : ContDiffAt ℝ ∞ w p) (r : F) :
    P.op (u+w) p - (P.op u p + r) =
      along time (along time w) p -
        (spatialPart ((P.perturbation u).B (p,w p)) ((P.perturbation u).C (p,w p)) w p +
          (P.perturbation u).R (p,firstJet w p,r)) := by
  simp only [op,perturbation,error,second_add hu hw,spatialPart_add hu hw,
    firstJet_add hu hw,Pi.add_apply,show (firstJet w p).1 = w p from rfl]
  abel

theorem perturbation_iff (hu : ContDiffAt ℝ ∞ u p) (hw : ContDiffAt ℝ ∞ w p) (r : F) :
    along time (along time w) p =
      spatialPart ((P.perturbation u).B (p,w p)) ((P.perturbation u).C (p,w p)) w p +
        (P.perturbation u).R (p,firstJet w p,r) ↔
      P.op (u+w) p = P.op u p + r := by
  rw [← sub_eq_zero,← sub_eq_zero (a := P.op (u+w) p),P.residual_identity hu hw]

theorem satisfies_iff (hu : ContDiff ℝ ∞ u) (hw : ∀ p ∈ region a b, ContDiffAt ℝ ∞ w p) :
    (P.perturbation u).Satisfies z a b w ↔
      ∀ p ∈ region a b, P.op (u+w) p = P.op u p + z p := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact P.perturbation_iff hu.contDiffAt (hw p hp) (z p)

end Operator

theorem firstJet_smooth_at (hu : ContDiffAt ℝ ∞ u p) :
    ContDiffAt ℝ ∞ (firstJet u) p :=
  hu.prodMk ((along_smooth hu time).prodMk (contDiffAt_pi.mpr fun j => along_smooth hu (step j)))

theorem spatialPart_smooth_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → Space} {C : E → Coeff} {q : E → Point} {x : E}
    (hB : ContDiffAt ℝ ∞ B x) (hC : ContDiffAt ℝ ∞ C x)
    (hq : ContDiffAt ℝ ∞ q x) (hu : ContDiffAt ℝ ∞ u (q x)) :
    ContDiffAt ℝ ∞ (fun z => spatialPart (B z) (C z) u (q z)) x := by
  have h (v w : Point) : ContDiffAt ℝ ∞ (fun z => along v (along w u) (q z)) x :=
    (along_smooth (along_smooth hu w) v).comp x hq
  unfold spatialPart
  apply ContDiffAt.sum
  intro i _
  refine ((contDiffAt_pi.mp hB i).smul (h _ _)).add (ContDiffAt.sum ?_)
  exact fun j _ => (contDiffAt_pi.mp (contDiffAt_pi.mp hC i) j).smul (h _ _)

namespace Operator

variable {P : Operator F}

theorem Regular.error_smooth_at (h : P.Regular) {x : Point × Bundle F}
    (hu : ContDiffAt ℝ ∞ u x.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (P.error u)) x := by
  have hp : ContDiffAt ℝ ∞ (fun y : Point × Bundle F => y.1) x := contDiffAt_fst
  have h₀ := hu.comp x hp
  have h₁ := hp.prodMk (h₀.add contDiffAt_snd.fst)
  have h₂ := hp.prodMk h₀
  have h₃ := (firstJet_smooth_at hu).comp x hp
  refine ((spatialPart_smooth_at (h.B.contDiffAt.comp x h₁) (h.C.contDiffAt.comp x h₁) hp hu).sub
    (spatialPart_smooth_at (h.B.contDiffAt.comp x h₂) (h.C.contDiffAt.comp x h₂) hp hu)).add ?_
  exact (h.R.contDiffAt.comp x (hp.prodMk (h₃.add contDiffAt_snd))).sub
    (h.R.contDiffAt.comp x (hp.prodMk h₃))

theorem Regular.perturbation_smooth (h : P.Regular) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (P.perturbation u).B ∧ ContDiff ℝ ∞ (P.perturbation u).C ∧
      ContDiff ℝ ∞ (P.perturbation u).R := by
  have hb : ContDiff ℝ ∞ (fun x : Point × F => (x.1,u x.1 + x.2)) := by fun_prop
  have he : ContDiff ℝ ∞ (Function.uncurry (P.error u)) :=
    contDiff_iff_contDiffAt.mpr fun _ => h.error_smooth_at hu.contDiffAt
  exact ⟨h.B.comp hb,h.C.comp hb,
    (he.comp (contDiff_fst.prodMk contDiff_snd.fst)).add contDiff_snd.snd⟩

end Operator

end NullPenrose.Characteristic.Quasilinear.Wave
