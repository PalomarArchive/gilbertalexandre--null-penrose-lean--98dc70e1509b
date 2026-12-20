module

public import NullPenrose.Characteristic.SpinScreen

/-!
# Jets of a general Gaussian null metric

The angular variables live in the ambient three-dimensional space. The
radial line is the kernel of the angular extension at the sphere. No
restriction is imposed on the transverse second jet.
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

abbrev Form := Event →L[ℝ] Event →L[ℝ] ℝ

structure Raw where
  g : Event → Form
  smooth : ContDiff ℝ 2 g
  symm : ∀ y a b, g y a b = g y b a
  normal : ∀ y, y.2.2 ∈ S2 → ∀ b, g y (horizontal y.2.2) b = 0

def affineLine (y a : Event) (t : ℝ) := y + t • a

lemma affine_zero (y a : Event) : affineLine y a 0 = y := by simp [affineLine]
lemma affine_deriv (y a : Event) : HasDerivAt (affineLine y a) a 0 :=
  (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add y).congr_deriv (one_smul ℝ a)

lemma derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Event → F} (hf : ContDiff ℝ 1 f) (y a : Event) :
    HasDerivAt (fun t => f (affineLine y a t)) (fderiv ℝ f y a) 0 :=
  (hf.differentiable one_ne_zero y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (affine_deriv y a) (affine_zero y a).symm

lemma atH_smooth {k : WithTop ℕ∞} : ContDiff ℝ k atH :=
  contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)

lemma horizontal_add (a b : V3) : horizontal (a + b) = horizontal a + horizontal b := by
  simp [horizontal]
lemma horizontal_smul (a : V3) (c : ℝ) : horizontal (c • a) = c • horizontal a := by
  simp [horizontal]

namespace Raw

variable (M : Raw)

def d (y a b c : Event) := fderiv ℝ M.g y a b c
def dd (y a b c e : Event) := fderiv ℝ (fderiv ℝ M.g) y a b c e

lemma smooth_d : ContDiff ℝ 1 (fderiv ℝ M.g) := M.smooth.fderiv_right (by norm_num)

lemma first (y a b c : Event) :
    HasDerivAt (fun t => M.g (affineLine y a t) b c) (M.d y a b c) 0 := by
  have h := ((derivative (M.smooth.of_le (by norm_num)) y a).clm_apply
    (hasDerivAt_const (0:ℝ) b)).clm_apply (hasDerivAt_const (0:ℝ) c)
  exact h.congr_deriv (by simp [d])

lemma second (y a b c e : Event) :
    HasDerivAt (fun t => M.d (affineLine y a t) b c e) (M.dd y a b c e) 0 := by
  have h := (((derivative M.smooth_d y a).clm_apply (hasDerivAt_const (0:ℝ) b)).clm_apply
    (hasDerivAt_const (0:ℝ) c)).clm_apply (hasDerivAt_const (0:ℝ) e)
  exact h.congr_deriv (by simp [dd])

lemma d_symm (y a b c : Event) : M.d y a b c = M.d y a c b :=
  (M.first y a b c).unique ((M.first y a c b).congr_of_eventuallyEq
    (Eventually.of_forall (fun _ => M.symm _ _ _)))

lemma dd_symm (y a b c e : Event) : M.dd y a b c e = M.dd y a b e c :=
  (M.second y a b c e).unique ((M.second y a b e c).congr_of_eventuallyEq
    (Eventually.of_forall (fun _ => M.d_symm _ _ _ _)))

lemma dd_comm (y a b c e : Event) : M.dd y a b c e = M.dd y b a c e := by
  unfold dd
  rw [M.smooth.contDiffAt.isSymmSndFDerivAt (by norm_num) a b]

def torsion (z : Base) (i : Fin 3) :=
  M.d (atH z) other ell (horizontal (Pi.single i 1)) / 2

def transverse (z : Base) : Endo :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => M.d (atH z) other (horizontal v) (horizontal (Pi.single i 1)) / 2
    map_add' := by
      intro a b
      ext i
      simp [d, horizontal_add, add_div]
    map_smul' := by
      intro c a
      ext i
      simp [d, horizontal_smul, mul_div_assoc]
  }

lemma read_form (g : Form) (a : Event) (v : V3) :
    (fun i : Fin 3 => g a (horizontal (Pi.single i 1)) / 2) ⬝ᵥ v =
      g a (horizontal v) / 2 := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [dot3]
  conv_rhs => rw [hv]
  simp only [horizontal_add, horizontal_smul, map_add, map_smul, smul_eq_mul]
  ring

lemma torsion_dot (z : Base) (v : V3) :
    M.torsion z ⬝ᵥ v = M.d (atH z) other ell (horizontal v) / 2 :=
  read_form _ _ _

lemma transverse_dot (z : Base) (v w : V3) :
    M.transverse z v ⬝ᵥ w = M.d (atH z) other (horizontal v) (horizontal w) / 2 :=
  read_form _ _ _

lemma torsion_smooth (h : ContDiff ℝ 3 M.g) : ContDiff ℝ 2 M.torsion := by
  have hd : ContDiff ℝ 2 (fderiv ℝ M.g) := h.fderiv_right (by norm_num)
  exact contDiff_pi.mpr fun i => ((((hd.comp atH_smooth).clm_apply contDiff_const).clm_apply
    contDiff_const).clm_apply contDiff_const).div_const 2

lemma transverse_smooth (h : ContDiff ℝ 3 M.g) : ContDiff ℝ 2 M.transverse := by
  have hd : ContDiff ℝ 2 (fderiv ℝ M.g) := h.fderiv_right (by norm_num)
  exact contDiff_clm_apply_iff.mpr fun v => contDiff_pi.mpr fun i =>
    ((((hd.comp atH_smooth).clm_apply contDiff_const).clm_apply contDiff_const).clm_apply
      contDiff_const).div_const 2

end Raw

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
