module

public import NullPenrose.ShearedComplete.RNWedge
public import NullPenrose.ShearedComplete.RNLower
public import NullPenrose.ShearedComplete.RNTerminal

/-!
# Green transfer and the focusing primitive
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


namespace Beam

variable (N : Beam) {s : ℝ}

def poly (s : ℝ) :=
  -N.F s * (N.Dm s).det + (N.F₂ s / 2 - N.y * N.κ s ^ 2 / 4) * N.ρ s -
    N.y * N.κ s * wedge (N.IX s) (N.Dm s 1)

def bracket (s : ℝ) :=
  -(N.y * N.κ s) * wedge (N.IX s) (N.M s 1) +
    N.F s / N.G s * (wedge N.Cx (N.M s 1) - N.G₁ s * wedge (N.M s 0) (N.M s 1)) +
    wedge (N.B s 0) (N.Cy s)

def first (s : ℝ) := N.F s * N.X.P s - N.F₁ s * N.ρ s / 2

lemma first_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.first (N.F s * (N.Dm s).det - N.F s * N.j s * N.ρ s -
      N.F₂ s * N.ρ s / 2) s := by
  have hρ : HasDerivAt N.ρ (2*N.X.P s) s := N.X.hasDerivAt_ρ hs hn
  refine (((N.F_diff hs.le).mul (N.P_diff hs hn)).sub
    (((N.F₁_diff hs.le).mul hρ).div_const 2)).congr_deriv ?_
  ring

lemma κ_diff (hs : 0 ≤ s) :
    HasDerivAt (fun t => -(N.y * N.κ t)) (2 * N.Λ s * N.G s) s := by
  refine ((N.h.k_diff_s hs).const_mul N.y).neg.congr_deriv ?_
  unfold Λ lamY G y
  ring

lemma ratio_diff (hs : 0 ≤ s) :
    HasDerivAt (fun t => N.F t / N.G t) (N.κ s - N.weight s * N.G₁ s) s := by
  have hg := N.G_pos hs
  refine ((N.F_diff hs).div (N.G_diff hs) hg.ne').congr_deriv ?_
  rw [N.F₁_eq,weight]
  field_simp

lemma srcY_eq (s : ℝ) :
    (fun i => N.srcY i s) =
      ((N.κ s + 2*N.Λ s*N.G s*N.l s) • N.M s 1 + (N.G s*N.l s) • N.Ξ s) := by
  rw [← N.K_eq]
  rfl


lemma row_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.bracket
      (N.poly s - N.q s ^ 2 * N.ρ s + wedge N.Cx (fun i => N.srcY i s) +
       wedge (N.F s • N.M s 0 - N.G s • N.IX s) (N.Ξ s) + N.weight s * (N.Φ s).det) s := by
  have hx := N.M_diff hs hn 0
  have hy := N.M_diff hs hn 1
  have hi : ∀ i, HasDerivAt (fun t => N.IX t i) ((N.κ s • N.M s 0) i) s := N.IX_diff hs hn
  have hb : ∀ i, HasDerivAt (fun t => N.B t 0 i) ((N.weight s • N.Φ s 0) i) s :=
    N.B_diff hs hn 0
  have hc : ∀ i, HasDerivAt (fun t => N.Cy t i)
      (((2*N.Λ s*N.G s) • N.M s 1 + N.G s • N.Ξ s) i) s := N.Cy_diff hs hn
  have h₁ := (N.κ_diff hs.le).mul (wedge_diff hi hy)
  have h₂ := (N.ratio_diff hs.le).mul ((wedge_diff (X := fun _ => N.Cx)
      (X' := 0) (fun _ => hasDerivAt_const _ _) hy).sub
      ((N.G₁_diff hs.le).mul (wedge_diff hx hy)))
  refine ((h₁.add h₂).add (wedge_diff hb hc)).congr_deriv ?_
  simp only [Pi.sub_apply,Pi.mul_apply,wzero_left,zero_add,poly,← N.M_det s,
    wedge_det,N.srcY_eq]
  rw [neg_mul,← sub_eq_add_neg,← add_assoc (_ - _),← sub_eq_iff_eq_add]
  exact wedge_identity (N.G_pos hs.le) (N.U hs.le) (l := N.l s)
    (N.M s 0) (N.M s 1) (N.Dm s 0) (N.Dm s 1) N.Cx (N.Cy s) (N.IX s) (N.Ξ s)


def adjustment (s : ℝ) :=
  wedge (N.IX s) (N.H 1) + wedge (N.H 0) (N.IY s) + wedge N.Cx (N.IY s)

lemma adjustment_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt N.adjustment (N.κ s * wedge (N.M s 0) (N.H 1) +
      N.K s * wedge (N.H 0) (N.M s 1) + N.G s * N.l s * wedge (N.H 0) (N.Ξ s) +
        wedge N.Cx (fun i => N.srcY i s)) s := by
  have hi : ∀ i, HasDerivAt (fun t => N.IX t i) ((N.κ s • N.M s 0) i) s := N.IX_diff hs hn
  have hj : ∀ i, HasDerivAt (fun t => N.IY t i) ((fun i => N.srcY i s) i) s :=
    N.IY_diff hs hn
  have h₁ := wedge_diff hi (Y := fun _ => N.H 1) (Y' := 0) (fun _ => hasDerivAt_const _ _)
  have h₂ := wedge_diff (X := fun _ => N.H 0) (X' := 0) (fun _ => hasDerivAt_const _ _) hj
  have h₃ := wedge_diff (X := fun _ => N.Cx) (X' := 0) (fun _ => hasDerivAt_const _ _) hj
  refine ((h₁.add h₂).add h₃).congr_deriv ?_
  simp only [wzero_left,wzero_right,zero_add,add_zero,wscale_left,N.srcY_eq,wadd_right,
    wscale_right,N.K_eq]
  ring

def operator (s : ℝ) := N.first s + N.bracket s - N.adjustment s + N.concomitant s

def row (s : ℝ) := rowOne (N.M s) N.H (N.IX s) (N.F s) (N.G s) (N.l s)

lemma row_eq (s : ℝ) :
    N.row s = (-N.F s) • N.M s 0 + N.G s • (N.IX s + N.l s • N.H 0) := rfl

def drift (s t : ℝ) := linear (N.M s) N.H N.d (N.κ s) (N.K s) t


def impact (s : ℝ) :=
  N.y * N.κ s ^ 2 / 4 * N.ρ s + N.y * N.κ s * wedge (N.IX s) (N.Dm s 1)

def electromagnetic (s : ℝ) :=
  N.q s ^ 2 * N.ρ s + wedge (N.row s) (N.Ξ s) +
    N.F s * N.j s * N.ρ s + N.focused s + 2*N.source s

/-- Radial Green, angular row transfer, focusing and the complex optical
square, all before introducing the normal-connection current. -/
lemma operator_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (t : ℝ) :
    HasDerivAt N.operator
      (N.d * N.κ s * t - N.drift s t - N.impact s - N.electromagnetic s -
        N.dir s - N.optical s) s := by
  refine ((((N.first_diff hs hn).add (N.row_diff hs hn)).sub
    (N.adjustment_diff hs hn)).add (N.optical_diff hs hn)).congr_deriv ?_
  simp only [drift,linear,poly,impact,electromagnetic,N.row_eq,wsub_left,wadd_left,wscale_left]
  ring

lemma first_cont : ContinuousOn N.first (Ici 0) :=
  (N.F_cont.mul N.X.continuousOn_P).sub ((N.F₁_cont.mul N.ρ_cont).div_const 2)

lemma bracket_cont : ContinuousOn N.bracket (Ici 0) := by
  have h₁ := (wedge_cont N.IX_cont (N.M_cont 1))
  have h₂ := wedge_cont (X := fun _ => N.Cx) (fun _ => continuousOn_const) (N.M_cont 1)
  have h₃ := wedge_cont (N.M_cont 0) (N.M_cont 1)
  have h₄ := wedge_cont (N.B_cont 0) N.Cy_cont
  have hκ : ContinuousOn N.κ (Ici 0) := N.h.k_cont
  exact (((continuousOn_const.mul hκ).neg.mul h₁).add
    ((N.F_cont.div N.G_cont (fun _ hs => (N.G_pos hs).ne')).mul
      (h₂.sub (N.G₁_cont.mul h₃)))).add h₄

lemma adjustment_cont : ContinuousOn N.adjustment (Ici 0) :=
  ((wedge_cont N.IX_cont (Y := fun _ => N.H 1) (fun _ => continuousOn_const)).add
    (wedge_cont (X := fun _ => N.H 0) (fun _ => continuousOn_const) N.IY_cont)).add
      (wedge_cont (X := fun _ => N.Cx) (fun _ => continuousOn_const) N.IY_cont)

lemma operator_cont : ContinuousOn N.operator (Ici 0) :=
  ((N.first_cont.add N.bracket_cont).sub N.adjustment_cont).add N.concomitant_cont

lemma operator_zero :
    N.operator 0 = -((1-N.θ.val^2) * N.ρ 0 / (2*N.a)) := by
  have hi : N.F₁ 0 = (1-N.θ.val^2)/N.a := N.h.f'_initial
  simp [operator,first,bracket,N.B_zero,adjustment,N.concomitant_zero,N.F_zero,hi,
    wedge,IX,IY]
  ring

end Beam

end RN


end

end NullPenrose.ShearedFit
