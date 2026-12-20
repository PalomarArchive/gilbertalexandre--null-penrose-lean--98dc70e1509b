module

public import NullPenrose.ShearedComplete.FitInfinite
public import NullPenrose.ShearedComplete.D3JetTail

/-!
# # Intrinsic smoothness assumptions for the one-break fit

We only examine the time function and delay on the sphere. Angular
derivatives at infinity are taken after projecting to the tangent bundle
and extending radially in the label. In particular the arbitrary normal
and mixed components of a coframe representative cost no estimates.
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


namespace D2

namespace Piece

/-- The two-tensor on the unit sphere determined by the coframe minus
its affine leading term, extended to nearby labels along radial lines. -/
def screen (P : Piece) (z : Base) : Endo :=
  tangentPart (nrm z.2) (P.residue (z.1,nrm z.2))

lemma screen_eq (P : Piece) {x : V3} (hx : x ∈ S2) (s : ℝ) :
    Tensor.adjugate x (P.screen (s,x)) = P.coefficient (s,x) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  let F := axes_frame (θ,φ)
  rw [screen,nrm_of_unit hx,coefficient,Extension.lift_eq _ hx]
  unfold Tensor.adjugate
  apply Angular.tangent_ext F
  rw [block_sub,block_sub,block_tangentPart F,tr_block F,tr_block F,block_tangentPart F]

end Piece

namespace Datum

def timeField (S : Datum) := S.T ∘ nrm

def delayField (S : Datum) := S.u ∘ nrm

def remainder (S : Datum) (P : Piece) (z : Base) :=
  Tensor.adjugate z.2 (P.screen z) - S.delayField z.2 • ContinuousLinearMap.id ℝ V3


/-- The smooth time, coframe and delay from D1–D3. The last condition
needs only bounded angular jets of E−sI at the end. -/
structure Smooth (S : Datum) : Prop where
  time : ∀ x ∈ S2, ContDiffAt ℝ (⊤ : ℕ∞) S.timeField x
  delay : ∀ x ∈ S2, ContDiffAt ℝ (⊤ : ℕ∞) S.delayField x
  inside : ∀ x ∈ S2, ∀ t ∈ Icc 0 (S.T x), ContDiffAt ℝ (⊤ : ℕ∞) S.inside.screen (t,x)
  outside : ∀ x ∈ S2, ∀ t ≥ S.T x, ContDiffAt ℝ (⊤ : ℕ∞) S.outside.screen (t,x)
  angular : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ t in atTop, ∀ x ∈ S2,
    ‖iteratedFDeriv ℝ n (fun y => S.outside.screen (t,y)) x‖ ≤ C

variable {S : Datum} {s : ℝ} {x : V3} {R : ℝ}

lemma timeField_eq (S : Datum) (hx : x ∈ S2) : S.timeField x = S.T x := by
  rw [timeField,Function.comp_apply,nrm_of_unit hx]

lemma delayField_eq (S : Datum) (hx : x ∈ S2) : S.delayField x = S.u x := by
  rw [delayField,Function.comp_apply,nrm_of_unit hx]

lemma remainder_eq (S : Datum) (hx : x ∈ S2) (s : ℝ) :
    S.atlas.perturbation s x = S.remainder (S.atPoint (s,x)) (s,x) := by
  have he := S.expansion hx s
  rw [Layers.C,Residual.C,Piece.C] at he
  rw [remainder,Piece.screen_eq _ hx,S.delayField_eq hx,Layers.perturbation]
  linear_combination (norm := module) he


def fromScreen (z : (V3 × ℝ) × Endo) : Endo :=
  Tensor.adjugate z.1.1 z.2 - z.1.2 • ContinuousLinearMap.id ℝ V3

lemma fromScreen_smooth : ContDiff ℝ (⊤ : ℕ∞) fromScreen :=
  (smooth_adjugate contDiff_fst.fst contDiff_snd).sub
    (contDiff_fst.snd.smul contDiff_const)

lemma Smooth.remainder_at (h : S.Smooth) {P : Piece} (hx : x ∈ S2)
    (hp : ContDiffAt ℝ (⊤ : ℕ∞) P.screen (s,x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (S.remainder P) (s,x) := by
  exact fromScreen_smooth.contDiffAt.comp (f := fun z : Base => ((z.2,S.delayField z.2),P.screen z))
    (s,x) ((contDiffAt_snd.prodMk ((h.delay x hx).comp (g := S.delayField) (s,x) contDiffAt_snd)).prodMk hp)


lemma Smooth.bounded (h : S.Smooth) (hr : ∀ x ∈ S2, S.T x ≤ R) :
    UniformJets (fun t x => S.remainder S.outside (t+R,x)) S2 := by
  have hD (t) (ht : R ≤ t) (x) (hx : x ∈ S2) :=
    h.outside x hx t ((hr x hx).trans ht)
  have hB := UniformJets.of_eventually (f := S.outside.screen) isCompact_S2 hD h.angular
  have hi (x) (hx : x ∈ S2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (y,S.delayField y)) x :=
    contDiffAt_id.prodMk (h.delay x hx)
  have he (t) (ht : 0 < t) (x) (hx : x ∈ S2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y => S.outside.screen (t+R,y)) x :=
    (hD _ (le_add_of_nonneg_left ht.le) x hx).comp x (contDiffAt_const.prodMk contDiffAt_id)
  exact ((UniformJets.static isCompact_S2 hi).prodMk hB (fun _ _ => hi) he).comp_smooth
    (fun t ht x hx => (hi x hx).prodMk (he t ht x hx)) fromScreen_smooth


def moment (S : Datum) (P : Probe) (a R : ℝ) : Arg → ℝ :=
  P.sliced a S.timeField (S.remainder S.inside) (S.remainder S.outside) R

variable {a : ℝ} {p : Arg} {P : Probe}

lemma maximal_time (S : Datum) : ∃ R, ∀ x ∈ S2, S.T x ≤ R := by
  obtain ⟨R,hr⟩ := isCompact_S2.exists_bound_of_continuousOn S.time.continuous.continuousOn
  exact ⟨R,fun x hx => (Real.le_norm_self _).trans (hr x hx)⟩

lemma moment_eq (S : Datum) (P : Probe) (h : Sub uncharged a (impact p))
    (hx : p.1 ∈ S2) (hr : S.T p.1 ≤ R) :
    S.moment P a R p = P.total S.atlas a p := by
  apply P.sliced_eq h hx
  · rw [S.timeField_eq hx]
    exact (S.positive _ hx).le
  · rwa [S.timeField_eq hx]
  · intro t ht
    rw [S.timeField_eq hx] at ht
    rw [S.remainder_eq hx,atPoint,ite_eq_left ht.2]
  intro t ht
  rw [S.timeField_eq hx] at ht
  rw [S.remainder_eq hx,atPoint,ite_eq_right (not_le.mpr ht)]


lemma Smooth.moment_at (h : S.Smooth) (hP : P.Smooth) (hs : Sub uncharged a (impact p))
    (hx : p.1 ∈ S2) (hr : ∀ x ∈ S2, S.T x ≤ R) :
    ContDiffAt ℝ (⊤ : ℕ∞) (S.moment P a R) p := by
  refine hP.sliced hs hx ?_ ?_ (h.time p.1 hx) ?_ ?_ (h.bounded hr)
  · rw [S.timeField_eq hx]
    exact (S.positive _ hx).le
  · intro y hy
    rw [S.timeField_eq hy]
    exact hr y hy
  · intro t ht
    rw [S.timeField_eq hx] at ht
    exact h.remainder_at hx (h.inside p.1 hx t ht)
  intro y hy t ht
  rw [S.timeField_eq hy] at ht
  exact h.remainder_at hy (h.outside y hy t ht)

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
