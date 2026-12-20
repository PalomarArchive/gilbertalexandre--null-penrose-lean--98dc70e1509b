module

public import NullPenrose.Characteristic.ShearFlux

/-!
# Ambient representatives for tilted matter and connection

The regular current is reconstructed by differentiating the coframe
and the original connection. Its two endpoint values only enter through
the continuous extension.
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

open Optics Polar

namespace Physical

variable (S : Physical)

def shiftW (B : V3 → V3) (z : Base) : V3 :=
  S.W z.1 z.2 + z.1 • dual (S.B z) (B z.2) - B z.2

def shiftJ (B : V3 → V3) (z : Base) : V3 :=
  S.J z - (2*z.1*S.j z) • B z.2

def pairing (F G : Base → V3) (z : Base) : ℝ := S.hInv z (F z) ⬝ᵥ G z / S.q z

def shiftE (B : V3 → V3) (z : Base) : ℝ :=
  S.e z.1 z.2 - z.1 * S.pairing S.J (B ∘ Prod.snd) z +
    z.1^2 * S.j z * S.pairing (B ∘ Prod.snd) (B ∘ Prod.snd) z

def density (W : Base → V3) (e : Base → ℝ) (z : Base) : ℝ :=
  S.hInv z (W z) ⬝ᵥ W z + S.q z * e z

lemma shiftW_C1 {B : V3 → V3} (hB : ContDiff ℝ 1 B) : ContDiff ℝ 1 (S.shiftW B) :=
  (S.hW.add (contDiff_fst.smul (S.B_dual_C1.clm_apply (hB.comp contDiff_snd)))).sub
    (hB.comp contDiff_snd)

lemma shiftJ_cont {B : V3 → V3} (hB : Continuous B) : Continuous (S.shiftJ B) :=
  S.J_cont.sub (((continuous_const.mul continuous_fst).mul S.j_cont).smul
    (hB.comp continuous_snd))

lemma pairing_cont {F G : Base → V3} (hF : Continuous F) (hG : Continuous G) :
    Continuous (S.pairing F G) :=
  ((S.hInv_C2.continuous.clm_apply hF).dotProduct hG).div S.q_C2.continuous
    (fun z => (S.q_pos z).ne')

lemma shiftE_cont {B : V3 → V3} (hB : Continuous B) : Continuous (S.shiftE B) :=
  (S.he.sub (continuous_fst.mul (S.pairing_cont S.J_cont (hB.comp continuous_snd)))).add
    (((continuous_fst.pow 2).mul S.j_cont).mul
      (S.pairing_cont (hB.comp continuous_snd) (hB.comp continuous_snd)))

lemma density_cont {W : Base → V3} {e : Base → ℝ} (hW : Continuous W) (he : Continuous e) :
    Continuous (S.density W e) :=
  ((S.hInv_C2.continuous.clm_apply hW).dotProduct hW).add (S.q_C2.continuous.mul he)

variable (ω : ℝ × ℝ) {s : ℝ}

lemma shiftW_project {B : V3 → V3} (hs : s ∈ Icc 0 (S.X ω).T)
    (hb : B (nVec ω.1 ω.2) ⬝ᵥ nVec ω.1 ω.2 = 0) :
    let x := nVec ω.1 ω.2
    project (axes ω) (S.shiftW B (s,x)) =
      Tilt.torsion (S.X ω) (project (axes ω) (B x)) s (components S.W ω s) := by
  dsimp only [shiftW]
  rw [project_sub, project_add, project_smul, block_apply (axes_frame ω) _ hb,
    S.block_B_dual ω hs]
  rfl

lemma shiftJ_project (B : V3 → V3) (hs : s ∈ Icc 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    project (axes ω) (S.shiftJ B (s,x)) =
      Tilt.current (S.X ω) (project (axes ω) (B x)) s (project (axes ω) (S.J (s,x))) := by
  dsimp only [shiftJ]
  rw [project_sub, project_smul, S.j_eq ω hs]
  rfl

lemma shiftE_eq (B : V3 → V3) (hs : s ∈ Icc 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    S.shiftE B (s,x) =
      Tilt.energy (S.X ω) (project (axes ω) (B x)) s (project (axes ω) (S.J (s,x))) (S.e s x) := by
  dsimp only [shiftE, pairing, Function.comp_apply]
  rw [Tilt.gram_project _ ω hs, Tilt.gram_project _ ω hs, S.j_eq ω hs]
  rfl

lemma density_eq (W : Base → V3) (e : Base → ℝ) (hs : s ∈ Icc 0 (S.X ω).T) :
    let z := (s,nVec ω.1 ω.2)
    S.density W e z = Tilt.cost (S.X ω) s (project (axes ω) (W z)) (e z) := by
  dsimp only [density, Tilt.cost]
  rw [Tilt.square_pair S ω hs, Tilt.area S ω hs]

lemma cost_ambient (hs : s ∈ Icc 0 (S.X ω).T) :
    S.cost ω s = S.density S.W.uncurry S.e.uncurry (s,nVec ω.1 ω.2) := by
  rw [S.density_eq ω _ _ hs, Tilt.cost_eq S ω hs.1]
  rfl

lemma tilted_cost {B : V3 → V3} (hs : s ∈ Icc 0 (S.X ω).T)
    (hb : B (nVec ω.1 ω.2) ⬝ᵥ nVec ω.1 ω.2 = 0) :
    let x := nVec ω.1 ω.2
    Tilt.tiltedCost S ω (project (axes ω) (B x)) s =
      S.density (S.shiftW B) (S.shiftE B) (s,x) := by
  dsimp only
  rw [S.density_eq ω _ _ hs, S.shiftW_project ω hs hb, S.shiftE_eq ω B hs]
  rfl

lemma shifted_int {B : V3 → V3} (hB : ContDiff ℝ 1 B)
    (hb : B (nVec ω.1 ω.2) ⬝ᵥ nVec ω.1 ω.2 = 0) :
    IntervalIntegrable (Tilt.tiltedCost S ω (project (axes ω) (B (nVec ω.1 ω.2))))
      volume 0 (S.X ω).T := by
  have hc : Continuous fun s =>
      S.density (S.shiftW B) (S.shiftE B) (s,nVec ω.1 ω.2) :=
    (S.density_cont (S.shiftW_C1 hB).continuous (S.shiftE_cont hB.continuous)).comp
      (continuous_id.prodMk continuous_const)
  refine (hc.continuousOn.congr ?_).intervalIntegrable
  rw [uIcc_of_le (S.X ω).hT.le]
  exact fun _ hs => S.tilted_cost ω hs hb

end Physical

end

end NullPenrose.ShearedFit
