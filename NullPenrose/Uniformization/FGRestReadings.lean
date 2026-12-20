module

public import NullPenrose.Uniformization.FGRestCriterion

/-!
# AdS equality on the supplied Gaussian sheet

Compute the optimizing observer and its change of angular scale.
The equality criterion then uses only the original metric, transverse
derivatives and Einstein contractions in the given coordinates. The boost
of the supplied wall labels need not itself be optimal.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open EM NullPenrose.ChargedPenrose AffineChart

variable {A : Data} {S : Source} {O : Observer} {W U : TwoForm}
    {P : ℝ → Cyl → Event} {q : Base → Endo} {b c : V3 → ℝ}

def RestReadings (M : Raw) (ν a Q : ℝ) (b c : V3 → ℝ) : Prop :=
  ∀ x ∈ S2, 0 < c x ∧
    (∀ b, b ⬝ᵥ x = 0 → M.d (atH (0,x)) other ell (horizontal b)/2 =
      fderiv ℝ c x b / c x) ∧
    ∀ s ≥ 0, let y := atH (s,x)
      ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
        let i := horizontal u
        let j := horizontal v
        M.g y i j = ((a+c x*s)/b x)^2*(u ⬝ᵥ v) ∧
        (M.g y i i = 1 → M.g y j j = 1 → M.g y i j = 0 →
          M.einstein ν y i j ell other = Q^2/(a+c x*s)^4 ∧
          (s = 0 → M.K y i other i + M.K y j other j = 0))

theorem readings_iff {ν a Q : ℝ} :
    WeightedRN (S.sheet ν) a Q b c ↔ RestReadings S.M ν a Q b c := by
  constructor
  · intro h x hx
    obtain ⟨y,rfl⟩ := Relabel.unit hx
    refine ⟨h.expanding y,?_,?_⟩
    · intro u hu
      have ht := h.torsion y u hu
      change tproj (pt y) (S.M.torsion (0,pt y)) ⬝ᵥ u = _ at ht
      rwa [tproj_dot_tan hu,S.M.torsion_dot] at ht
    · intro s hs
      dsimp only
      intro u v hu hv
      refine ⟨?_,fun huu hvv huv => ?_⟩
      · have ht := h.metric y s hs v u hv hu
        change S.angular (s,pt y) v ⬝ᵥ u = _ at ht
        rwa [S.angular_pair,dotProduct_comm v u] at ht
      · have ht := standard (S.split (s,pt y) (pt_dot_self _) hs) hu hv huu hvv huv
        have he : S.density ν (y,s) = _ := h.energy y s hs
        rw [← Source.point_eq (x := y) hs] at ht
        rw [S.density_eq ν ht,Source.point_eq hs,Tetrad.einstein_standard] at he
        refine ⟨he,?_⟩
        intro hz
        subst s
        have hp : S.trace (y,0) = 0 := h.pressure y
        rwa [S.trace_eq ht,Source.point_eq (s := 0) le_rfl] at hp
  · intro h
    have H (x : Sph) := h (pt x) (pt_dot_self x)
    have ht (x : Sph) (s : ℝ) (hs : 0 ≤ s) (i j : Event)
        (hij : (Tetrad.standard i j).Valid S.M (atH (s,pt x))) :
        S.M.einstein ν (atH (s,pt x)) i j ell other = Q^2/(a+c (pt x)*s)^4 ∧
        (s = 0 → S.M.K (atH (s,pt x)) i other i + S.M.K (atH (s,pt x)) j other j = 0) := by
      have hs' := S.split (s,pt x) (pt_dot_self _) hs
      have hi : horizontal i.2.2 = i := horizontal_of_orthogonal hs' hij.lu hij.nu
      have hj : horizontal j.2.2 = j := horizontal_of_orthogonal hs' hij.lv hij.nv
      have hp := ((H x).2.2 s hs i.2.2 j.2.2 hij.hu hij.hv).2
      rw [hi,hj] at hp
      exact hp hij.uu hij.vv hij.uv
    refine ⟨fun x => (H x).1,?_,?_,?_,?_⟩
    · intro x t hs u v hu hv
      change S.angular (t,pt x) u ⬝ᵥ v = _
      rw [S.angular_pair,dotProduct_comm u v]
      exact ((H x).2.2 t hs v u hv hu).1
    · intro x
      obtain ⟨⟨i,j⟩,hv⟩ := S.valid (x,0)
      change S.trace (x,0) = 0
      rw [S.trace_eq hv,Source.point_eq (s := 0) le_rfl]
      rw [Source.point_eq (s := 0) le_rfl] at hv
      exact (ht x 0 le_rfl i j hv).2 rfl
    · intro x u hu
      change tproj (pt x) (S.M.torsion (0,pt x)) ⬝ᵥ u = _
      rw [tproj_dot_tan hu,S.M.torsion_dot]
      exact (H x).2.1 u hu
    · intro x s hs
      obtain ⟨⟨i,j⟩,hv⟩ := S.valid (x,s)
      change S.density ν (x,s) = _
      rw [S.density_eq ν hv,Source.point_eq hs,Tetrad.einstein_standard]
      rw [Source.point_eq hs] at hv
      exact (ht x s hs i j hv).1


/-- The criterion is in the supplied coordinates. The rest observer is
an output and is selected from the boundary charge alone. -/
theorem rest_observed {F k : Base → V3} {T : ℝ → V3 → ℝ}
    (m : Matter S W U A.nu) (D : Compactification A W P) (E : Compactification A U P)
    (hq : Metric S q) (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let Q := measuredCharge q W
    let d := LastCut.chargeD A.L (LastCut.aspect A)
    let e := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖d‖ < e ∧ Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ≤ e ∧
    (∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ inner ℝ (WithLp.toLp 2 v : Fit.E3) d = -‖d‖ ∧
      Real.sinh t = ‖d‖ / mCharged A.nu Q a ∧
      let b := fun x => Real.cosh t * Boost.raw O.v (-O.t) x +
        Real.sinh t * (v ⬝ᵥ Boost.num O.v (-O.t) x)
      ∃ c : V3 → ℝ, ContDiff ℝ 5 c ∧
        (∀ w, c (nVec w.1 w.2) = b (nVec w.1 w.2) *
          deriv (fun s => Real.sqrt (Real.sqrt (level q w s))) 0) ∧
        (e = Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ↔
          ChargedPenrose.ae A.nu Q ≤ a ∧ RestReadings S.M A.nu a Q b c)) ∧
    ChargedLimit A S.M W U P := by
  obtain ⟨hi,ha,h₁,h₂,ht,hb,⟨d,hd,hv,_⟩,hl⟩ := observed_iff m D E hq hF hw hj
  refine ⟨hi,ha,h₁,h₂,ht,hb,?_,hl⟩
  obtain ⟨V,hV,hR⟩ := rest_boundary m D E hF hw hj
  dsimp only
  rw [measuredCharge_eq hq,LastCut.energy,LastCut.dipole,hq.area.2]
  let c := weight O V * d
  have hc : ContDiff ℝ 5 c := ((weight_smooth O V).of_le (by simp)).mul hd
  have he (x : Sph) : c (pt x) = weight O V (pt x) * (S.sheet A.nu).speed x :=
    congrArg (weight O V (pt x) * ·) (hq.speed hv x)
  refine ⟨V.v,V.t,V.unit,hV.axis,hV.rapidity,c,hc,fun w => ?_,?_⟩
  · exact congrArg (weight O V (nVec w.1 w.2) * ·) (hv w)
  · exact hR.trans (and_congr_right' ((weighted_iff (hc.of_le (by norm_num)) he).trans
      readings_iff))

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
