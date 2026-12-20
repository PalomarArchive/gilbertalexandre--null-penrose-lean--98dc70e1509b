module

public import NullPenrose.Restart.CornerActualCongrUnique
public import NullPenrose.Restart.CornerGoursat
public import NullPenrose.Restart.CornerStereoTargets

/-!
# Smooth differential equations on a signed transverse interval
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

abbrev Base := ℝ × Plane

def atPoint (x : Plane) (t : ℝ) := toChart (t,0,x)
def angular (p : Coord) := (fromChart p).2.2

lemma point_angle (x : Plane) (t : ℝ) : angular (atPoint x t) = x := by
  simp only [angular,atPoint,from_to]

lemma point_eq {p : Coord} (h : p 0 = 0) : atPoint (angular p) (p 1) = p := by
  rw [atPoint,← h]
  exact to_from p

lemma point_update (x : Plane) (t r : ℝ) : update (atPoint x t) 1 r = atPoint x r := by
  funext i
  fin_cases i <;> rfl

lemma point_mem {D : Set Plane} {O : Set ℝ} {t : ℝ} {x : Plane}
    (ht : t ∈ O) (hx : x ∈ D) : atPoint x t ∈ LegStrip 0 1 O D := by
  exact ⟨rfl,ht,(point_angle x t).symm ▸ hx⟩

lemma t_smooth : ContDiff ℝ ∞ (fun z : Base => atPoint z.2 z.1) :=
  toChart.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

lemma angular_smooth : ContDiff ℝ ∞ angular := fromChart.contDiff.snd.snd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Force (E : Type) := Coord → E → E

def Smooth (F : Force E) (O : Set ℝ) (D : Set Plane) :=
  ∀ p ∈ LegStrip 0 1 O D, ∀ y : E, ContDiffAt ℝ ∞ (uncurry F) (p,y)

def autonomize (F : Force E) (z : Base × E) : Base × E :=
  ((1,0),F (atPoint z.1.2 z.1.1) z.2)

variable {F : Force E} {O : Set ℝ} {D : Set Plane}

lemma Smooth.autonomous (h : Smooth F O D) {z : Base × E}
    (ht : z.1.1 ∈ O) (hx : z.1.2 ∈ D) :
    ContDiffAt ℝ ∞ (autonomize F) z :=
  contDiffAt_const.prodMk (ContDiffAt.comp (g := uncurry F) z (h _ (point_mem ht hx) z.2)
    ((t_smooth.contDiffAt.comp z contDiffAt_fst).prodMk contDiffAt_snd))

lemma clock_rate (x : Plane) (s : ℝ) :
    HasDerivAt (fun t => (t,x)) (1,0) s :=
  (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
