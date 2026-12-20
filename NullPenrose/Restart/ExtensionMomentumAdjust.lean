module

public import NullPenrose.Restart.ExtensionMomentumFrame

/-!
# Corrections of the normal connection and transverse trace
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData (gamma Directional)
open GaugeData.Leg

namespace ExtensionMomentum

/-- Change the components with one generator and one angular index,
and the angular trace. All other components stay fixed. -/
def correction (G : Mat) (X : Coord) (w : ℝ) (i j : Index) : ℝ :=
  if i = 1 ∧ j ∈ screen 0 1 then X j
  else if j = 1 ∧ i ∈ screen 0 1 then X i
  else if i ∈ screen 0 1 ∧ j ∈ screen 0 1 then w * G i j
  else 0

def adjust (g : Coord → Mat) (X : Coord → Coord) (w : Coord → ℝ) (p : Coord) : Mat :=
  Matrix.of fun i j => g p i j + p 0 * correction (g p) (X p) (w p) i j

variable {g : Coord → Mat} {X : Coord → Coord} {w : Coord → ℝ}
  {p : Coord} {Ω : Set Coord} {i j k : Index}

lemma correction_mixed (G : Mat) (Y : Coord) (r : ℝ) (hi : i ∈ screen 0 1) :
    correction G Y r 1 i = Y i := by simp [correction, hi]

lemma correction_angular (G : Mat) (Y : Coord) (r : ℝ)
    (hi : i ∈ screen 0 1) (hj : j ∈ screen 0 1) :
    correction G Y r i j = r * G i j := by
  simp [correction, hi, hj, (mem_screen.mp hi).2, (mem_screen.mp hj).2]

lemma correction_symmetric {G : Mat} (h : G.IsSymm) (Y : Coord) (r : ℝ) (i j : Index) :
    correction G Y r i j = correction G Y r j i := by
  have hh := h.apply i j
  simp only [correction, mem_screen]
  split_ifs <;> first | rfl | grind

lemma adjust_symmetric (hs : ∀ z, (g z).IsSymm) (X : Coord → Coord) (w : Coord → ℝ)
    (z : Coord) : (adjust g X w z).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [adjust, Matrix.of_apply, correction_symmetric (hs z) _ _ j i, (hs z).apply i j]

lemma adjust_value (g : Coord → Mat) (X : Coord → Coord) (w : Coord → ℝ) (hp : p 0 = 0) :
    adjust g X w p = g p := by ext; simp [adjust,hp]

section
variable (hg : matrixSmooth g) (hX : ContDiff ℝ ∞ X) (hw : ContDiff ℝ ∞ w)
include hg hX hw

lemma correction_smooth (i j : Index) :
    ContDiff ℝ ∞ (fun z => correction (g z) (X z) (w z) i j) := by
  unfold correction
  split_ifs <;> first | exact contDiff_pi.mp hX _ | exact hw.mul (hg _ _) | exact contDiff_const

theorem adjust_smooth : matrixSmooth (adjust g X w) := by
  intro i j
  exact (hg i j).add ((show ContDiff ℝ ∞ (fun z : Coord => z 0) by fun_prop).mul
    (correction_smooth hg hX hw i j))

theorem adjust_pd (hp : p 0 = 0) (k i j : Index) :
    pdM (adjust g X w) p k i j =
      pdM g p k i j + if k = 0 then correction (g p) (X p) (w p) i j else 0 := by
  have h₀ := Directional.of_smooth (p := p)
    (show ContDiff ℝ ∞ (fun z : Coord => z 0) by fun_prop) k
  have hd := (Directional.of_smooth (p := p) (hg i j) k).add
    (h₀.mul (Directional.of_smooth (correction_smooth hg hX hw i j) k))
  change pd k (fun z => g z i j + z 0 * correction (g z) (X z) (w z) i j) p = _
  rw [hd.pd_eq, Component.pd_coordinate, hp]
  simp [Component.unit, pdM, eq_comm, ite_mul]

end

namespace Frame

variable (F : Frame g Ω) (hX : ContDiff ℝ ∞ X) (hw : ContDiff ℝ ∞ w)
include F hX hw

theorem adjust : Frame (ExtensionMomentum.adjust g X w) Ω := by
  refine ⟨adjust_smooth F.smooth hX hw, adjust_symmetric F.symmetric X w, F.through,
    F.axis, ?_, ?_⟩
  · intro z hz
    rw [adjust_value _ _ _ (F.axis z hz)]; exact F.block z hz
  intro z hz
  rw [adjust_pd F.smooth hX hw (F.axis z hz), F.affine z hz]
  simp [correction, not_v]

theorem tangent (hp : p ∈ Ω) (hk : k ≠ 0) :
    pdM (ExtensionMomentum.adjust g X w) p k = pdM g p k := by
  ext i j
  rw [adjust_pd F.smooth hX hw (F.axis p hp), ite_eq_right hk, add_zero]

theorem adjust_theta (hp : p ∈ Ω) : theta (ExtensionMomentum.adjust g X w) p = theta g p := by
  simp only [theta, GaugeData.Leg.expansion, adjust_value _ _ _ (F.axis p hp),
    F.tangent hX hw hp (by decide : (1:Index) ≠ 0)]

end Frame

end ExtensionMomentum
end NullPenrose.ShearedFit.RN.Pulse.Development
