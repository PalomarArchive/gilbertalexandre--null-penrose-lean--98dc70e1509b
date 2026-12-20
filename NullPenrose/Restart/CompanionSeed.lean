module

public import NullPenrose.Restart.CompanionReadings
public import NullPenrose.Restart.PulsePotential

/-!
# Free corner fields and integration along the short generators
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

/-- A scalar on the angular coordinate plane, pulled back to spacetime. -/
def Static (f : Scalar) : Prop :=
  ∀ p q : Coord, p 2 = q 2 → p 3 = q 3 → f p = f q

/-- Corner data in one stereographic chart. The expansion p and electric
scalar P are measured on the long leg. On the new leg the electric
scalar starts with the opposite sign. The components a, b are the
initial angular potential and e, f are the prescribed radiation. -/
structure Seed where
  s : Scalar
  p : Scalar
  θ : Scalar
  P : Scalar
  a : Scalar
  b : Scalar
  e : Scalar
  f : Scalar
  pos : ∀ z, 0 < s z
  hs : ContDiff ℝ ∞ s
  hp : ContDiff ℝ ∞ p
  hθ : ContDiff ℝ ∞ θ
  hP : ContDiff ℝ ∞ P
  ha : ContDiff ℝ ∞ a
  hb : ContDiff ℝ ∞ b
  he : ContDiff ℝ ∞ e
  hf : ContDiff ℝ ∞ f
  ss : Static s
  sp : Static p
  sθ : Static θ
  sP : Static P
  sa : Static a
  sb : Static b
  se : Static e
  sf : Static f

variable {f : Scalar}

def primitive (f : Scalar) (p : Coord) : ℝ := ∫ t in (0:ℝ)..p 1, f (update p 1 t)

lemma along (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (uncurry (fun p t => f (update p 1 t))) := by
  suffices h : ContDiff ℝ ∞ (fun z : Coord × ℝ => update z.1 (1:Index) z.2) from hf.comp h
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 1
  · simp only [hi,update_self]; fun_prop
  simp only [update_of_ne hi]
  fun_prop

lemma primitive_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (primitive f) :=
  (Pulse.primitive_smooth (along hf) 0).comp (show ContDiff ℝ ∞ (fun z : Coord => (z,z 1))
    by fun_prop)

lemma primitive_start (f : Scalar) {p : Coord} (hp : p 1 = 0) : primitive f p = 0 := by
  simp [primitive,hp]

lemma fundamental (hf : ContDiff ℝ ∞ f) (p : Coord) :
    pd 1 (primitive f) p = f p := by
  have hd := Pulse.primitive_diff (along hf) 0 p (p 1)
  simpa [pd,primitive] using hd.deriv

lemma Static.zero (h : Static f) (i : Index) (hi : i = 0 ∨ i = 1) (p : Coord) :
    pd i f p = 0 := by
  have he : (fun r => f (update p i r)) = fun _ => f p := by
    funext t
    exact h _ _ (update_of_ne (by rcases hi with rfl|rfl <;> decide) _ _)
      (update_of_ne (by rcases hi with rfl|rfl <;> decide) _ _)
  rw [pd,he,_root_.deriv_const]

end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
