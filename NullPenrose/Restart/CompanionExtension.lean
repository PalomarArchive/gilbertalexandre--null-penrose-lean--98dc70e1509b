module

public import NullPenrose.Restart.CompanionCross

/-!
# A smooth extension realizing the prescribed transverse jets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion

open NullPenrose.Characteristic

namespace Seed

variable (C : Seed)


variable (ν : ℝ)

def screen : Screen where
  s z := C.area z + z 0 * C.normal ν z
  x := C.x
  y := C.y
  hs := C.area_smooth.add ((show ContDiff ℝ ∞ (fun z : Coord => z 0) by fun_prop).mul
    (C.smooth_normal ν))
  hx := C.smooth_x
  hy := C.smooth_y

def metric := (C.screen ν).metric

variable {p : Coord}

lemma normal_const (q : Coord) : pd 0 C.area q = 0 := by
  have he : (fun r => C.area (update q 0 r)) = fun _ => C.area q := by
    funext t
    have h : update q 0 t (2 : Index) = q 2 := update_of_ne (by decide) _ _
    have k : update q 0 t (3 : Index) = q 3 := update_of_ne (by decide) _ _
    simp only [area,scale,raw,C.ss _ _ h k,C.static _ _ h k,update_of_ne (by decide : (1:Index) ≠ 0)]
  rw [pd,he,_root_.deriv_const]

lemma on_leg (hp : p 0 = 0) : (C.screen ν).s p = C.area p := by simp [screen,hp]

lemma normal_rate (hp : p 0 = 0) : pd 0 (C.screen ν).s p = C.normal ν p := by
  change pd 0 (fun z => C.area z + z 0 * C.normal ν z) p = _
  rw [partial_add C.area_smooth
    ((show ContDiff ℝ ∞ (fun z : Coord => z 0) by fun_prop).mul (C.smooth_normal ν)),
    C.normal_const,product_zero (C.smooth_normal ν) hp,ite_eq_left rfl,zero_add]

lemma tangent_rate {i : Index} (hi : i ≠ 0) (hp : p 0 = 0) :
    pd i (C.screen ν).s p = pd i C.area p :=
  tangent hi hp fun _ hy => C.on_leg ν hy

lemma transverse_rate (hp : p 0 = 0) :
    pd 0 (pd 1 (C.screen ν).s) p = C.crossSource ν p := by
  rw [Component.pd_mixed (C.screen ν).hs,
    tangent (g := C.normal ν) (by decide) hp (fun _ hy => C.normal_rate ν hy),C.cross]

lemma tangent_hessian {i j : Index} (hi : i ≠ 0) (hj : j ≠ 0) (hp : p 0 = 0) :
    pd i (pd j (C.screen ν).s) p = pd i (pd j C.area) p :=
  tangent hi hp fun _ hy => C.tangent_rate ν hj hy
end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
