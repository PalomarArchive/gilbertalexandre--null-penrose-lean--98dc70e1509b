module

public import NullPenrose.Restart.CompanionPotential

/-!
# Normal connection on the incoming leg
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


def gradient (a : Index) (q : Coord) :=
  pd 1 (pd a C.area) q - pd 1 C.area q * pd a C.area q / C.area q

def xSource (q : Coord) :=
  C.gradient 2 q + 4 * (C.area q * C.electric q * C.t q + C.magnetic q * C.z q)

def ySource (q : Coord) :=
  C.gradient 3 q + 4 * (C.area q * C.electric q * C.z q - C.magnetic q * C.t q)

def x (q : Coord) := primitive C.xSource q / C.area q
def y (q : Coord) := primitive C.ySource q / C.area q

lemma smooth_gradient (a : Index) : ContDiff ℝ ∞ (C.gradient a) :=
  (pd_smooth (pd_smooth C.area_smooth a) 1).sub
    (((pd_smooth C.area_smooth 1).mul (pd_smooth C.area_smooth a)).div
      C.area_smooth (fun q => (C.area_pos q).ne'))

lemma smooth_xSource : ContDiff ℝ ∞ C.xSource :=
  (C.smooth_gradient 2).add (contDiff_const.mul
    (((C.area_smooth.mul C.smooth_electric).mul C.t_smooth).add
      (C.smooth_magnetic.mul C.z_smooth)))

lemma smooth_ySource : ContDiff ℝ ∞ C.ySource :=
  (C.smooth_gradient 3).add (contDiff_const.mul
    (((C.area_smooth.mul C.smooth_electric).mul C.z_smooth).sub
      (C.smooth_magnetic.mul C.t_smooth)))

lemma smooth_x : ContDiff ℝ ∞ C.x :=
  (primitive_smooth C.smooth_xSource).div C.area_smooth (fun q => (C.area_pos q).ne')

lemma smooth_y : ContDiff ℝ ∞ C.y :=
  (primitive_smooth C.smooth_ySource).div C.area_smooth (fun q => (C.area_pos q).ne')

lemma mixed₂ (q : Coord) :
    C.area q * pd 1 C.x q + pd 1 C.area q * C.x q = C.xSource q :=
  partial_density (g := fun _ => 0) C.area_smooth C.smooth_x C.smooth_xSource
    contDiff_const (fun _ _ _ _ => rfl)
    (fun y => by rw [zero_add]; exact mul_div_cancel₀ _ (C.area_pos y).ne') q

lemma mixed₃ (q : Coord) :
    C.area q * pd 1 C.y q + pd 1 C.area q * C.y q = C.ySource q :=
  partial_density (g := fun _ => 0) C.area_smooth C.smooth_y C.smooth_ySource
    contDiff_const (fun _ _ _ _ => rfl)
    (fun y => by rw [zero_add]; exact mul_div_cancel₀ _ (C.area_pos y).ne') q

lemma initial_shift {q : Coord} (hv : q 1 = 0) : C.x q = 0 ∧ C.y q = 0 := by
  simp [x,y,primitive_start _ hv]
end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
