module

public import NullPenrose.Restart.CompanionMomentum

/-!
# Incoming expansion from the transverse Einstein constraint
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


def laplacian (q : Coord) :=
  (pd 2 (pd 2 C.area) q + pd 3 (pd 3 C.area) q) / C.area q -
  (pd 2 C.area q ^ 2 + pd 3 C.area q ^ 2) / C.area q ^ 2

def crossSource (ν : ℝ) (q : Coord) :=
  (pd 2 C.x q + pd 3 C.y q) / 2 + (C.x q ^ 2 + C.y q ^ 2) / 4 +
    C.laplacian q / 2 + C.area q * C.electric q ^ 2 +
    C.magnetic q ^ 2 / C.area q - 3 * ν * C.area q

def initial (q : Coord) := C.s q * C.θ q

def normal (ν : ℝ) (q : Coord) := C.initial q + primitive (C.crossSource ν) q

lemma smooth_laplacian : ContDiff ℝ ∞ C.laplacian :=
  (((pd_smooth (pd_smooth C.area_smooth 2) 2).add
    (pd_smooth (pd_smooth C.area_smooth 3) 3)).div
    C.area_smooth fun q => (C.area_pos q).ne').sub
    ((((pd_smooth C.area_smooth 2).pow 2).add ((pd_smooth C.area_smooth 3).pow 2)).div
      (C.area_smooth.pow 2) fun q => pow_ne_zero 2 (C.area_pos q).ne')

lemma smooth_crossSource (ν : ℝ) : ContDiff ℝ ∞ (C.crossSource ν) := by
  have h := ((pd_smooth C.smooth_x 2).add (pd_smooth C.smooth_y 3)).div_const (2 : ℝ)
  have j := ((C.smooth_x.pow 2).add (C.smooth_y.pow 2)).div_const (4 : ℝ)
  exact ((((h.add j).add (C.smooth_laplacian.div_const 2)).add
    (C.area_smooth.mul (C.smooth_electric.pow 2))).add
    ((C.smooth_magnetic.pow 2).div C.area_smooth (fun q => (C.area_pos q).ne'))).sub
    (contDiff_const.mul C.area_smooth)

lemma smooth_initial : ContDiff ℝ ∞ C.initial := C.hs.mul C.hθ

lemma static_initial : Static C.initial := fun p q h k => by
  simp only [initial,C.ss p q h k,C.sθ p q h k]

lemma smooth_normal (ν : ℝ) : ContDiff ℝ ∞ (C.normal ν) :=
  C.smooth_initial.add (primitive_smooth (C.smooth_crossSource ν))

lemma cross (ν : ℝ) (q : Coord) : pd 1 (C.normal ν) q = C.crossSource ν q := by
  unfold normal
  rw [partial_add C.smooth_initial (primitive_smooth (C.smooth_crossSource ν)),
    C.static_initial.zero 1 (Or.inr rfl),fundamental (C.smooth_crossSource ν),zero_add]

lemma normal_start (ν : ℝ) {q : Coord} (hv : q 1 = 0) : C.normal ν q = C.s q * C.θ q := by
  rw [normal,primitive_start _ hv,add_zero,initial]
end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
