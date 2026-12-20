module

public import NullPenrose.Restart.CompanionSeed
public import NullPenrose.ShearedComplete.ScreenMetric

/-!
# Matching the transverse radiation while solving the focusing equation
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

def energy (q : Coord) := (C.e q ^ 2 + C.f q ^ 2) / C.s q

def profile (q : Coord) (t : ℝ) := 1 + C.p q * t / 2 - C.energy q * t^2 / 2

def raw (q : Coord) := C.profile q (q 1)

def scale (q : Coord) := Fid (C.raw q)

def area (q : Coord) := C.s q * C.scale q ^ 2

/-- The radiation varies with the radius to allow a polynomial solution
of the focusing equation for arbitrary initial radiation. -/
def t (q : Coord) := Real.sqrt (C.scale q) * C.e q

def z (q : Coord) := Real.sqrt (C.scale q) * C.f q

lemma energy_smooth : ContDiff ℝ ∞ C.energy :=
  ((C.he.pow 2).add (C.hf.pow 2)).div C.hs fun q => (C.pos q).ne'

lemma raw_smooth : ContDiff ℝ ∞ C.raw := by
  have h : ContDiff ℝ ∞ (fun q : Coord => q 1) := by fun_prop
  exact (contDiff_const.add ((C.hp.mul h).div_const 2)).sub
    ((C.energy_smooth.mul (h.pow 2)).div_const 2)

lemma scale_smooth : ContDiff ℝ ∞ C.scale := smooth_Fid.comp C.raw_smooth

lemma scale_pos (q : Coord) : 0 < C.scale q := Fid_pos _

lemma area_smooth : ContDiff ℝ ∞ C.area := C.hs.mul (C.scale_smooth.pow 2)

lemma area_pos (q : Coord) : 0 < C.area q := mul_pos (C.pos q) (pow_pos (C.scale_pos q) _)

lemma t_smooth : ContDiff ℝ ∞ C.t :=
  (C.scale_smooth.sqrt fun q => (C.scale_pos q).ne').mul C.he

lemma z_smooth : ContDiff ℝ ∞ C.z :=
  (C.scale_smooth.sqrt fun q => (C.scale_pos q).ne').mul C.hf

lemma energy_static : Static C.energy := fun p q h k => by
  simp only [energy,C.se p q h k,C.sf p q h k,C.ss p q h k]

lemma static (p q : Coord) (h : p 2 = q 2) (k : p 3 = q 3) (t : ℝ) :
    C.profile p t = C.profile q t := by
  simp only [profile,C.sp p q h k,C.energy_static p q h k]

lemma raw_start {p : Coord} (hp : p 1 = 0) : C.raw p = 1 := by simp [raw,profile,hp]

lemma scale_start {p : Coord} (hp : p 1 = 0) : C.scale p = 1 := by
  rw [scale,C.raw_start hp,Fid_eq (by norm_num : (1:ℝ)/2 ≤ 1)]

lemma start {p : Coord} (hp : p 1 = 0) :
    C.area p = C.s p ∧ C.t p = C.e p ∧ C.z p = C.f p := by
  simp [area,t,z,C.scale_start hp]

lemma scale_local {p : Coord} (h : 1/2 < C.raw p) :
    C.scale =ᶠ[𝓝 p] C.raw := (C.raw_smooth.continuous.continuousAt.eventually
      (Ioi_mem_nhds h)).mono fun _ hx => Fid_eq (le_of_lt hx)

end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
