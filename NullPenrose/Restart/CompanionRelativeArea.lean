module

public import NullPenrose.Restart.CompanionRoundLog

/-!
# Removing the round density from the conformal area factor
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

namespace Companion


namespace Seed

variable (C : Seed)

def ratio (p : Coord) := pd 1 C.area p / C.area p

def conformal (p : Coord) := Real.log (C.area p) - roundLog p

lemma smooth_ratio : ContDiff ℝ ∞ C.ratio :=
  (pd_smooth C.area_smooth 1).div C.area_smooth fun p => (C.area_pos p).ne'

lemma smooth_conformal : ContDiff ℝ ∞ C.conformal :=
  (C.area_smooth.log fun p => (C.area_pos p).ne').sub smooth_roundLog

lemma deriv_ratio (a : Index) (p : Coord) :
    C.gradient a p = C.area p * pd a C.ratio p := by
  have hs := (C.area_pos p).ne'
  have hs' : C.area (update p a (p a)) ≠ 0 := by rwa [update_eq_self]
  have hd := ((pd_spec (pd_smooth C.area_smooth 1) p a).div
    (pd_spec C.area_smooth p a) hs').deriv
  simp only [update_eq_self] at hd
  unfold gradient ratio
  rw [show pd a (fun p => pd 1 C.area p / C.area p) p = _ from hd,
    Component.pd_mixed C.area_smooth 1 a]
  field_simp

lemma conformal_first (a : Index) :
    pd a C.conformal = fun p => pd a C.area p / C.area p - pd a roundLog p := by
  funext p
  unfold conformal
  rw [partial_sub (f := fun z => Real.log (C.area z)) (C.area_smooth.log (fun p => (C.area_pos p).ne')) smooth_roundLog]
  have hs' : C.area (update p a (p a)) ≠ 0 := by simpa using (C.area_pos p).ne'
  have hd := ((pd_spec C.area_smooth p a).log hs').deriv
  rw [update_eq_self] at hd
  exact congrArg (· - pd a roundLog p) hd

lemma conformal_second (a : Index) (p : Coord) :
    pd a (pd a C.conformal) p =
      (pd a (pd a C.area) p * C.area p - pd a C.area p ^ 2) / C.area p ^ 2 -
        pd a (pd a roundLog) p := by
  rw [C.conformal_first,partial_sub (f := fun z => pd a C.area z / C.area z)
    ((pd_smooth C.area_smooth a).div C.area_smooth fun p => (C.area_pos p).ne')
    (pd_smooth smooth_roundLog a)]
  have hs' : C.area (update p a (p a)) ≠ 0 := by simpa using (C.area_pos p).ne'
  have hd := ((pd_spec (pd_smooth C.area_smooth a) p a).div
    (pd_spec C.area_smooth p a) hs').deriv
  simp only [update_eq_self,← sq] at hd
  exact congrArg (· - pd a (pd a roundLog) p) hd

lemma curvature (p : Coord) :
    C.laplacian p = pd 2 (pd 2 C.conformal) p + pd 3 (pd 3 C.conformal) p -
      2 * hemisphere p ^ 2 := by
  have hs := (C.area_pos p).ne'
  rw [C.conformal_second,C.conformal_second,sub_add_sub_comm,round_curvature]
  unfold laplacian
  field_simp
  ring
end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
