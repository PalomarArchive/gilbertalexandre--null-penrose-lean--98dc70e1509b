module

public import NullPenrose.Restart.ExtensionPastEquations

/-!
# Transverse gauge adjustment on the continued upper leg

Retain the screen metric. Remove the offsets in the null rows and the
transverse linear term of the generator norm. Project the potential
along the generator in the same fashion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
    {G H : MetricFamily} {A T : PotentialFamily}
    {g g' : Coord → Mat} {a a' : Coord → Coord}
    {p : Coord} {i j : Bool} {b c : Index}

set_option maxHeartbeats 600000

namespace Adjust

def screenPart (M : Mat) : Mat :=
  Matrix.of fun r s => if r ∈ screen 0 1 ∧ s ∈ screen 0 1 then M r s else 0

def dualPlane (x : ℝ) : Mat :=
  Matrix.of fun r s => -((if r = 0 then 1 else 0) * (if s = 1 then 1 else 0) +
    (if r = 1 then 1 else 0) * (if s = 0 then 1 else 0) +
    (if r = 1 then 1 else 0) * (if s = 1 then 1 else 0) * x)

def rate (g : Coord → Mat) (p : Coord) :=
  p 0 * pdM g (update p 0 0) 0 1 1

def metric (g : Coord → Mat) (p : Coord) : Mat :=
  g p - freeze 0 g p + screenPart (freeze 0 g p) + dualPlane (rate g p)

def potential (a : Coord → Coord) (p : Coord) : Coord :=
  a p - Pi.single 1 (freeze 0 a p 1)

lemma screen_symm {M : Mat} (h : M.IsSymm) : (screenPart M).IsSymm := by
  ext r s
  rw [Matrix.transpose_apply,screenPart,of_apply,of_apply,h.apply r s]
  simp only [and_comm]

lemma dual_symm (x : ℝ) : (dualPlane x).IsSymm := by
  ext r s
  rw [Matrix.transpose_apply,dualPlane,of_apply,of_apply]
  ring

theorem symmetric (hg : ∀ q, (g q).IsSymm) (p : Coord) : (metric g p).IsSymm :=
  (((hg p).sub (hg _)).add (screen_symm (hg _))).add (dual_symm _)

lemma screen_unchanged (g : Coord → Mat) (p : Coord)
    (hb : b ∈ screen 0 1) (hc : c ∈ screen 0 1) :
    metric g p b c = g p b c := by
  simp [metric,screenPart,dualPlane,hb,hc,(mem_screen.mp hb).1,(mem_screen.mp hb).2]

lemma on_leg (hp : p 0 = 0) (g : Coord → Mat) :
    metric g p = screenPart (g p) + dualPlane 0 := by
  rw [metric,freeze_base hp,sub_self,zero_add,rate,hp,zero_mul]

lemma tangent (hp : p 0 = 0) (a : Coord → Coord) : potential a p 1 = 0 := by
  simp [potential,freeze_base hp]

lemma rate_smooth (hg : matrixSmooth g) : ContDiff ℝ ∞ (rate g) :=
  (contDiff_apply ℝ (fun _ : Index => ℝ) 0).mul (frozen_smooth (pdM_smooth hg 0 1 1) 0)

theorem metric_smooth (hg : matrixSmooth g) : matrixSmooth (metric g) := by
  have h := rate_smooth hg
  intro r s
  have hk : ContDiff ℝ ∞ (fun p => screenPart (freeze 0 g p) r s) := by
    by_cases hs : r ∈ screen 0 1 ∧ s ∈ screen 0 1
    · simp only [screenPart,of_apply,ite_eq_left hs]
      exact frozen_metric hg 0 _ _
    simp only [screenPart,of_apply,ite_eq_right hs]
    exact contDiff_const
  have hd : ContDiff ℝ ∞ (fun p => dualPlane (rate g p) r s) := by
    simp only [dualPlane,of_apply]
    exact (contDiff_const.add (contDiff_const.mul h)).neg
  exact (((hg r s).sub (frozen_metric hg 0 r s)).add hk).add hd

theorem potential_smooth (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (potential a) := by
  refine ha.sub (contDiff_pi.mpr fun r => ?_)
  by_cases h : r = 1
  · subst r
    simp only [Pi.single_eq_same]
    exact contDiff_pi.mp (frozen_smooth ha 0) 1
  simp only [Pi.single_eq_of_ne h]
  exact contDiff_const

lemma generator (g : Coord → Mat) (p : Coord) :
    metric g p 1 1 = g p 1 1 - g (update p 0 0) 1 1 - rate g p := by
  simp [metric,screenPart,dualPlane,not_v,freeze,sub_eq_add_neg]

theorem affine (hg : matrixSmooth g) (hp : p 0 = 0) :
    pdM (metric g) p 0 1 1 = 0 := by
  have he : update p 0 0 = p := by rw [← hp,update_eq_self]
  have hd : HasDerivAt (fun t => metric g (update p 0 t) 1 1) 0 (p 0) := by
    have h := ((pd_spec (hg 1 1) p 0).sub_const (g p 1 1)).sub
      ((hasDerivAt_id' (p 0)).mul_const (pdM g p 0 1 1))
    change HasDerivAt _ (pdM g p 0 1 1 - 1 * pdM g p 0 1 1) (p 0) at h
    simp only [one_mul,sub_self] at h
    simp only [generator,rate,update_self,update_idem,he]
    exact h
  exact hd.deriv

end Adjust

end Continuation

end NullPenrose.ShearedFit.RN.Pulse.Development
