module

public import NullPenrose.Restart.LongLegRealized

/-!
# Transverse Maxwell transport on the expanding screen
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

set_option maxHeartbeats 4500000 in
/-- In dimension two the isotropic expansion cancels from the angular
current. No transverse metric component beyond the affine and shift
conditions enters this identity. -/
theorem angular_current (J : MetricJet) {s d e f : ℝ} (hs : s ≠ 0)
    (hv : J.value = metricTable 0 s) (hd : J.first 0 = Companion.block d 0 0)
    (he : J.first 2 = Companion.block e 0 0) (hf : J.first 3 = Companion.block f 0 0)
    (hh : (J.first 1).IsSymm) (ha : ∀ k, k ≠ 1 → J.first 1 0 k = 0)
    (P n m : ℝ) (dF : Index → Mat) {k : Index} (hk : k ∈ screen 1 0)
    (h₂ : dF 2 2 k = 0) (h₃ : dF 3 3 k = 0) :
    J.current (radiation P n m).form dF k = -(dF 0 1 k + dF 1 0 k) := by
  have ha₀ := ha 0 (by decide)
  have ha₂ := ha 2 (by decide)
  have ha₃ := ha 3 (by decide)
  have ht₂ := (hh.apply 0 2).trans ha₂
  have ht₃ := (hh.apply 0 3).trans ha₃
  rw [show screen 1 0 = {2,3} by decide] at hk
  simp at hk
  simp only [MetricJet.current,MetricJet.gamma,hv,metricTable_inv hs,Matrix.of_apply,
    Fin.sum_univ_four,h₂,h₃,hd,he,hf]
  rcases hk with rfl|rfl <;>
    simp [he,hf,dualTable,Companion.block,radiation,Companion.Data.Radiation.form,
      ha₀,ha₂,ha₃,ht₂,ht₃] <;> ring

namespace Data

theorem P_derivative (D : Data) (i : Bool) (p : Coord) {k : Index} (hk : k ≠ 0) :
    pd k (D.P i) p = pd k (D.G i) p / D.r (p 0)^2 := by
  simp [pd,P,update_of_ne hk.symm]

theorem eta_derivative (D : Data) (i : Bool) (p : Coord) (hp : p 0 ∈ D.interval)
    {k : Index} (hk : k ∈ screen 1 0) :
    pd 0 (fun z => D.η i z k) p = -pd k (D.P i) p / 2 := by
  have h₁ := (mem_screen.mp hk).2
  have h₂ : k = 2 ∨ k = 3 := by
    rw [show screen 1 0 = {2,3} by decide] at hk
    simpa using hk
  have h₃ (t : ℝ) : pd k (D.G i) (update p 0 t) = pd k (D.G i) p :=
    D.G.static_pd i k h₂ _ _ (by simp) (by simp)
  have hr := D.r_pos (p 0)
  have hd := ((((hasDerivAt_const (p 0) (1:ℝ)).fun_div
    (D.r_deriv hp) hr.ne').sub_const (1 / D.R)).mul_const (pd k (D.G i) p)).div_const 2
  rw [D.P_derivative i p h₁]
  unfold η
  rw [pd]
  simp only [h₃,update_self]
  rw [hd.deriv]
  ring

namespace Realized

variable {D : Data} {i : Bool} {g : Coord → Mat} {a : Coord → Coord} {Ω : Set Coord}
  {p : Coord} {k l : Index} (H : D.Realized i g a Ω)

include H

theorem exterior_smooth (k l : Index) :
    ContDiff ℝ ∞ (fun z => exterior a z k l) :=
  (pd_smooth (contDiff_pi.mp H.potential l) k).sub
    (pd_smooth (contDiff_pi.mp H.potential k) l)

theorem derivative_zero (hp : p ∈ Ω) (hk : k ≠ 1) (hl : l ≠ 1) :
    pdM (exterior a) p l l k = 0 :=
  (H.through p hp).constant hl
    (GaugeData.Directional.of_smooth (H.exterior_smooth l k) l)
    (c := 0) (fun _ hz => H.axial_components hz hl hk) hp

theorem current (hp : p ∈ Ω) (hk : k ∈ screen 1 0) :
    pdM (exterior a) p 0 1 k + pdM (exterior a) p 1 0 k = 0 := by
  have ht (l : Index) (hl : l ≠ 1) : (metricJet g p).first l =
      Companion.block (pd l (D.height i) p) 0 0 :=
    ((H.joined.matching p hp).tangent l hl).trans (D.first _ _ _)
  have he := congrFun (H.equations p hp).electric k
  rw [jet_current,H.twoForm hp] at he
  rw [angular_current (metricJet g p) (D.height_pos i (H.plane p hp)).ne' (H.same hp)
    (ht 0 (by decide)) (ht 2 (by decide)) (ht 3 (by decide))
    ((H.joined.matching p hp).left.symmetric 1) (H.shift p hp)
    _ _ _ _ hk (H.derivative_zero hp (mem_screen.mp hk).1 (by decide))
      (H.derivative_zero hp (mem_screen.mp hk).1 (by decide))] at he
  exact neg_eq_zero.mp he

theorem eta_transport (hp : p ∈ Ω) (hk : k ∈ screen 1 0) :
    pd 0 (fun z => exterior a z 1 k) p = pd 0 (fun z => D.η i z k) p := by
  have hB : pdM (exterior a) p k 0 1 = pd k (D.P i) p := by
    apply (H.through p hp).partial (mem_screen.mp hk).1
      (H.exterior_smooth 0 1) (D.P_smooth i) _ hp
    intro z hz
    simp [H.twoForm hz,radiation,Companion.Data.Radiation.form]
  have hA : pdM (exterior a) p 1 k 0 = -pdM (exterior a) p 1 0 k :=
    Companion.pd_skew a p 1 k 0
  have hC := (H.equations p hp).magnetic 0 1 k
  change pdM (exterior a) p 0 1 k + pdM (exterior a) p 1 k 0 + pdM (exterior a) p k 0 1 = 0 at hC
  rw [hA,hB] at hC
  rw [D.eta_derivative i p (H.radial p hp) hk]
  change pdM (exterior a) p 0 1 k = _
  linarith only [hC,H.current hp hk]

end Realized
end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
