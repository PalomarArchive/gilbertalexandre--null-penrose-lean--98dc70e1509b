module

public import NullPenrose.Restart.CornerStereoLegs
public import NullPenrose.Restart.GaugeNaturalSources
public import NullPenrose.Characteristic.LegScreen

/-!
# Null axes and Jacobian blocks

The change fixes each null coordinate vector and each null covector.
Consequently differentiation of metric components in a null direction
commutes with pullback without any Hessian term.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


open GaugeData.Leg
open Finset

variable {u v : Index} {g g' : Spacetime → Mat} {a a' : Spacetime → Spacetime}

/-- Both choices of the transverse and longitudinal indices. -/
def Axes (u v : Index) : Prop := (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1)

theorem Axes.flip (h : Axes u v) : Axes v u := by
  unfold Axes at *
  tauto

theorem Axes.ne (h : Axes u v) : u ≠ v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem Axes.param (h : Axes u v) (i j : Bool) (p : Spacetime) : Φ i j p u = p u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem Axes.translate (h : Axes u v) (i j : Bool) (p : Spacetime) (s : ℝ) :
    Φ i j (p + s • Pi.single u 1) = Φ i j p + s • Pi.single u 1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show s • (Pi.single (1:Index) 1 : Spacetime) = ![0,s,0,0] by
      ext a; fin_cases a <;> simp]
    exact translate_Φ _ _ _ _ _
  · rw [show s • (Pi.single (0:Index) 1 : Spacetime) = ![s,0,0,0] by
      ext a; fin_cases a <;> simp]
    exact translate_Φ _ _ _ _ _

theorem Axes.jac_row (hx : Axes u v) (i j : Bool) (p : Spacetime) (k : Index) :
    jacMat (Φ i j) p u k = if k = u then 1 else 0 := by
  simp only [jacMat, Matrix.of_apply, hx.param]
  change pd k (ContinuousLinearMap.proj u : Spacetime →L[ℝ] ℝ) p = _
  rw [pd_of_hasFDerivAt (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Index => ℝ) u).hasFDerivAt]
  simp [Pi.single_apply,eq_comm]

theorem Axes.dΦ (hx : Axes u v) (h : p ∈ domain i j) :
    fderiv ℝ (Φ i j) p (Pi.single u 1) = Pi.single u 1 := by
  let d := (Pi.single u 1 : Spacetime)
  have hl : HasDerivAt (fun t : ℝ => p + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p)
  have hr : HasDerivAt (fun t : ℝ => Φ i j p + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (Φ i j p))
  have hd : DifferentiableAt ℝ (Φ i j) (p + (0 : ℝ) • d) := by
    simpa using (smooth h).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  simp only [zero_smul,add_zero,Function.comp_def,d,hx.translate] at hc
  exact hc.unique hr

theorem Axes.jac_col (hx : Axes u v) (h : p ∈ domain i j) (k : Index) :
    jacMat (Φ i j) p k u = if k = u then 1 else 0 := by
  rw [jacMat_apply_eq ((smooth h).differentiableAt (by simp)),hx.dΦ h]
  simp [Pi.single_apply]

theorem Axes.pull_one (hx : Axes u v) (h : p ∈ domain i j) (a : Spacetime → Spacetime) :
    Rechart.pullOne (Φ i j) a p u = a (Φ i j p) u := by
  simp [Rechart.pullOne_apply,hx.jac_col h]

theorem Axes.pull_both (hx : Axes u v) (h : p ∈ domain i j) (A : Mat) :
    Rechart.pull (jacMat (Φ i j) p) A u v = A u v := by
  simp [Rechart.pull_apply,hx.jac_col h,hx.flip.jac_col h]

theorem Axes.update (hx : Axes u v) (p : Spacetime) (s : ℝ) :
    Function.update p u s = retime ((Function.update p u s) 0) ((Function.update p u s) 1) p := by
  ext a
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases a <;> simp [retime]

theorem Axes.update_domain (hx : Axes u v) (h : p ∈ domain i j) (s : ℝ) :
    Function.update p u s ∈ domain i j := by
  rw [hx.update]
  exact retime_domain h _ _

theorem Axes.update_Φ (hx : Axes u v) (i j : Bool) (p : Spacetime) (s : ℝ) :
    Φ i j (Function.update p u s) = Function.update (Φ i j p) u s := by
  rw [hx.update,retime_Φ,hx.update (Φ i j p)]
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem Axes.update_jac (hx : Axes u v) (h : p ∈ domain i j) (s : ℝ) :
    jacMat (Φ i j) (Function.update p u s) = jacMat (Φ i j) p := by
  rw [hx.update,retime_jac h]

theorem Axes.pdA_eq (hx : Axes u v) (h : p ∈ domain i j)
    (he : a =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) a') :
    pdA a p u v = pdA a' (Φ i j p) u v := by
  simp only [pdA,Matrix.of_apply,RadialChart.pd,hx.param]
  apply Filter.EventuallyEq.deriv_eq
  have ht := (hasDerivAt_update p u (p u)).continuousAt.tendsto
  rw [Function.update_eq_self] at ht
  filter_upwards [ht.eventually he] with s hs
  rw [hs,hx.flip.pull_one (hx.update_domain h _),hx.update_Φ]

open scoped Matrix.Norms.Operator in
theorem Axes.pdM_eq (hx : Axes u v) (h : p ∈ domain i j)
    (hg : matrixSmooth g) (hg' : matrixSmooth g')
    (he : g =ᶠ[𝓝 p] pullMetric (Φ i j) g') :
    pdM g p u = Rechart.pull (jacMat (Φ i j) p) (pdM g' (Φ i j p) u) := by
  have hd := pdM_spec hg' (Φ i j p) u
  rw [hx.param] at hd
  have ht := (hasDerivAt_update p u (p u)).continuousAt.tendsto
  rw [Function.update_eq_self] at ht
  apply (pdM_spec hg p u).unique
  refine ((hd.const_mul (jacMat (Φ i j) p)ᵀ).mul_const (jacMat (Φ i j) p)).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually he] with s hs
  rw [hs,pullMetric,hx.update_Φ,hx.update_jac h]

end NullPenrose.Characteristic.Goursat.Chart.Stereo
