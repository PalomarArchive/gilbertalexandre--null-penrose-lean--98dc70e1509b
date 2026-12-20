module

public import NullPenrose.Restart.CornerActualLegWindow

/-!
# The angular connection of a normalized leg transforms as a covector
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein

variable {g g' : Spacetime → Mat} {Φ : Spacetime → Spacetime} {γ A : ℝ → Spacetime}
    {s : ℝ} {v a b : Spacetime} {x : Plane} {α : Plane → Plane}

theorem covariant_derivative (h : Rechart.Change Φ g g' (γ s))
    (ht : HasDerivAt γ v s) (ha : HasDerivAt A a s)
    (hb : HasDerivAt (fun t => fderiv ℝ Φ (γ t) (A t)) b s) :
    b + transport g' (Φ (γ s)) (fderiv ℝ Φ (γ s) v) (fderiv ℝ Φ (γ s) (A s)) =
      fderiv ℝ Φ (γ s) (a + transport g (γ s) v (A s)) := by
  have hc : HasDerivAt (fun t => jacMat Φ (γ t) *ᵥ A t)
      (changeMetric (jacMat Φ) (γ s) v *ᵥ A s + jacMat Φ (γ s) *ᵥ a) s := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simp only [Pi.add_apply,mulVec,dotProduct,← Finset.sum_add_distrib,changeMetric_apply]
    exact HasDerivAt.fun_sum fun j _ =>
      ((h.jac_diff i j).hasFDerivAt.comp_hasDerivAt s ht).fun_mul (hasDerivAt_pi.mp ha j)
  have he : (fun t => jacMat Φ (γ t) *ᵥ A t) =ᶠ[𝓝 s] fun t => fderiv ℝ Φ (γ t) (A t) := by
    filter_upwards [ht.continuousAt.eventually (h.smooth.eventually (by simp))] with t ht
    exact differential (ht.differentiableAt (by norm_num)) _
  have hd := h.smooth.differentiableAt (by norm_num)
  rw [← differential hd,← differential hd,← differential hd,
    (hb.congr_of_eventuallyEq he).unique hc,change_connection h,
    sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,mulVec_add]
  unfold transport
  abel

theorem angled_deriv {L : Parameters → Spacetime} (h : ContDiffAt ℝ ∞ L (0,α x))
    (hd : DifferentiableAt ℝ α x) (w : Plane) :
    HasDerivAt (fun t : ℝ => L (0,α (x + t • w)))
      (fderiv ℝ L (0,α x) (0,fderiv ℝ α x w)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have hα : DifferentiableAt ℝ α (x + (0:ℝ) • w) := by simpa using hd
  have ha : HasDerivAt (fun t : ℝ => ((0:ℝ),α (x + t • w)))
      (0,fderiv ℝ α x w) 0 := by
    simpa only [zero_smul,add_zero,Function.comp_def] using
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hα.hasFDerivAt.comp_hasDerivAt _ ht))
  have hs : DifferentiableAt ℝ L (0,α (x + (0:ℝ) • w)) := by
    simpa using h.differentiableAt (by simp)
  simpa only [zero_smul,add_zero,Function.comp_def] using
    hs.hasFDerivAt.comp_hasDerivAt _ ha

theorem torsion_natural {L R : LegJet Spacetime}
    (h : L.Smooth (0,x)) (h' : R.Smooth (0,α x))
    (hd : DifferentiableAt ℝ α x)
    (hc : Rechart.Change Φ g g' (L.point (0,x)))
    (he : ∀ᶠ z in 𝓝 x, R.point (0,α z) = Φ (L.point (0,z)))
    (ht : ∀ᶠ z in 𝓝 x, R.tangent (0,α z) =
      fderiv ℝ Φ (L.point (0,z)) (L.tangent (0,z)))
    (hn : R.normal (0,α x) = fderiv ℝ Φ (L.point (0,x)) (L.normal (0,x)))
    (w : Plane) : R.torsion g' (α x) (fderiv ℝ α x w) = L.torsion g x w := by
  have hp := hc.smooth.differentiableAt (by norm_num)
  have ha : R.angular (0,α x) (fderiv ℝ α x w) =
      fderiv ℝ Φ (L.point (0,x)) (L.angular (0,x) w) :=
    screenMap_natural (h.point.differentiableAt (by simp)) (h'.point.differentiableAt
      (by simp)) hd hp he w
  have hs : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • w) by fun_prop).tendsto 0
  have hc' : Rechart.Change Φ g g' (L.point (0,x + (0:ℝ) • w)) := by
    simpa using hc
  have hv := covariant_derivative
    (γ := fun t => L.point (0,x + t • w)) (A := fun t => L.tangent (0,x + t • w)) hc'
    (LegJet.along_angle h.point w) (LegJet.along_angle h.tangent w)
    ((angled_deriv h'.tangent hd w).congr_of_eventuallyEq
      ((hs.eventually ht).mono fun _ he => he.symm))
  simp only [zero_smul,add_zero] at hv
  rw [LegJet.torsion,he.self_of_nhds,hn,ht.self_of_nhds,ha]
  change _ + _ = _ at hv
  unfold LegJet.angular
  rw [hv,pair_pull hp hc.here]
  rfl

variable {r : Bool → Slice → Value} {a₀ : ℝ} {l u : Stereo.Sphere → ℝ} {i j : Bool}

theorem torsion_change (hr : Stereo.Global.Coherent r)
    (hd : ∀ i z, (reversed r a₀ l u i).Directed (metric (r i)) (0,z))
    (ha : x ∈ Stereo.Global.overlap i j) (w : Plane) :
    (reversed r a₀ l u j).torsion (metric (r j)) (angleChange i j x)
      (fderiv ℝ (angleChange i j) x w) =
    (reversed r a₀ l u i).torsion (metric (r i)) x w := by
  let L := reversed r a₀ l u
  have hp (z : Plane) (hz : z ∈ Stereo.Global.overlap i j) :
      (L i).point (0,z) ∈ Stereo.Global.domain i j := by
    change (fromChart ((reversed r a₀ l u i).point (0,z))).2.2 ∈ Stereo.Global.overlap i j
    rw [reversed_angle]
    exact hz
  have hc : Rechart.Change (Stereo.Φ i j) (metric (r i)) (metric (r j))
      ((L i).point (0,x)) := by
    refine ⟨(Stereo.Global.smooth (hp x ha)).of_le (by simp),(hd i x).metric,?_,
      (hr.germs (hp x ha)).1⟩
    rw [← point_change ha]
    exact (hd j _).metric
  have hs := (Stereo.Global.overlap_open i j).eventually_mem ha
  refine torsion_natural (hd i x).smooth (hd j _).smooth
    ((angleChange_smooth ha).differentiableAt (by simp)) hc
    (hs.mono fun _ hy => point_change hy) ?_ (reversed_changes hr hd ha).2 w
  filter_upwards [hs] with z hz
  have hv := (Stereo.Global.smooth (hp z hz)).differentiableAt (by simp)
  have ht := hv.hasFDerivAt.comp_hasDerivAt
    (f := fun t => (L i).point (t,z)) 0 (LegJet.along (hd i z).smooth.point)
  exact (LegJet.along (hd j _).smooth.point).unique (ht.congr_of_eventuallyEq
    (Eventually.of_forall fun _ => point_change hz))

theorem torsion_of_cores (hr : Stereo.Global.Coherent r)
    (hd : ∀ i z, (reversed r a₀ l u i).Directed (metric (r i)) (0,z))
    (hf : ∀ i, ∀ x ∈ Stereo.cover.common i i, ∀ w,
      (reversed r a₀ l u i).torsion (metric (r i)) x w = 0) (i : Bool) (x w : Plane) :
    (reversed r a₀ l u i).torsion (metric (r i)) x w = 0 := by
  obtain ⟨j,hj⟩ := Stereo.core_covers (Stereo.point i x)
  have ha : x ∈ Stereo.Global.overlap i j := Stereo.Global.region_subset hj
  have hx : angleChange i j x ∈ Stereo.cover.common j j :=
    Stereo.Global.change_common (q := (0,0,x)) (interior_subset hj)
  rw [← torsion_change hr hd ha]
  exact hf j _ hx _


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
