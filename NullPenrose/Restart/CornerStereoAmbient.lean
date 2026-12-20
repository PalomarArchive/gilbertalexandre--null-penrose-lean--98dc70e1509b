module

public import NullPenrose.Restart.CornerStereoCross
public import NullPenrose.Restart.CornerStereoOrientation

/-!
# Global tensor fields on the angular sphere

The two component matrices are restrictions of one ambient bilinear
form. Their change law follows by the chain rule. Positivity on the
sphere tangent space and the two null rows imply nonsingularity.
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

/-- A bilinear form on the ambient product. Its values in radial directions
are immaterial to the restriction to the sphere. -/
abbrev Tensor := Event → Event →L[ℝ] Event →L[ℝ] ℝ

def tensor (T : Tensor) (i : Bool) (p : Spacetime) : Mat :=
  Matrix.of fun r s => T (RadialChart.chart (pole i) p)
    (fderiv ℝ (RadialChart.chart (pole i)) p (Pi.single r 1))
    (fderiv ℝ (RadialChart.chart (pole i)) p (Pi.single s 1))

theorem tensor_smooth {T : Tensor} {i : Bool}
    (hT : ContDiff ℝ ∞ (T ∘ RadialChart.chart (pole i))) :
    matrixSmooth (tensor T i) := by
  intro r s
  have hD := (RadialChart.chart_smooth (pole i)).fderiv_right (m := ∞) (by simp)
  exact (hT.clm_apply (hD.clm_apply contDiff_const)).clm_apply (hD.clm_apply contDiff_const)

theorem tensor_symmetric {T : Tensor} {i : Bool}
    (hT : ∀ y ∈ RadialChart.sphere, ∀ x z, T y x z = T y z x) (p : Spacetime) :
    (tensor T i p).IsSymm := by
  ext r s
  exact hT _ (RadialChart.stereo_unit (pole_sq i) (p 2) (p 3)) _ _

theorem tensor_change (T : Tensor) (h : p ∈ domain i j) :
    tensor T i p = pullMetric (Φ i j) (tensor T j) p := by
  change tensor T i p = Rechart.pull (jacMat (Φ i j) p) (tensor T j (Φ i j p))
  ext r s
  rw [Rechart.pull_apply]
  simp only [tensor,Matrix.of_apply,same_event h]
  rw [← d_event h (Pi.single r 1),← d_event h (Pi.single s 1),
    fderiv_single_eq_sum ((smooth h).differentiableAt (by simp)),
    fderiv_single_eq_sum ((smooth h).differentiableAt (by simp))]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem natural_ambient (u v : Index) (O : Set ℝ) (T : Tensor) (A : Event → Event →L[ℝ] ℝ) :
    Natural u v O (tensor T) (covector A) := by
  intro i j p hp _ _
  have he := (domain_open i j).eventually_mem hp
  exact ⟨he.mono fun _ hq => tensor_change T hq,he.mono fun _ hq => covector_change A hq⟩

theorem LegPatch.ambient_traces {T : Tensor} {A : Event → Event →L[ℝ] ℝ}
    {O : Set ℝ} {D : Set Plane} (L : LegPatch u v O D (tensor T) (covector A)) :
    Traces u v O (tensor T) (covector A) :=
  L.traces (natural_ambient u v O T A)

theorem tensor_pair (T : Tensor) (i : Bool) (p r s : Spacetime) :
    RadialChart.pair (tensor T i p) r s =
      T (RadialChart.chart (pole i) p)
        (RadialChart.push (pole i) p r) (RadialChart.push (pole i) p s) := by
  have he (v : Spacetime) :
      fderiv ℝ (RadialChart.chart (pole i)) p v =
      ∑ a, v a • fderiv ℝ (RadialChart.chart (pole i)) p (Pi.single a 1) := by
    conv_lhs =>
      rw [show v = ∑ a, v a • (Pi.single a 1 : Spacetime) by
        ext b; simp [Finset.sum_apply,Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul]
  rw [← RadialChart.pushforward,← RadialChart.pushforward,he r,he s]
  simp only [RadialChart.pair,Matrix.mulVec,dotProduct,tensor,Matrix.of_apply,map_sum,
    map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def AngularPositive (G : Mat) :=
  ∀ w : Spacetime, w 0 = 0 → w 1 = 0 → w ≠ 0 → 0 < RadialChart.pair G w w

theorem angular_push_ne (i : Bool) (p : Spacetime) {w : Spacetime}
    (h₀ : w 0 = 0) (h₁ : w 1 = 0) (hw : w ≠ 0) :
    (RadialChart.push (pole i) p w).2.2 ≠ 0 := by
  intro hz
  have hd := RadialChart.push_dot (pole_sq i) p w w
  rw [hz,zero_dotProduct,eq_comm,mul_eq_zero] at hd
  have hs := hd.resolve_left (pow_ne_zero _ (RadialChart.scale_pos _ _).ne')
  have h₂ : w 2 = 0 := by nlinarith [sq_nonneg (w 3)]
  have h₃ : w 3 = 0 := by nlinarith [sq_nonneg (w 2)]
  apply hw
  ext r
  fin_cases r <;> simp [h₀,h₁,h₂,h₃]

def PositiveOnSphere (T : Tensor) (y : Event) :=
  ∀ w : RadialChart.Direction, y.2.2 ⬝ᵥ w = 0 → w ≠ 0 → 0 < T y (0,0,w) (0,0,w)

theorem PositiveOnSphere.restrict {T : Tensor}
    (h : PositiveOnSphere T (RadialChart.chart (pole i) p)) :
    AngularPositive (tensor T i p) := by
  intro w h₀ h₁ hw
  rw [tensor_pair]
  have he : RadialChart.push (pole i) p w = (0,0,(RadialChart.push (pole i) p w).2.2) :=
    Prod.ext h₀ (Prod.ext h₁ rfl)
  rw [he]
  exact h _ (RadialChart.spherical_tangent (pole_sq i) p w) (angular_push_ne i p h₀ h₁ hw)

def BlockRows (G : Mat) := (∀ r, G 0 r = if r = 1 then -1 else 0) ∧
  (∀ r, G 1 r = if r = 0 then -1 else 0)

theorem BlockRows.axes {G : Mat} (h : BlockRows G) (x : Spacetime) :
    (G *ᵥ x) 0 = -x 1 ∧ (G *ᵥ x) 1 = -x 0 := by
  simp [Matrix.mulVec,dotProduct,h.1,h.2]

theorem BlockRows.unit {G : Mat} (h : BlockRows G) (hp : AngularPositive G) : IsUnit G := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have hz : G *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
  have hr := h.axes (x-y)
  rw [hz,Pi.zero_apply,Pi.zero_apply] at hr
  have h₀ : (x-y) 0 = 0 := neg_eq_zero.mp hr.2.symm
  have h₁ : (x-y) 1 = 0 := neg_eq_zero.mp hr.1.symm
  apply sub_eq_zero.mp
  by_contra hn
  have hh := hp (x-y) h₀ h₁ hn
  rw [RadialChart.pair,hz,dotProduct_zero] at hh
  exact lt_irrefl _ hh

theorem BlockRows.nullBlock {G : Mat} (h : BlockRows G) (hp : AngularPositive G)
    (hs : G.IsSymm) (hx : Axes u v) : NullBlock u v G := by
  refine ⟨hx.ne,h.unit hp,hs,?_,?_⟩
  · rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.2
    · exact h.1
  · rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.1
    · exact h.2

def NullRows (T : Tensor) (y : Event) :=
  ∀ z : Event, y.2.2 ⬝ᵥ z.2.2 = 0 →
    T y (1,0,0) z = -z.2.1 ∧ T y (0,1,0) z = -z.1

theorem NullRows.restrict {T : Tensor} (h : NullRows T (RadialChart.chart (pole i) p)) :
    BlockRows (tensor T i p) := by
  have he (r : Index) := h _ (RadialChart.spherical_tangent (pole_sq i) p (Pi.single r 1))
  have h₀ : RadialChart.push (pole i) p (Pi.single 0 1) = (1,0,0) := by
    ext a
    · simp [RadialChart.push]
    · simp [RadialChart.push]
    · fin_cases a <;> simp [RadialChart.push,RadialChart.variation]
  have h₁ : RadialChart.push (pole i) p (Pi.single 1 1) = (0,1,0) := by
    ext a
    · simp [RadialChart.push]
    · simp [RadialChart.push]
    · fin_cases a <;> simp [RadialChart.push,RadialChart.variation]
  constructor
  · intro r
    rw [← pair_single (tensor T i p) 0 r,tensor_pair,h₀,(he r).1]
    fin_cases r <;> simp [RadialChart.push]
  · intro r
    rw [← pair_single (tensor T i p) 1 r,tensor_pair,h₁,(he r).2]
    fin_cases r <;> simp [RadialChart.push]

theorem ambient_patch {T : Tensor} {A : Event → Event →L[ℝ] ℝ}
    {O : Set ℝ} {D : Set Plane} (hx : Axes u v) (ho : IsOpen O) (hd : IsOpen D)
    (hc : ∀ i, closure (cover.angle i).target ⊆ D)
    (hg : ∀ i, ContDiff ℝ ∞ (T ∘ RadialChart.chart (pole i)))
    (hs : ∀ y ∈ RadialChart.sphere, ∀ x z, T y x z = T y z x)
    (ha : ∀ i, ContDiff ℝ ∞ (A ∘ RadialChart.chart (pole i)))
    (hn : ∀ i, ∀ p ∈ LegStrip u v O D, NullRows T (RadialChart.chart (pole i) p))
    (hp : ∀ i, ∀ p ∈ LegStrip u v O D, PositiveOnSphere T (RadialChart.chart (pole i) p))
    (hf : ∀ i, ∀ p ∈ LegStrip u v O D, pdM (tensor T i) p u v v = 0) :
    LegPatch u v O D (tensor T) (covector A) where
  axes := hx
  opened := ho
  window := hd
  covers := hc
  metric i := tensor_smooth (hg i)
  symmetric _ := tensor_symmetric hs
  potential i := covector_smooth (ha i)
  block i p h := (hn i p h).restrict.nullBlock (hp i p h).restrict (tensor_symmetric hs p) hx
  affine := hf

end NullPenrose.Characteristic.Goursat.Chart.Stereo
