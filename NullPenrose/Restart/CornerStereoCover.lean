module

public import NullPenrose.Characteristic.QuasilinearWaveCover
public import NullPenrose.Restart.RadialAtlas
public import NullPenrose.SphereMaximum

/-!
# A compact stereographic cover for characteristic patching

Both orientations agree with the existing round null charts. The
coordinate maps themselves extend beyond the closed target rectangles.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN Quasilinear.Wave Matrix

abbrev Sphere := ↥SphereCalculus.S2

def pole : Bool → ℝ
  | false => 1
  | true => -1

theorem pole_sq (i : Bool) : (pole i)^2 = 1 := by cases i <;> norm_num [pole]

def point (i : Bool) (y : Plane) : Sphere :=
  ⟨RadialChart.stereo (pole i) (y 0) (y 1),RadialChart.stereo_unit (pole_sq i) _ _⟩

def away (i : Bool) := {x : Sphere | 1 + pole i * x.val 2 ≠ 0}

def angular (i : Bool) (x : Sphere) : Plane :=
  ![x.val 0 / (1 + pole i * x.val 2),pole i * x.val 1 / (1 + pole i * x.val 2)]

theorem component_cont (i : Fin 3) : Continuous (fun x : Sphere => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem denominator_cont (i : Bool) : Continuous (fun x : Sphere => 1 + pole i * x.val 2) :=
  continuous_const.add (continuous_const.mul (component_cont 2))

theorem away_open (i : Bool) : IsOpen (away i) :=
  isOpen_ne_fun (denominator_cont i) continuous_const

theorem point_away (i : Bool) (y : Plane) : point i y ∈ away i :=
  RadialChart.chart_patch (pole_sq i) ![0,0,y 0,y 1]

theorem point_angular (i : Bool) {x : Sphere} (hx : x ∈ away i) :
    point i (angular i x) = x := by
  have h := RadialChart.chart_coords (pole_sq i)
    (y := (0,0,x.val)) x.property hx
  exact Subtype.ext (congrArg (fun p : RadialChart.Event => p.2.2) h)

theorem angular_point (i : Bool) (y : Plane) : angular i (point i y) = y := by
  have h := RadialChart.coords_chart (pole_sq i) ![0,0,y 0,y 1]
  ext j
  fin_cases j
  · exact congrFun h 2
  · exact congrFun h 3

theorem point_cont (i : Bool) : Continuous (point i) := by
  have h := RadialChart.chart_smooth (pole i)
  apply Continuous.subtype_mk
  have hc : Continuous (fun y : Plane => (RadialChart.chart (pole i)
      (toChart (0,0,y))).2.2) :=
    (h.continuous.comp (toChart.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).snd.snd
  exact hc

theorem angular_cont (i : Bool) : ContinuousOn (angular i) (away i) := by
  rw [continuousOn_pi]
  intro j
  fin_cases j
  · change ContinuousOn (fun x : Sphere => x.val 0 / (1 + pole i * x.val 2)) _
    exact ContinuousOn.div (component_cont 0).continuousOn (denominator_cont i).continuousOn fun _ hx => hx
  · change ContinuousOn (fun x : Sphere => pole i * x.val 1 / (1 + pole i * x.val 2)) _
    exact ContinuousOn.div (continuous_const.mul (component_cont 1)).continuousOn
      (denominator_cont i).continuousOn fun _ hx => hx

def whole (i : Bool) : OpenPartialHomeomorph Sphere Plane where
  toFun := angular i
  invFun := point i
  source := away i
  target := univ
  map_source' _ _ := mem_univ _
  map_target' y _ := point_away i y
  left_inv' _ h := point_angular i h
  right_inv' y _ := angular_point i y
  open_source := away_open i
  open_target := isOpen_univ
  continuousOn_toFun := angular_cont i
  continuousOn_invFun := (point_cont i).continuousOn

def angle (i : Bool) : OpenPartialHomeomorph Sphere Plane where
  toFun := angular i
  invFun := point i
  source := away i ∩ angular i ⁻¹' ball 0 2
  target := ball 0 2
  map_source' _ h := h.2
  map_target' y h := ⟨point_away i y,by simpa only [mem_preimage,angular_point] using h⟩
  left_inv' _ h := point_angular i h.1
  right_inv' y _ := angular_point i y
  open_source := (whole i).isOpen_inter_preimage isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := (angular_cont i).mono inter_subset_left
  continuousOn_invFun := (point_cont i).continuousOn

def core (i : Bool) : Set Sphere := point i '' closedBall 0 (3/2)

theorem core_compact (i : Bool) : IsCompact (core i) :=
  (isCompact_closedBall _ _).image (point_cont i)

theorem core_inside (i : Bool) : core i ⊆ (angle i).source := by
  rintro _ ⟨y,hy,rfl⟩
  exact (angle i).map_target (closedBall_subset_ball (by norm_num : (3/2:ℝ)<2) hy)

theorem core_covers (x : Sphere) : ∃ i, x ∈ interior (core i) := by
  have hs : x.val ⬝ᵥ x.val = 1 := x.property
  rw [dotProduct,Fin.sum_univ_three] at hs
  have hx : |x.val 0| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.val 1),sq_nonneg (x.val 2)]
  have hy : |x.val 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.val 0),sq_nonneg (x.val 2)]
  obtain ⟨i,hi⟩ : ∃ i : Bool, 0 ≤ pole i * x.val 2 := by
    rcases le_total 0 (x.val 2) with h | h
    · exact ⟨false,by simpa [pole] using h⟩
    exact ⟨true,by simpa [pole] using h⟩
  have h₁ : 1 ≤ 1 + pole i * x.val 2 := le_add_of_nonneg_right hi
  have h₂ : 0 < 1 + pole i * x.val 2 := zero_lt_one.trans_le h₁
  have h₃ : x ∈ away i := h₂.ne'
  have h₄ : angular i x ∈ ball 0 (3/2) := by
    rw [mem_ball,dist_pi_lt_iff (by norm_num : (0:ℝ)<3/2)]
    have hε : |pole i| = 1 := by cases i <;> norm_num [pole]
    intro j
    rw [Pi.zero_apply,Real.dist_eq,sub_zero]
    fin_cases j <;> simp [angular,abs_div,abs_mul,hε,abs_of_pos h₂] <;>
      exact (div_lt_iff₀ h₂).mpr (by linarith)
  refine ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hm : point i '' ball 0 (3/2) ∈ 𝓝 x :=
    ((whole i).symm.isOpen_image_of_subset_source (isOpen_ball (x := (0 : Plane)) (ε := 3/2))
      (subset_univ _)).mem_nhds ⟨angular i x,h₄,point_angular _ h₃⟩
  exact mem_of_superset hm (image_mono ball_subset_closedBall)

/-- The two oriented stereographic charts have bounded images. Their
slightly smaller closed rectangles still cover the sphere by interiors. -/
def cover : AngularCover Sphere Bool :=
  ⟨angle,core,core_compact,core_inside,core_covers⟩

@[simp] theorem cover_angle (i : Bool) (x : Sphere) : cover.angle i x = angular i x := rfl

@[simp] theorem cover_inverse (i : Bool) (x : Plane) : (cover.angle i).symm x = point i x := rfl

@[simp] theorem cover_target (i : Bool) : (cover.angle i).target = ball 0 2 := rfl

theorem target_compact (i : Bool) : IsCompact (closure (cover.angle i).target) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

end NullPenrose.Characteristic.Goursat.Chart.Stereo
