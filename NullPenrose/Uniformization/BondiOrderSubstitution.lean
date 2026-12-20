module

public import NullPenrose.Uniformization.BondiSpinVelocity
public import NullPenrose.Uniformization.BondiCompleteRadius

/-!
# Bounds after a change of affine levels

Order-zero bounds on two ordinary derivatives survive substitution
along a complete graph with bounded differential and Hessian. The
radial coordinate itself need not be bounded.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Order

open NullPenrose.ShearedFit
open scoped ContDiff

open Asymptotics

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n k : ℕ} {F G : Base3 → Y} {P : Base3 → Base3}

lemma of_second (h : Uniform2 n F) : Order n 2 F := by
  have h₁ := h.smooth.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)
  exact ⟨h.smooth.differentiable (by norm_num),h.value,h₁.differentiable one_ne_zero,
    h.first,h₁.continuous_fderiv one_ne_zero,h.second⟩

lemma constant (c : Y) : Order 0 k (fun _ => c) :=
  fixed (f := fun _ => c) contDiff_const

omit [NormedSpace ℝ Y] in
lemma replace_uniform (h : Uniform 0 F) (he : ∀ z : Base3, 0 < z.1 → G z = F z) :
    Uniform 0 G := by
  rw [uniform_iff] at h ⊢
  intro x
  refine (h x).congr' ?_ EventuallyEq.rfl
  filter_upwards [(radius_limit x).eventually (eventually_gt_atTop 0)] with z hz
  rw [he z hz]

lemma replace (h : Order 0 k F) (hg : ContDiff ℝ k G) (he : ∀ z : Base3, 0 < z.1 → G z = F z) :
    Order 0 k G := by
  induction k generalizing Y with
  | zero => exact ⟨hg.continuous,replace_uniform h.value he⟩
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hg
    refine ⟨hg.1,replace_uniform h.value he,ih h.derivative hg.2.2 ?_⟩
    intro z hz
    apply EventuallyEq.fderiv_eq
    filter_upwards [(continuous_fst.tendsto z).eventually (lt_mem_nhds hz)] with y hy
    exact he y hy

omit [NormedSpace ℝ Y] in
lemma shift_uniform (h : Uniform 0 F)
    (ht : ∀ x, ∃ y, Tendsto P (skyEnd x) (skyEnd y)) : Uniform 0 (F ∘ P) := by
  rw [uniform_iff] at h ⊢
  intro x
  obtain ⟨y,hy⟩ := ht x
  simpa only [Function.comp_def,pow_zero,one_mul] using (h y).comp_tendsto hy

lemma shift (h : Order 0 k F) (hd : Differentiable ℝ P)
    (ht : ∀ x, ∃ y, Tendsto P (skyEnd x) (skyEnd y))
    (hp : Order 0 (k-1) (fderiv ℝ P)) : Order 0 k (F ∘ P) := by
  induction k generalizing Y with
  | zero => exact ⟨h.continuous.comp hd.continuous,shift_uniform h.value ht⟩
  | succ k ih =>
    refine ⟨h.diff.comp hd,shift_uniform h.value ht,?_⟩
    rw [show fderiv ℝ (F ∘ P) = fun z => (fderiv ℝ F (P z)).comp (fderiv ℝ P z)
      from funext fun z => fderiv_comp z (h.diff _) (hd _)]
    exact (ih h.derivative (hp.of_le (by omega))).bilinear hp
      (ContinuousLinearMap.compL ℝ Base3 Base3 Y)

lemma compose {f : Y → Z} (h : Order 0 k F)
    (ht : ∀ x, ∃ y, Tendsto F (skyEnd x) (𝓝 y))
    (hf : ContDiff ℝ k f) : Order 0 k (f ∘ F) := by
  have hv : Uniform 0 (f ∘ F) := by
    rw [uniform_iff]
    intro x
    obtain ⟨y,hy⟩ := ht x
    simp only [pow_zero,one_mul]
    exact ((hf.continuous.tendsto _).comp hy).norm.isBigO_one ℝ
  induction k generalizing Z with
  | zero => exact ⟨hf.continuous.comp h.continuous,hv⟩
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hf
    refine ⟨hf.1.comp h.diff,hv,?_⟩
    rw [show fderiv ℝ (f ∘ F) = fun z => (fderiv ℝ f (F z)).comp (fderiv ℝ F z)
      from funext fun z => fderiv_comp z (hf.1 _) (h.diff z)]
    have hc : Uniform 0 (fderiv ℝ f ∘ F) := by
      rw [uniform_iff]
      intro x
      obtain ⟨y,hy⟩ := ht x
      simp only [pow_zero,one_mul]
      exact ((hf.2.2.continuous.tendsto _).comp hy).norm.isBigO_one ℝ
    exact (ih h.lower hf.2.2 hc).bilinear h.derivative (ContinuousLinearMap.compL ℝ Base3 Y Z)

lemma compact_bound (h : Order 0 k F) (K : Set V3) (hk : IsCompact K) :
    ∃ C : ℝ, ∀ s, 0 ≤ s → ∀ x ∈ K, ‖F (s,x)‖ ≤ C := by
  apply hk.induction_on (p := fun U => ∃ C : ℝ, ∀ s, 0 ≤ s → ∀ x ∈ U, ‖F (s,x)‖ ≤ C)
  · exact ⟨0, by simp⟩
  · rintro S T hST ⟨C,hC⟩
    exact ⟨C,fun s hs x hx => hC s hs x (hST hx)⟩
  · rintro S T ⟨B,hB⟩ ⟨C,hC⟩
    refine ⟨max B C,fun s hs x hx => ?_⟩
    rcases hx with hx|hx
    · exact (hB s hs x hx).trans (le_max_left _ _)
    · exact (hC s hs x hx).trans (le_max_right _ _)
  intro x _
  obtain ⟨U,hU,C,_,R,_,hb⟩ := h.value x
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have hc : IsCompact (Icc 0 R ×ˢ Metric.closedBall x δ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn h.continuous.continuousOn
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hδ),max M C,?_⟩
  intro s hs y hy
  rcases le_total s R with ht|ht
  · exact (hM (s,y) ⟨⟨hs,ht⟩,hy⟩).trans (le_max_left _ _)
  · exact (show ‖F (s,y)‖ ≤ C by simpa using hb y (hd hy) s ht).trans (le_max_right _ _)

lemma spatial (h : Order 0 (k+1) F) :
    Order 0 k (fun z : Base3 => fderiv ℝ (fun y => F (z.1,y)) z.2) := by
  let B := (ContinuousLinearMap.compL ℝ V3 Base3 Y).flip (ContinuousLinearMap.inr ℝ ℝ V3)
  have he : (fun z : Base3 => fderiv ℝ (fun y => F (z.1,y)) z.2) =
      fun z => B (fderiv ℝ F z) := by
    funext z
    exact ((h.diff z).hasFDerivAt.comp z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) _))).fderiv
  rw [he]
  exact h.derivative.linear B

theorem spatial_bounds (h : Order 0 2 F) (K : Set V3) (hk : IsCompact K) :
    ∃ C : ℝ, ∀ s, 0 ≤ s → ∀ x ∈ K, ‖F (s,x)‖ ≤ C ∧
      ‖fderiv ℝ (fun y => F (s,y)) x‖ ≤ C ∧ ∀ a b : V3, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
        ‖fderiv ℝ (fderiv ℝ (fun y => F (s,y))) x a b‖ ≤ C := by
  obtain ⟨A,hA⟩ := h.compact_bound K hk
  obtain ⟨B,hB⟩ := h.spatial.compact_bound K hk
  obtain ⟨C,hC⟩ := h.spatial.spatial.compact_bound K hk
  refine ⟨max A (max B C),fun s hs x hx => ⟨(hA _ hs _ hx).trans (le_max_left _ _),
    (hB _ hs _ hx).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩⟩
  intro a b ha hb
  let M := fderiv ℝ (fderiv ℝ (fun y => F (s,y))) x
  calc
    _ ≤ ‖M‖ * ‖a‖ * ‖b‖ := M.le_opNorm₂ _ _
    _ ≤ ‖M‖ * 1 * 1 := by gcongr
    _ = ‖M‖ := by simp
    _ ≤ _ := (hC _ hs _ hx).trans ((le_max_right _ _).trans (le_max_right _ _))

end Order

namespace Gauge

variable (D : Gauge)

def tilt (z : Base3) :=
  exp (primitive D.κ z) • ((fderiv ℝ D.intercept z.2).comp (ContinuousLinearMap.snd ℝ ℝ V3) -
    fderiv ℝ D.remaining z)

def inverseChart (z : Base3) :=
  ContinuousLinearMap.id ℝ Base3 + (ContinuousLinearMap.inl ℝ ℝ V3).comp (D.tilt z)

lemma undo (z u : Base3) :
    fderiv ℝ D.chart z (D.inverseChart z u) = u := by
  have he : D.inverseChart z u = u + (D.tilt z u) • ((1,0) : Base3) := by
    simp [inverseChart]
  rw [D.chart_derivative,he,map_add,map_smul,D.coord_radial,D.coord_derivative,tilt]
  ext
  · simp only [_root_.smul_apply,sub_apply,ContinuousLinearMap.comp_apply,
      smul_eq_mul,show (ContinuousLinearMap.snd ℝ ℝ V3) u = u.2 from rfl]
    rw [mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    ring
  · simp

lemma tilt_order : Order 0 1 D.tilt := by
  have ht := D.order.integrate (by decide : 0 < 2)
  have h₀ : Order 0 1 (fun z => exp (primitive D.κ z)) :=
    ((Order.of_second ht).lower.weaken (Nat.zero_le _)).compose
      (fun x => ⟨_,ht.value.zero x⟩) Real.contDiff_exp
  have h₁ : Order 0 1 (fun z => fderiv ℝ D.intercept z.2) :=
    Order.fixed (by simpa using D.intercept_smooth.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2))
  have h₂ := (Order.of_second D.remaining_decay).derivative.weaken (Nat.zero_le _)
  exact h₀.smul ((h₁.linear ((ContinuousLinearMap.compL ℝ Base3 V3 ℝ).flip
    (ContinuousLinearMap.snd ℝ ℝ V3))).sub h₂)

lemma inverse_order : Order 0 1 D.inverseChart :=
  by
    have ht := D.tilt_order.linear ((ContinuousLinearMap.compL ℝ Base3 ℝ Base3) (ContinuousLinearMap.inl ℝ ℝ V3))
    exact (Order.constant (ContinuousLinearMap.id ℝ Base3)).add ht

variable (hc : ContDiff ℝ 4 D.chart)

lemma extension_escape (x : V3) : Tendsto D.extension (skyEnd x) (skyEnd x) := by
  refine (D.graph_escape x).congr' ?_
  filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
  exact Prod.ext (D.full_eq hz).symm (D.extension_snd z).symm

include hc

lemma extension_derivative (z : Base3) (hz : 0 < z.1) :
    fderiv ℝ D.extension z = D.inverseChart (D.extension z) := by
  have he : D.chart ∘ D.extension =ᶠ[𝓝 z] id := by
    filter_upwards [(continuous_fst.tendsto z).eventually (lt_mem_nhds hz)] with y hy
    exact (D.extension_eq y).trans (Prod.ext (D.trim_eq (le_of_lt hy)) rfl)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hc.differentiable (by norm_num) _)
    ((D.extension_smooth hc).differentiable (by norm_num) _),fderiv_id] at hd
  apply ContinuousLinearMap.ext
  intro u
  apply D.chart_derivative_injective
  rw [D.undo]
  exact DFunLike.congr_fun hd u

lemma extension_order : Order 0 1 (fderiv ℝ D.extension) := by
  have hm : ContDiff ℝ 1 (fderiv ℝ D.extension) :=
    (D.extension_smooth hc).fderiv_right (by norm_num)
  have ht : ∀ x, ∃ y, Tendsto D.extension (skyEnd x) (skyEnd y) :=
    fun x => ⟨x,D.extension_escape x⟩
  have h₀ : Order 0 0 (fderiv ℝ D.extension) :=
    ⟨hm.continuous, Order.replace_uniform
      (Order.shift_uniform D.inverse_order.value ht) (D.extension_derivative hc)⟩
  exact (D.inverse_order.shift ((D.extension_smooth hc).differentiable (by norm_num)) ht h₀).replace
    (by simpa using hm) (D.extension_derivative hc)

lemma substituted {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Base3 → Y}
    (h : Order 0 2 F) : Order 0 2 (F ∘ D.extension) :=
  h.shift ((D.extension_smooth hc).differentiable (by norm_num))
    (fun x => ⟨_, D.extension_escape x⟩) (D.extension_order hc)

lemma distance_order : Order 0 2 (fun z : Base3 => D.fullRadius z - z.1 - D.intercept z.2) := by
  have hf := (D.substituted hc ((Order.of_second D.remaining_decay).weaken (Nat.zero_le _))).neg
  refine hf.replace ?_ ?_
  · exact (((D.full_smooth hc).of_le (by norm_num)).sub contDiff_fst).sub
      ((D.intercept_smooth.of_le (by norm_num)).comp contDiff_snd)
  intro z hz
  have he := D.full_chart z
  rw [D.trim_eq hz.le,coord] at he
  have hh : (D.fullRadius z,z.2) = D.extension z := Prod.ext rfl (D.extension_snd z).symm
  change D.fullRadius z - D.intercept z.2 + D.remaining (D.fullRadius z,z.2) = z.1 at he
  rw [hh] at he
  rw [Function.comp_apply]
  linarith

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
