module

public import NullPenrose.Uniformization.FGTrajectory

/-!
# Angular flow with finite differentiability

For each finite order Cᵏ⁺¹ the weighted integral equation has a Cᵏ⁺¹
solution operator. The inverse function theorem applies because the
iteration is a strict contraction. Including the elapsed time as an
additional initial datum gives joint differentiability in the starting
point and time. The construction is used near the FG wall, where the
size of the collar may depend on the requested order.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

noncomputable section
namespace NullPenrose.Uniformization.FG.Flow

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal

section Profiles

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

lemma order_pos (k : ℕ) : (1 : WithTop ℕ∞) ≤ ((k+1 : ℕ) : WithTop ℕ∞) := by
  exact_mod_cast Nat.succ_pos k

lemma order_ne (k : ℕ) : ((k+1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero k

section Superposition

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

theorem postcomp {f : C(E,F)} {n : ℕ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (f.comp : C(K,E) → C(K,F)) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact ContinuousMap.continuous_postcomp _
  | succ n ih =>
    let D : C(E, E →L[ℝ] F) := ⟨_, hf.continuous_fderiv (order_ne n)⟩
    have hs := ih (f := D) (hf.fderiv_right (by rw [Nat.cast_succ]))
    rw [Nat.cast_succ, contDiff_iff_contDiffAt]
    intro u
    let H := f.comp (⟨Prod.snd, continuous_snd⟩ : C(K × E, E))
    let H' := D.comp (⟨Prod.snd, continuous_snd⟩ : C(K × E, E))
    refine contDiffAt_superpose_succ (H := H) (D := H') ?_ hs.contDiffAt
    exact Eventually.of_forall fun v t => (hf.differentiable (order_ne n) (v t)).hasFDerivAt

end Superposition

/-- A Cᵏ⁺¹ contraction has a Cᵏ⁺¹ inverse for its difference from
the identity. The function `u` may be any choice of solutions. -/
theorem resolvent [CompleteSpace E] {f u : E → E} {q : ℝ≥0}
    (hf : ContDiff ℝ (k+1 : ℕ) f) (hc : ContractingWith q f)
    (hu : ∀ x, u x - f (u x) = x) : ContDiff ℝ (k+1 : ℕ) u := by
  let G := fun y => y - f y
  have hs : ContDiff ℝ (k+1 : ℕ) G := contDiff_id.sub hf
  have hG : Function.Injective G := by
    intro x y he
    have hd : dist x y = dist (f x) (f y) := by
      change x - f x = y - f y at he
      have eq : x - y = f x - f y := by
        calc
          _ = (y - f y + f x) - y := congrArg (· - y) (sub_eq_iff_eq_add.mp he)
          _ = _ := by abel
      rw [dist_eq_norm, dist_eq_norm, eq]
    by_contra hne
    have hp := dist_pos.mpr hne
    exact (hc.toLipschitzWith.dist_le_mul x y).not_gt
      (by rw [← hd]; exact mul_lt_of_lt_one_left hp hc.1)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  let y := u x
  have he : G y = x := hu x
  have hn : ‖fderiv ℝ f y‖ < 1 :=
    (norm_fderiv_le_of_lipschitz ℝ hc.toLipschitzWith).trans_lt hc.1
  let L := ContinuousLinearEquiv.ofUnit (Units.oneSub (fderiv ℝ f y) hn)
  have hd : HasFDerivAt G (L : E →L[ℝ] E) y :=
    (hasFDerivAt_id y).sub (hf.differentiable (order_ne k) y).hasFDerivAt
  have hs' := hs.contDiffAt (x := y)
  have hi := hs'.to_localInverse hd (order_ne k)
  have hr := (hs'.hasStrictFDerivAt hd (order_ne k)).eventually_right_inverse
  rw [he] at hi hr
  exact hi.congr_of_eventuallyEq (hr.mono fun z hz => hG ((hu z).trans hz.symm))

variable {T : ℝ} (hT : 0 ≤ T)

section LinearMaps

/-- Embed a starting value as a constant path. -/
def constantPath (K E : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] C(K,E) := by
  let L : E →ₗ[ℝ] C(K,E) := {
    toFun := ContinuousMap.const K
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine L.mkContinuous 1 (fun v => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl

/-- Multiplication by the exponential weight on the compact interval. -/
def weight (T K : ℝ) : C(Icc 0 T,E) →L[ℝ] C(Icc 0 T,E) :=
  pointwise (Icc 0 T) E E
    ⟨fun t => Real.exp (2*K*t.1) • ContinuousLinearMap.id ℝ E, by fun_prop⟩

theorem weight_apply (K : ℝ) (u : C(Icc 0 T,E)) (t : Icc 0 T) :
    weight T K u t = Real.exp (2*K*t.1) • u t := rfl

variable [CompleteSpace E]

def clipped (u : C(Icc 0 T,E)) (s : ℝ) : E := u (Set.projIcc 0 T hT s)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem continuous_clipped (u : C(Icc 0 T,E)) : Continuous (clipped hT u) :=
  u.continuous.comp continuous_projIcc

/-- The primitive from time zero on the space of continuous paths. -/
def primitive : C(Icc 0 T,E) →L[ℝ] C(Icc 0 T,E) := by
  let L : C(Icc 0 T,E) →ₗ[ℝ] C(Icc 0 T,E) := {
    toFun := fun u => {
      toFun := fun t => ∫ s in (0:ℝ)..t.1, clipped hT u s
      continuous_toFun := by
        have hc := continuous_clipped hT u
        have hd : Continuous (fun t => ∫ s in (0:ℝ)..t, clipped hT u s) :=
          continuous_iff_continuousAt.mpr fun t =>
            (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
              hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
        exact hd.comp continuous_subtype_val }
    map_add' := by
      intro u v
      ext t
      exact intervalIntegral.integral_add ((continuous_clipped hT u).intervalIntegrable 0 t.1)
        ((continuous_clipped hT v).intervalIntegrable 0 t.1)
    map_smul' := by
      intro a u
      ext t
      exact intervalIntegral.integral_smul a (clipped hT u) }
  refine L.mkContinuous T (fun u => ?_)
  apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg _))).mpr
  intro t
  have hb (x : ℝ) (_ : x ∈ uIoc 0 t.1) : ‖clipped hT u x‖ ≤ ‖u‖ := u.norm_coe_le_norm _
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg t.2.1, mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _))

theorem primitive_apply (u : C(Icc 0 T,E)) (t : Icc 0 T) :
    primitive hT u t = ∫ s in (0:ℝ)..t.1, clipped hT u s := rfl

end LinearMaps

variable [CompleteSpace E]

/-- The inverse of `id - f` for a Cᵏ⁺¹ contraction `f`. -/
theorem exists_resolvent {f : E → E} {q : ℝ≥0}
    (hf : ContDiff ℝ (k+1 : ℕ) f) (hc : ContractingWith q f) :
    ∃ G : E → E, ContDiff ℝ (k+1 : ℕ) G ∧ ∀ v, v + f (G v) = G v := by
  have hs (v : E) : ContractingWith q (fun u => v + f u) := by
    refine ⟨hc.1, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    rw [dist_add_left]
    exact hc.toLipschitzWith.dist_le_mul _ _
  let G v := ContractingWith.fixedPoint _ (hs v)
  have he (v) : v + f (G v) = G v := ContractingWith.fixedPoint_isFixedPt (hs v)
  exact ⟨G, resolvent hf hc (fun v => sub_eq_iff_eq_add.mpr (he v).symm), he⟩

omit [CompleteSpace E] in
theorem weight_neg (K : ℝ) (u : C(Icc 0 T,E)) (t : Icc 0 T) :
    weight T (-K) u t = (Real.exp (2*K*t.1))⁻¹ • u t := by
  rw [weight_apply, mul_neg, neg_mul, Real.exp_neg]

variable {f : E → E} (hf : ContDiff ℝ (k+1 : ℕ) f)
include hf

omit [CompleteSpace E] in
theorem autonomous_continuous : Continuous (Function.uncurry (fun _ : ℝ => f)) :=
  hf.continuous.comp continuous_snd

theorem regular_iterate (K : ℝ) :
    ContDiff ℝ (k+1 : ℕ) (iterate hT K 0 (fun _ : ℝ => f) (autonomous_continuous hf)) := by
  let F : C(E,E) := ⟨f, hf.continuous⟩
  have he : iterate hT K 0 (fun _ : ℝ => f) (autonomous_continuous hf) =
      weight T (-K) ∘ (primitive hT) ∘ F.comp ∘ weight T K := by
    ext u t
    rw [Function.comp_apply, weight_neg, Function.comp_apply, Function.comp_apply, primitive_apply]
    change (Real.exp (2*K*t.1))⁻¹ • ((0:E) + ∫ s in (0:ℝ)..t.1, f (extend hT K u s)) = _
    rw [zero_add]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc 0 T := by
      rw [uIcc_of_le t.2.1] at hs
      exact ⟨hs.1,hs.2.trans t.2.2⟩
    simp only [extend, clipped, projIcc_of_mem hT hs', ContinuousMap.comp_apply, weight_apply]
    rfl
  rw [he]
  exact (weight T (-K)).contDiff.comp ((primitive hT).contDiff.comp
    ((postcomp (f := F) hf).comp (weight T K).contDiff))

include hT in
/-- Autonomous solutions on the entire closed interval. Time derivatives
hold at both endpoints. Each fixed-time map is Cᵏ⁺¹ in the initial value. -/
theorem family {K : ℝ≥0} (hl : LipschitzWith K f) :
    ∃ y : E → ℝ → E, (∀ v, Continuous (y v)) ∧ (∀ v, y v 0 = v) ∧
      (∀ v t, t ∈ Icc 0 T → HasDerivAt (y v) (f (y v t)) t) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ (k+1 : ℕ) (fun v => y v t) := by
  let H := fun _ : ℝ => f
  have hh := autonomous_continuous hf
  let S := iterate hT K 0 H hh
  have hc : ContractingWith (1/2 : ℝ≥0) S := by
    apply contracting hT _ _ _ hh K.coe_nonneg
    intro t _ x y
    simpa only [dist_eq_norm] using hl.dist_le_mul x y
  obtain ⟨G, hs, he⟩ := exists_resolvent (regular_iterate hT hf K) hc
  let L := (weight T (-(K:ℝ))).comp (constantPath (Icc 0 T) E)
  let U := G ∘ L
  let Y (v : E) := update hT K v H (U v)
  have hy (v : E) (t : ℝ) (ht : t ∈ Icc 0 T) : extend hT K (U v) t = Y v t := by
    have hz := congrArg (fun p : C(Icc 0 T,E) => p ⟨t,ht⟩) (he (L v))
    rw [ContinuousMap.add_apply, show L v = weight T (-(K:ℝ)) (constantPath (Icc 0 T) E v)
      from rfl, weight_neg] at hz
    change (Real.exp (2*(K:ℝ)*t))⁻¹ • v + (Real.exp (2*(K:ℝ)*t))⁻¹ •
      ((0:E) + ∫ s in (0:ℝ)..t, f (extend hT K (U v) s)) = U v ⟨t,ht⟩ at hz
    rw [zero_add, ← smul_add] at hz
    unfold extend
    rw [projIcc_of_mem hT ht, ← hz, smul_inv_smul₀ (Real.exp_pos _).ne']
    rfl
  refine ⟨Y, fun v => ?_, fun _ => by simp [Y, update], fun v t ht => ?_, fun t ht => ?_⟩
  · exact continuous_iff_continuousAt.mpr fun t =>
      (deriv_update hT K v H hh (U v) t).continuousAt
  · have hd := deriv_update hT K v H hh (U v) t
    rw [hy v t ht] at hd
    exact hd
  · have hu : ContDiff ℝ (k+1 : ℕ) U := hs.comp L.contDiff
    have hc' : ContDiff ℝ (k+1 : ℕ) (fun v => extend hT K (U v) t) :=
      contDiff_const.smul ((ContinuousMap.evalCLM ℝ (M := E) (Set.projIcc 0 T hT t)).contDiff.comp hu)
    simpa only [hy _ t ht] using hc'

omit [CompleteSpace E] in
/-- A Cᵏ⁺¹ vector field in finite dimension agrees on any closed ball
with a globally Lipschitz Cᵏ⁺¹ vector field. -/
theorem truncation [FiniteDimensional ℝ E] (R : ℝ) :
    ∃ F : E → E, ContDiff ℝ (k+1 : ℕ) F ∧ (∃ K, LipschitzWith K F) ∧ EqOn F f (closedBall 0 R) := by
  obtain ⟨χ, hs, _, hc, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := (k+1 : ℕ))
    (isOpen_ball (x := (0:E)) (ε := R+1)) isClosed_closedBall
    (closedBall_subset_ball (lt_add_one R))
  have hk : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hc]
    exact (isCompact_closedBall (0:E) (R+1)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hs' : ContDiff ℝ (k+1 : ℕ) (χ • f) := hs.smul hf
  have hc' : HasCompactSupport (χ • f) := hk.smul_right
  obtain ⟨C, hC⟩ := (hs'.continuous_fderiv (order_ne k)).bounded_above_of_compact_support
    (hc'.fderiv ℝ)
  refine ⟨χ • f, hs', ⟨⟨max 0 C, le_max_left _ _⟩, ?_⟩, fun x hx => ?_⟩
  · refine lipschitzWith_of_nnNorm_fderiv_le (hs'.differentiable (order_ne k)) fun x => ?_
    exact (hC x).trans (le_max_right _ _)
  · simp [(he x).mp hx]

include hT in
/-- A uniform a priori estimate on every partial solution gives a common
Cᵏ⁺¹ family over the whole interval. Outside the chosen set of starting
values the family solves the truncated equation. -/
theorem family_of_bound [FiniteDimensional ℝ E] {A : Set E} {R : ℝ}
    (h₀ : ∀ v ∈ A, ‖v‖ < R)
    (hb : ∀ v ∈ A, ∀ t ∈ Icc 0 T, ∀ y : ℝ → E, y 0 = v →
      (∀ s ∈ Icc 0 t, HasDerivAt y (f (y s)) s) → ‖y t‖ < R) :
    ∃ y : E → ℝ → E, (∀ v, y v 0 = v) ∧
      (∀ v ∈ A, ∀ t ∈ Icc 0 T, HasDerivAt (y v) (f (y v t)) t) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ (k+1 : ℕ) (fun v => y v t) := by
  obtain ⟨F, hs, ⟨K, hl⟩, he⟩ := truncation hf R
  obtain ⟨y, hc, hy, hd, hsm⟩ := family hT hs hl
  refine ⟨y, hy, ?_, hsm⟩
  intro v hv
  let H := fun t => ‖y v t‖
  have hH : Continuous H := (hc v).norm
  have hinit : H 0 < R := by simpa [H, hy] using h₀ v hv
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 T) (hu : H t ≤ R) :
      HasDerivAt (y v) (f (y v t)) t := by
    rw [← he (show y v t ∈ closedBall 0 R by simpa [mem_closedBall, H] using hu)]
    exact hd v t ht
  have hit (t : ℝ) (ht : 0 ≤ t) (hu : R ≤ H t) :
      ∃ s ∈ Icc 0 t, H s = R :=
    intermediate_value_Icc ht hH.continuousOn (show R ∈ Icc (H 0) (H t) from ⟨hinit.le, hu⟩)
  intro t ht
  apply hderiv t ht
  by_contra! hbad
  let S := Icc (0:ℝ) T ∩ {s | H s = R}
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hH continuous_const)
  obtain ⟨u, hu, hue⟩ := hit t ht.1 hbad.le
  obtain ⟨r, hr, hrmin⟩ := hk.exists_isLeast ⟨u, ⟨hu.1, hu.2.trans ht.2⟩, hue⟩
  have hr' : H r = R := hr.2
  apply (show H r < R from ?_).ne hr'
  refine hb v hv r hr.1 (y v) (hy v) fun x hx =>
    hderiv x ⟨hx.1, hx.2.trans hr.1.2⟩ ?_
  by_contra! hx'
  obtain ⟨s, hs', hse⟩ := hit x hx.1 hx'.le
  have hle : r ≤ s := hrmin ⟨⟨hs'.1, hs'.2.trans (hx.2.trans hr.1.2)⟩, hse⟩
  exact hx'.ne (hse.symm.trans (congrArg H (le_antisymm hs'.2 (hx.2.trans hle))))

omit [CompleteSpace E] in
/-- Compact-interval uniqueness needs only local Lipschitz regularity. -/
theorem solution_unique {a b : ℝ} {u v : ℝ → E}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (f (u t)) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (f (v t)) t)
    (he : u a = v a) : EqOn u v (Icc a b) := by
  have huc : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  let K := u '' Icc a b ∪ v '' Icc a b
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn huc).union
    (isCompact_Icc.image_of_continuousOn hvc)
  have hs := hf.of_le (order_pos k)
  obtain ⟨_, hl⟩ := hs.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => K) (v := fun _ => f)
    (fun _ _ => hl) huc (fun t ht => (hu t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    hvc (fun t ht => (hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) he

/-- A priori control, locally uniform in the initial point. -/
def LocalBounds (f : E → E) (T : ℝ) : Prop :=
  ∀ x, ∃ A ∈ 𝓝 x, ∃ R : ℝ, (∀ v ∈ A, ‖v‖ < R) ∧
    (∀ v ∈ A, ∀ t ∈ Icc 0 T, ∀ y : ℝ → E, y 0 = v →
      (∀ s ∈ Icc 0 t, HasDerivAt y (f (y s)) s) → ‖y t‖ < R)

include hT in
/-- Local bounds suffice for a Cᵏ⁺¹ family on an entire time interval.
Overlapping choices of truncation give the same endpoint by uniqueness. -/
theorem family_of_local_bounds [FiniteDimensional ℝ E] (hb : LocalBounds f T) :
    ∃ y : E → ℝ → E, (∀ v, y v 0 = v) ∧
      (∀ v t, t ∈ Icc 0 T → HasDerivAt (y v) (f (y v t)) t) ∧
      ∀ t ∈ Icc 0 T, ContDiff ℝ (k+1 : ℕ) (fun v => y v t) := by
  choose A ha R hr₀ hr using hb
  choose Y hy hd hs using fun v => family_of_bound hT hf (hr₀ v) (hr v)
  let y v := Y v v
  have hy' (v) : y v 0 = v := hy v v
  have hd' (v) (t) (ht : t ∈ Icc 0 T) : HasDerivAt (y v) (f (y v t)) t :=
    hd v v (mem_of_mem_nhds (ha v)) t ht
  refine ⟨y, hy', hd', fun t ht => contDiff_iff_contDiffAt.mpr fun v => ?_⟩
  apply (hs v t ht).contDiffAt.congr_of_eventuallyEq
  filter_upwards [ha v] with w hw
  exact solution_unique hf (hd' w) (hd v w hw) ((hy' w).trans (hy v w).symm) ht

end Profiles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

structure FullFlow (k : ℕ) (f : E → E) where
  map : E × ℝ → E
  regular : ContDiff ℝ (k+1 : ℕ) map
  zero : ∀ v, map (v,0) = v
  solve : ∀ v t, HasDerivAt (fun s => map (v,s)) (f (map (v,t))) t

variable {k : ℕ}

def timeField (f : E → E) (p : E × ℝ) : E × ℝ := (p.2 • f p.1,0)

theorem timeField_regular (hf : ContDiff ℝ (k+1 : ℕ) f) : ContDiff ℝ (k+1 : ℕ) (timeField f) := by
  unfold timeField
  fun_prop

theorem timeField_const {T : ℝ} {v : E × ℝ} {y : ℝ → E × ℝ} (hy : y 0 = v)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt y (timeField f (y t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (y t).2 = v.2 := by
  have hd' (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun u => (y u).2) 0 s :=
    (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s (hd s hs)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hd' s hs).hasDerivWithinAt) (C := 0) (by simp) t ht
  simpa [hy, sub_eq_zero] using he

theorem timeField_bound {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    LocalBounds (timeField f) 1 := by
  intro p
  have hM := (norm_nonneg _).trans (hb 0)
  let K := ‖p‖ + 1
  have hK : 0 ≤ K := by unfold K; positivity
  have hv (v : E × ℝ) (h : v ∈ closedBall p 1) : ‖v‖ ≤ K := by
    simpa [K, add_comm] using (dist_triangle v p 0).trans
      (add_le_add_left (mem_closedBall.mp h) (dist p 0))
  refine ⟨closedBall p 1, closedBall_mem_nhds p zero_lt_one, K + K * M + 1,
    fun v h => (hv v h).trans_lt (by linarith [mul_nonneg hK hM]), ?_⟩
  intro v h t ht y hy hd
  have hb' (s : ℝ) (hs : s ∈ Ico 0 t) : ‖timeField f (y s)‖ ≤ K * M := by
    have h₂ : ‖v.2‖ ≤ K := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hv v h)
    rw [timeField, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      timeField_const hy hd (Ico_subset_Icc_self hs), norm_smul]
    exact mul_le_mul h₂ (hb _) (norm_nonneg _) hK
  have hl := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hd s hs).hasDerivWithinAt) hb' t (right_mem_Icc.mpr ht.1)
  rw [hy, sub_zero] at hl
  have hu := hl.trans (mul_le_of_le_one_right (mul_nonneg hK hM) ht.2)
  linarith [norm_le_norm_sub_add (y t) v, hv v h]

theorem flow_of_local_bounds [FiniteDimensional ℝ E] (hf : ContDiff ℝ (k+1 : ℕ) f)
    (hb : LocalBounds (timeField f) 1) : Nonempty (FullFlow k f) := by
  obtain ⟨y,hy,hd,hs⟩ := family_of_local_bounds zero_le_one (timeField_regular hf) hb
  let X := fun x a s => (y (x,a) s).1
  have hX (x : E) (a : ℝ) : X x a 0 = x := by simp [X, hy]
  have hD (x : E) (a s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (X x a) (a • f (X x a s)) s := by
    have h₀ := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s (hd (x,a) s h)
    change HasDerivAt (X x a) ((y (x,a) s).2 • f (X x a s)) s at h₀
    rwa [timeField_const (hy (x,a)) (hd (x,a)) h] at h₀
  let Φ : E × ℝ → E := fun p => X p.1 p.2 1
  have hΦ : ContDiff ℝ (k+1 : ℕ) Φ := (hs _ (right_mem_Icc.mpr zero_le_one)).fst
  have hscale (x : E) (a s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : Φ (x,s*a) = X x a s := by
    have hv (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
        HasDerivAt (fun r => X x a (s*r)) ((s*a) • f (X x a (s*r))) r := by
      have hr' : s*r ∈ Icc (0:ℝ) 1 :=
        ⟨mul_nonneg h.1 hr.1, (mul_le_of_le_one_left hr.1 h.2).trans hr.2⟩
      have h' : HasDerivAt (fun r => s*r) s r := by
        simpa using (hasDerivAt_id' r).const_mul s
      rw [← smul_smul]
      exact (hD x a _ hr').scomp r h'
    have he := solution_unique (hf.const_smul (s*a)) (hD x (s*a)) hv (by simp [hX])
      (right_mem_Icc.mpr zero_le_one)
    simpa only [mul_one] using he
  refine ⟨⟨Φ,hΦ,fun x => ?_,fun x t => ?_⟩⟩
  · simpa [hX] using hscale x 1 0 (left_mem_Icc.mpr zero_le_one)
  let u := fun r => Φ (x,r)
  have hs' : ContDiff ℝ (k+1 : ℕ) u := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hstep (a : ℝ) (ha : a ≠ 0) (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt u (f (u (s*a))) (s*a) := by
    have ht : HasDerivAt (fun r => r*a) a s := by
      simpa using (hasDerivAt_id' s).mul_const a
    have hu : HasDerivAt u (deriv u (s*a)) (s*a) :=
      (hs'.differentiable (order_ne k) (s*a)).hasDerivAt
    have h₁ : HasDerivAt (fun r => u (r*a)) (a • deriv u (s*a)) s := by
      simpa only [Function.comp_def] using hu.scomp s ht
    have h₂ : HasDerivWithinAt (fun r => u (r*a)) (a • f (X x a s)) (Icc 0 1) s :=
      (hD x a s h).hasDerivWithinAt.congr (fun r hr => hscale x a r hr) (hscale x a s h)
    have hi := uniqueDiffOn_Icc zero_lt_one s h
    have he := smul_right_injective E ha
      ((h₁.hasDerivWithinAt.derivWithin hi).symm.trans (h₂.derivWithin hi))
    rwa [he, ← hscale x a s h] at hu
  by_cases ht : t = 0
  · subst t
    simpa only [zero_mul] using hstep 1 one_ne_zero 0 (left_mem_Icc.mpr zero_le_one)
  simpa only [one_mul] using hstep t ht 1 (right_mem_Icc.mpr zero_le_one)

theorem flow_of_bound [FiniteDimensional ℝ E] (hf : ContDiff ℝ (k+1 : ℕ) f)
    {M : ℝ} (hb : ∀ v, ‖f v‖ ≤ M) : Nonempty (FullFlow k f) :=
  flow_of_local_bounds hf (timeField_bound hb)

theorem flow_of_compact [FiniteDimensional ℝ E] (hf : ContDiff ℝ (k+1 : ℕ) f)
    (hc : HasCompactSupport f) : Nonempty (FullFlow k f) := by
  obtain ⟨_,hb⟩ := hf.continuous.bounded_above_of_compact_support hc
  exact flow_of_bound hf hb

theorem global_unique (hf : ContDiff ℝ (k+1 : ℕ) f) {u v : ℝ → E}
    (hu : ∀ t, HasDerivAt u (f (u t)) t)
    (hv : ∀ t, HasDerivAt v (f (v t)) t)
    (he : u 0 = v 0) : u = v := by
  funext t
  rcases le_total 0 t with ht|ht
  · exact solution_unique hf (fun s _ => hu s) (fun s _ => hv s) he (right_mem_Icc.mpr ht)
  have rev (w : ℝ → E) (hw : ∀ s, HasDerivAt w (f (w s)) s) (s : ℝ) :
      HasDerivAt (fun r => w (-r)) (-f (w (-s))) s := by
    simpa [Function.comp_def] using (hw (-s)).scomp s (hasDerivAt_id' s).neg
  simpa using solution_unique hf.neg (fun s _ => rev u hu s) (fun s _ => rev v hv s)
    (by simpa using he) (right_mem_Icc.mpr (neg_nonneg.mpr ht))

namespace FullFlow

variable (F : FullFlow k f) (hf : ContDiff ℝ (k+1 : ℕ) f)
include hf

theorem compose (v : E) (t s : ℝ) : F.map (F.map (v,t),s) = F.map (v,t+s) := by
  have hd (s : ℝ) :
      HasDerivAt (fun u => F.map (v,t+u)) (f (F.map (v,t+s))) s := by
    simpa [Function.comp_def] using (F.solve v (t+s)).scomp s ((hasDerivAt_id' s).const_add t)
  exact congrFun (global_unique hf (F.solve (F.map (v,t))) hd (by simp [F.zero])) s

theorem cancel (v : E) (t : ℝ) : F.map (F.map (v,t),-t) = v := by
  rw [F.compose hf, add_neg_cancel, F.zero]

end FullFlow

end NullPenrose.Uniformization.FG.Flow
end
