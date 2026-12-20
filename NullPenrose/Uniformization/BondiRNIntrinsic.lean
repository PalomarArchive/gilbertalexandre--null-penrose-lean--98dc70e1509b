module

public import NullPenrose.Uniformization.BondiRNTwist

/-!
# Recovering optical rows from the induced metric

Along a ray, two twist-free nonsingular coframes for the same metric
differ by a constant orthogonal matrix. Their normalized asymptotics
at infinity fix this matrix. In particular, regular comparison data can
be recognized from the metric of the embedded null hypersurface without
identifying frames or prescribing the comparison Jacobi equation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open NullPenrose.Characteristic.Momentum (Plane P)

/-- Change of coframe, computed by raising each row. -/
def transition (F M : M2) : M2 := Matrix.of fun i => displacement M (F i)

lemma transition_mul {M : M2} (F : M2) (h : M.det ≠ 0) :
    transition F M * M = F := by
  ext i j
  have hi := congrFun (transpose_displacement h (F i)) j
  simp only [Matrix.mul_apply,transition,Matrix.of_apply]
  simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm] using hi

lemma gram_symm {F V : M2} (h : (Fᵀ * V).IsSymm) : Vᵀ * F = Fᵀ * V := by
  have he := h.eq
  rwa [transpose_mul,transpose_transpose] at he

lemma rate_zero {M F m v Q q : M2} (hn : M.det ≠ 0)
    (he : Fᵀ*F = Mᵀ*M) (h : Q*M = F) (hd : q*M + Q*m = v)
    (hr : Fᵀ*v = Mᵀ*m) : q = 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hn)
  have ht : IsUnit Fᵀ := by
    have hf := congrArg Matrix.det he
    simp only [det_mul,det_transpose] at hf
    rw [Matrix.isUnit_iff_isUnit_det,det_transpose,isUnit_iff_ne_zero]
    exact left_ne_zero_of_mul (hf.trans_ne (mul_ne_zero hn hn))
  have hg : Fᵀ*Q = Mᵀ := hu.mul_right_cancel (by rw [Matrix.mul_assoc,h,he])
  rw [← hd,Matrix.mul_add,←Matrix.mul_assoc _ Q,hg,add_eq_right] at hr
  apply hu.mul_right_cancel
  rw [Matrix.zero_mul]
  exact ht.mul_left_cancel (by rw [Matrix.mul_zero,hr])

lemma product_derivative {F M : ℝ → M2} {v m : M2}
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (v i j) s)
    (hm : ∀ i j, HasDerivAt (fun t => M t i j) (m i j) s) (i j : Fin 2) :
    HasDerivAt (fun t => (F t * M t) i j) ((v*M s + F s*m) i j) s := by
  simp only [Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_two]
  exact (((hf i 0).mul (hm 0 j)).add ((hf i 1).mul (hm 1 j))).congr_deriv (by ring)

lemma gram_derivative_symm {F : ℝ → M2} {v : M2}
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (v i j) s)
    (hv : ((F s)ᵀ * v).IsSymm) (i j : Fin 2) :
    HasDerivAt (fun t => ((F t)ᵀ * F t) i j) (2*((F s)ᵀ*v) i j) s := by
  exact (gram_derivative hf i j).congr_deriv (by rw [gram_symm hv,Matrix.add_apply,two_mul])

lemma transition_derivative {F M : ℝ → M2} {v m : M2}
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (v i j) s)
    (hm : ∀ i j, HasDerivAt (fun t => M t i j) (m i j) s)
    (hF : ((F s)ᵀ * v).IsSymm) (hM : ((M s)ᵀ * m).IsSymm)
    (hg : ∀ᶠ t in 𝓝 s, (F t)ᵀ*F t = (M t)ᵀ*M t)
    (hd : ∀ᶠ t in 𝓝 s, (M t).det ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun t => transition (F t) (M t) i j) 0 s := by
  let Q := fun t => transition (F t) (M t)
  let q : M2 := Matrix.of fun i j => deriv (fun t => Q t i j) s
  have hq (i j) : HasDerivAt (fun t => Q t i j) (q i j) s :=
    (displacement_diff (fun i j => (hm i j).differentiableAt)
      (W := fun t => F t i) (fun j => (hf i j).differentiableAt) hd.self_of_nhds j).hasDerivAt
  have h₁ : (F s)ᵀ*v = (M s)ᵀ*m := by
    ext a b
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    refine (gram_derivative_symm hf hF a b).unique
      ((gram_derivative_symm hm hM a b).congr_of_eventuallyEq ?_)
    filter_upwards [hg] with t ht using congrArg (fun A => A a b) ht
  have h₂ : q*M s + Q s*m = v := by
    ext a b
    refine ((product_derivative hq hm a b).congr_of_eventuallyEq ?_).unique (hf a b)
    filter_upwards [hd] with t ht using congrArg (fun A => A a b) (transition_mul (F t) ht).symm
  have h₀ := rate_zero hd.self_of_nhds hg.self_of_nhds (transition_mul (F s) hd.self_of_nhds)
    h₂ h₁
  exact (hq i j).congr_deriv (by rw [h₀,Matrix.zero_apply])

lemma transition_cont {F M : ℝ → M2}
    (hf : ∀ i j, ContinuousOn (fun t => F t i j) (Ici 0))
    (hm : ∀ i j, ContinuousOn (fun t => M t i j) (Ici 0))
    (hn : ∀ t ≥ 0, (M t).det ≠ 0) (i j : Fin 2) :
    ContinuousOn (fun t => transition (F t) (M t) i j) (Ici 0) := by
  have hρ : ContinuousOn (fun t => (M t).det) (Ici 0) := by
    simp_rw [det_fin_two]
    exact ((hm 0 0).mul (hm 1 1)).sub ((hm 0 1).mul (hm 1 0))
  apply (continuousOn_const.div hρ hn).mul
  fin_cases j
  · exact ((hm 1 1).mul (hf i 0)).sub ((hm 1 0).mul (hf i 1))
  · exact ((hm 0 0).mul (hf i 1)).sub ((hm 0 1).mul (hf i 0))

lemma constant_frame {F M : ℝ → M2} {Q : M2}
    (hf : ∀ i j, Tendsto (fun t => F t i j / t) atTop (𝓝 ((1:M2) i j)))
    (hm : ∀ i j, Tendsto (fun t => M t i j / t) atTop (𝓝 ((1:M2) i j)))
    (he : ∀ t ≥ 0, Q*M t = F t) : Q = 1 := by
  ext i j
  have h := ((hm 0 j).const_mul (Q i 0)).add ((hm 1 j).const_mul (Q i 1))
  have hi : ∀ t, Q i 0 * (M t 0 j / t) + Q i 1 * (M t 1 j / t) = (Q*M t) i j / t := by
    intro t
    rw [Matrix.mul_apply,Fin.sum_univ_two,add_div,mul_div_assoc,mul_div_assoc]
  have hj : Q i 0 * (1:M2) 0 j + Q i 1 * (1:M2) 1 j = Q i j := by
    simpa only [Matrix.mul_apply,Fin.sum_univ_two] using
      congrArg (fun A => A i j) (Matrix.mul_one Q)
  rw [hj] at h
  refine tendsto_nhds_unique (h.congr' ?_) (hf i j)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (hi t).trans (by rw [he t ht])

lemma beam_symm (N : Beam) (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    ((N.M s)ᵀ * N.Dm s).IsSymm := by
  rw [←N.A_velocity hs.le]
  change ((N.M s)ᵀ * (N.A s * N.M s))ᵀ = _
  rw [transpose_mul,transpose_mul,transpose_transpose,(N.A_symm hs hn).eq,Matrix.mul_assoc]

/-- Metric rigidity through finite optical joins. -/
theorem gram_reconstructs (N : Beam) (hh : N.H.IsSymm)
    (hg : ∀ s ≥ 0, (predicted N s)ᵀ * predicted N s = (N.M s)ᵀ * N.M s) :
    Reconstructed N := by
  obtain ⟨V,hV⟩ := predicted_jet N hh
  have hn (s : ℝ) (hs : 0 ≤ s) : (N.M s).det ≠ 0 :=
    (N.M_det _).trans_ne (N.ρ_pos hs).ne'
  have hc (i j : Fin 2) : ContinuousOn (fun t => predicted N t i j) (Ici 0) :=
    fun t ht => ((hV t ht).1 i j).continuousAt.continuousWithinAt
  let Q := transition (predicted N 0) (N.M 0)
  have he (s : ℝ) (hs : 0 ≤ s) : Q*N.M s = predicted N s := by
    have ha : transition (predicted N s) (N.M s) = Q := by
      ext i j
      refine finite_constant N.X.finite hs
        ((transition_cont hc N.M_cont hn i j).mono Icc_subset_Ici_self) ?_
      intro t ht h₀
      exact transition_derivative (hV t ht.1.le).1 (N.M_diff ht.1 h₀)
        (hV t ht.1.le).2 (beam_symm N ht.1 h₀)
        ((lt_mem_nhds ht.1).mono fun _ hx => hg _ hx.le)
        ((lt_mem_nhds ht.1).mono fun _ hx => hn _ hx.le) i j
    rw [← ha,transition_mul _ (hn s hs)]
  have hu := constant_frame (predicted_ratio N) N.X.M_ratio he
  intro s hs
  have h := he s hs
  rw [hu,one_mul] at h
  exact h

/-- Matching the two-metric of every affine cut against the actual
induced metric of the exterior immersion. -/
def Isometric (S : Complete) (Z : Test θ) (p : V3 → ℝ) :=
  ∀ ω s, 0 ≤ s →
    let M := ((S.X ω).rotated (Z.angle ω)).M s
    screenMetric Z p ω s = Mᵀ * M

lemma Realized.isometric {p : V3 → ℝ} (h : Realized S Z) (hp : Generates Z p) :
    Isometric S Z p := by
  intro ω s hs
  dsimp only
  rw [screen_eq hp ω hs,h ω s hs]

lemma realization_iff {p : V3 → ℝ} (hp : Generates Z p) (ω : Angle)
    (N : Beam) (hq : N.θ = θ) (ha : N.a = Z.a) (hd : N.d = Z.d ω) (hh : N.H = Z.H ω) :
    Reconstructed N ↔ ∀ s ≥ 0, screenMetric Z p ω s = (N.M s)ᵀ * N.M s := by
  constructor
  · intro hr s hs
    rw [realization ω N hq ha hd hh hr hs,screen_eq hp ω hs]
  intro he
  apply gram_reconstructs N (hh.symm ▸ hessian_symm hp ω)
  intro s hs
  rw [predicted,Beam.r,Beam.y,hq,ha,hd,hh,← he s hs,screen_eq hp ω hs,coframe,
    Test.radius,Z.d_sq]

theorem Isometric.realized {p : V3 → ℝ} (h : Isometric S Z p) (hp : Generates Z p) :
    Realized S Z := by
  intro ω s hs
  let N : Beam := ⟨θ,Z.a,Z.d ω,Z.H ω,Real.sqrt_nonneg _,subcritical Z ω,
    (S.X ω).rotated (Z.angle ω),fun _ => 0,continuous_const,.empty⟩
  have hr := (realization_iff hp ω N rfl rfl rfl rfl).mpr (h ω)
  exact realization ω N rfl rfl rfl rfl hr hs

end Exterior

end NullPenrose.ShearedFit.RN
