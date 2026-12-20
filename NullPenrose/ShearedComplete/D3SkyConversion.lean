module

public import NullPenrose.ShearedComplete.D3Continuation
public import NullPenrose.ShearedComplete.FitSmooth

/-!
# The zero-charge kernels in areal and affine coordinates

The reciprocal-radius integrals defining the Reissner–Nordström family
reduce exactly to the Schwarzschild delay and length. Both identities
are obtained by taking limits along the constructed comparison ray.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

variable {a d : ℝ}

theorem limit_zero (a : ℝ) : limit2 uncharged a = Schwarzschild.dc a ^ 2 := by
  rw [limit2,peak_uncharged,Schwarzschild.dc]
  linear_combination (9:ℝ) * a^2 / 4 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)).symm

theorem sub_zero_iff (a : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    Sub uncharged a (d^2) ↔ 0 < a ∧ d < Schwarzschild.dc a := by
  have h (ha : 0 < a) : 0 < Schwarzschild.dc a := by
    unfold Schwarzschild.dc
    positivity
  constructor
  · rintro ⟨ha,_,hs⟩
    rw [limit_zero] at hs
    exact ⟨ha,lt_of_pow_lt_pow_left₀ 2 (h ha).le hs⟩
  rintro ⟨ha,hs⟩
  exact ⟨ha,sq_nonneg _, (limit_zero a) ▸ pow_lt_pow_left₀ hs hd (by norm_num : 2 ≠ 0)⟩

theorem speed_zero (a d r : ℝ) : D uncharged a (d^2) r = Schwarzschild.D a d r := by
  simp [D,Q,f,factor,uncharged,Schwarzschild.D,Schwarzschild.Q,Schwarzschild.f,mul_comm]

theorem time_zero (a d : ℝ) : travel uncharged a (d^2) = Schwarzschild.travel a d := by
  funext r
  simp [travel,Schwarzschild.travel,speed_zero]

theorem length_zero (a d : ℝ) : lker uncharged a (d^2) = Schwarzschild.lker a d := by
  funext r
  simp only [lker,Schwarzschild.lker,Schwarzschild.lDens,speed_zero]
  simp [f,factor,uncharged,Schwarzschild.f]

theorem radius_zero (a d : ℝ) :
    R uncharged a (d^2) =
      Function.invFun (fun r => Schwarzschild.travel a d (max (20*a/21) r)) := by
  rw [R,time_zero]

variable (h : Sub uncharged a (d^2)) (hd : 0 ≤ d)
include h hd

theorem subcrit : Schwarzschild.Subcrit a d :=
  ⟨h.ha,hd,((sub_zero_iff _ hd).mp h).2⟩

theorem terminal_length_zero : Lker uncharged a (d^2) = Schwarzschild.Lker a d := by
  have hl := h.tendsto_l
  rw [length_zero] at hl
  exact tendsto_nhds_unique hl (intervalIntegral_tendsto_integral_Ioi a
    (subcrit h hd).integrableOn_lDens h.tendsto_R)

theorem intercept_zero : c uncharged a (d^2) = Schwarzschild.intercept a d := by
  have hh := subcrit h hd
  have hi := intervalIntegral_tendsto_integral_Ioi a hh.integrableOn_delay h.tendsto_R
  refine tendsto_nhds_unique h.tendsto_c ((tendsto_const_nhds.sub hi).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with s hs
  obtain ⟨hr,he⟩ := h.spec hs
  have ht := hh.continuousOn_invD.mono ((uIcc_of_le hr).subset.trans Icc_subset_Ici_self)
  rw [time_zero,Schwarzschild.travel] at he
  rw [intervalIntegral.integral_sub
    ht.intervalIntegrable intervalIntegrable_const,
    he,intervalIntegral.integral_const]
  simp
  ring

omit hd h in
theorem iso_zero (a d s : ℝ) :
    kY uncharged a (d^2) s = a / (R uncharged a (d^2) s)^3 := by
  simp [kY,k,mass2,charge,uncharged]

omit hd in
theorem aniso_zero {s : ℝ} (hs : 0 ≤ s) :
    hY uncharged a (d^2) s =
      3 * a * Schwarzschild.D a d (R uncharged a (d^2) s) *
        Schwarzschild.lker a d (R uncharged a (d^2) s) / (R uncharged a (d^2) s)^4 := by
  have ht : ∀ r, tidal uncharged a r = 3*a/(2*r^5) := by
    simp [tidal,mass2,charge,uncharged]
  have hp := h.pos hs
  rw [hY,gY,g,lY,speed_zero,length_zero,ht]
  field_simp

omit hd h in
theorem admissible_zero (z : State) :
    z ∈ admissible uncharged ↔ 0 < z.1 ∧ ∀ x, ‖z.2 x‖ < Schwarzschild.dc z.1 := by
  have he (x) : impact (pt x,WithLp.ofLp (z.2 x)) = ‖z.2 x‖ ^ 2 :=
    Theorem12Fit.dot_ofLp _
  constructor
  · intro h
    refine ⟨(h north).ha,fun x => ?_⟩
    have hl := h x
    rw [he] at hl
    exact ((sub_zero_iff _ (norm_nonneg _)).mp hl).2
  rintro ⟨ha,hs⟩ x
  rw [he]
  exact (sub_zero_iff _ (norm_nonneg _)).mpr ⟨ha,hs x⟩

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
