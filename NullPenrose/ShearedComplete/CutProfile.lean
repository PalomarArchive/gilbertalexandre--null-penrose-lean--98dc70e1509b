module

public import NullPenrose.ShearedComplete.CutCritical

/-!
# # Identification of the electromagnetic profile on every good ray

The common scale limit is fixed first. Impacts and phases may use
different subsequences on different generators. The initial electric
covector determines the resulting profile independently of these choices.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Radiation.Cut

variable {A : Radiation} {S : D3Smooth} {θ : Voltage} {F : Family A S θ}

def Good (F : Family A S θ) (ω : Angle) :=
  ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0),
    0 < s ∧ s ∉ (S.X ω).cuts ∧ Tendsto (fun n => F.defect n ω s) atTop (𝓝 0)

def impactValue (θ : Voltage) (a t : ℝ) :=
  if θ.val = 0 then 0 else a^4 * t / θ.val^2

def trial (A : Radiation) (S : D3Smooth) (θ : Voltage) (a : ℝ) (ω : Angle) :=
  impactValue θ a (Complex.normSq (field A S ω 0))

namespace Limit

variable (L : Limit F) (ω : Angle)

structure Ray where
  d : ℝ
  hd : 0 ≤ d
  z : ℂ
  σ : ℕ → ℕ
  mono : StrictMono σ
  impact : Tendsto (fun n => (L.N ω (σ n)).d) atTop (𝓝 d)
  turn : Tendsto (fun n => phase ((L.test (σ n)).angle ω)) atTop (𝓝 z)

theorem extract : Nonempty (L.Ray ω) := by
  let X (n : ℕ) := ((L.N ω n).d,phase ((L.test n).angle ω))
  let K := Icc 0 (8*L.a) ×ˢ Metric.closedBall (0 : ℂ) 1
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hh : ∀ᶠ n in atTop, X n ∈ K := by
    filter_upwards [L.compact] with n h
    have ha : (L.N ω n).a ≤ 2 * L.a := h.2
    have hd := (L.N ω n).hd
    have ht : (L.N ω n).d ≤ 4*(L.N ω n).a := by
      simpa only [Real.sqrt_sq hd] using (L.N ω n).h.sqrt_le
    exact ⟨⟨hd,by change (L.N ω n).d ≤ _; linarith⟩,
      Metric.mem_closedBall.mpr (by rw [dist_zero_right,norm_phase])⟩
  obtain ⟨⟨d,z⟩,hx,σ,hs,he⟩ := hk.tendsto_subseq' (x := X) hh.frequently
  exact ⟨⟨d,hx.1.1,z,σ,hs,(continuous_fst.tendsto (d,z)).comp he,
    (continuous_snd.tendsto (d,z)).comp he⟩⟩


namespace Ray

variable {L ω} (R₀ : L.Ray ω)

lemma turn_norm : ‖R₀.z‖ = 1 := by
  refine tendsto_nhds_unique R₀.turn.norm ?_
  simpa only [norm_phase] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))

lemma scale : Tendsto (fun n => (L.N ω (R₀.σ n)).a) atTop (𝓝 L.a) :=
  L.tends.comp R₀.mono.tendsto_atTop

lemma subcritical (h : Good F ω) (ht : 0 < θ.val) :
    Sub θ L.a (R₀.d^2) := by
  refine ⟨L.ha,sq_nonneg _,?_⟩
  by_contra! hc
  have ha := L.ha
  have hl : 0 < limit2 θ L.a := div_pos (pow_pos ha _) (peak_pos θ)
  have hd : 0 < R₀.d := R₀.hd.lt_of_ne (fun he => by
    rw [← he] at hc
    nlinarith)
  have hp := show 0 < (θ.val*L.a*R₀.d)/(8*L.a)^3 by positivity
  apply no_floor F.h ω hp
  filter_upwards [h] with s hs
  have hC := (L.amplitude ω hs.1 hs.2.1 hs.2.2).comp R₀.mono.tendsto_atTop
  have hD := (((R₀.scale.const_mul θ.val).mul R₀.impact).div
    ((R₀.scale.const_mul 8).pow 3) (by positivity))
  refine le_of_tendsto_of_tendsto hD hC ?_

  have ht' := trapped hs.1.le ha R₀.scale R₀.impact (fun n => (L.N ω (R₀.σ n)).h) hc
  filter_upwards [ht'] with n hn
  let N := L.N ω (R₀.σ n)
  change θ.val*N.a*N.d/(8*N.a)^3 ≤ θ.val*N.a*N.d/(N.r s)^3
  have hn' : N.r s ≤ 8*N.a := hn
  have ha' := N.h.ha
  have hd' := N.hd
  have hr' : 0 < N.r s := N.h.pos hs.1.le
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hr'.le hn' _)


lemma limit_C (h : Good F ω) (ht : 0 < θ.val) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => (L.N ω (R₀.σ n)).C s) atTop
      (𝓝 (C₀ θ L.a R₀.d (R θ L.a (R₀.d^2) s))) := by
  have hsub := R₀.subcritical h ht
  have hr := (hsub.smooth_R hs).continuousAt.tendsto.comp
    (R₀.scale.prodMk_nhds ((R₀.impact.pow 2).prodMk_nhds (tendsto_const_nhds (x := s))))
  exact ((R₀.scale.const_mul θ.val).mul R₀.impact).div (hr.pow 3) (pow_ne_zero _ (hsub.pos hs).ne')

lemma formula (h : Good F ω) (ht : 0 < θ.val) {s : ℝ} (hs : 0 ≤ s) :
    R₀.z * field A S ω s = C₀ θ L.a R₀.d (R θ L.a (R₀.d^2) s) := by
  have hsub := R₀.subcritical h ht
  have hr : ContinuousOn (R θ L.a (R₀.d^2)) (Ici 0) :=
    fun _ hs => (hsub.diff_R hs).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun t => C₀ θ L.a R₀.d (R θ L.a (R₀.d^2) t)) (Ici 0) :=
    continuousOn_const.div (hr.pow 3) (fun _ h => pow_ne_zero _ (hsub.pos h).ne')
  refine everywhere (continuousOn_const.mul (field_continuous F.h.smooth S ω))
    (Complex.continuous_ofReal.comp_continuousOn hp) ?_ hs

  filter_upwards [h] with u hu
  have he := (L.current ω hu.1 hu.2.1 hu.2.2).comp R₀.mono.tendsto_atTop
  have hc : Tendsto (fun n => (L.N ω (R₀.σ n)).ε u) atTop (𝓝 (R₀.z * field A S ω u)) := by
    refine (R₀.turn.mul_const _).congr' ?_
    filter_upwards [R₀.mono.tendsto_atTop.eventually (L.measured ω hu.1.le)] with n hn
    exact hn.symm
  have hv := hc.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (R₀.limit_C h ht hu.1.le))
  exact sub_eq_zero.mp (tendsto_nhds_unique hv he)


lemma trial_eq (h : Good F ω) (ht : 0 < θ.val) : trial A S θ L.a ω = R₀.d^2 := by
  have ha := L.ha
  have hs := R₀.subcritical h ht
  have hp := R₀.formula h ht (s := 0) le_rfl
  rw [hs.R_zero] at hp
  have hm := congrArg Complex.normSq hp
  rw [map_mul,Complex.normSq_eq_norm_sq R₀.z,R₀.turn_norm,one_pow,one_mul,
    Complex.normSq_ofReal] at hm
  rw [trial,impactValue,ite_eq_right ht.ne',hm,C₀,RN.charge]
  field_simp

lemma transport (h : Good F ω) (ht : 0 < θ.val) {s : ℝ} (hs : 0 ≤ s) :
    field A S ω s = ((L.a/R θ L.a (R₀.d^2) s)^3 : ℝ) • field A S ω 0 := by
  have hz := norm_ne_zero_iff.mp (show ‖R₀.z‖ ≠ 0 by rw [R₀.turn_norm]; exact one_ne_zero)
  have hsub := R₀.subcritical h ht
  have hp := R₀.formula h ht (s := 0) le_rfl
  rw [hsub.R_zero] at hp
  apply mul_left_cancel₀ hz
  rw [R₀.formula h ht hs,mul_smul_comm, hp]
  rw [Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  unfold C₀
  have ha := L.ha
  have hr := hsub.pos hs
  field_simp

end Ray


include L in
lemma neutral (h : Good F ω) (ht : θ.val = 0) {s : ℝ} (hs : 0 ≤ s) :
    field A S ω s = 0 := by
  refine everywhere (field_continuous F.h.smooth S ω) (continuousOn_const (c := (0:ℂ))) ?_ hs
  filter_upwards [h] with t ht'
  have hm := L.amplitude ω ht'.1 ht'.2.1 ht'.2.2
  have hz : (fun n => (L.N ω n).C t) = fun _ => 0 := by
    ext n
    have hi : (L.N ω n).θ.val = 0 := ht
    rw [Beam.C,C₀,RN.charge,hi,zero_mul,zero_mul,zero_div]
  rw [hz] at hm
  exact norm_eq_zero.mp (tendsto_nhds_unique hm tendsto_const_nhds)

theorem profile (h : Good F ω) :
    Sub θ L.a (trial A S θ L.a ω) ∧ ∀ s ≥ 0,
       field A S ω s = ((L.a/R θ L.a (trial A S θ L.a ω) s)^3 : ℝ) • field A S ω 0 := by
  rcases θ.property.1.eq_or_lt with ht|ht
  · rw [trial,impactValue,ite_eq_left ht.symm]
    exact ⟨⟨L.ha,le_rfl,div_pos (pow_pos L.ha _) (peak_pos θ)⟩,fun s hs => by
      rw [L.neutral ω h ht.symm hs,L.neutral ω h ht.symm le_rfl,smul_zero]⟩
  obtain ⟨R₀⟩ := L.extract ω
  rw [R₀.trial_eq h ht]
  exact ⟨R₀.subcritical h ht,fun _ hs => R₀.transport h ht hs⟩

end Limit

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
