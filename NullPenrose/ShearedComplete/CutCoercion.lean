module

public import NullPenrose.ShearedComplete.CutMass
public import NullPenrose.ShearedComplete.CutPotential

/-!
# # Almost-everywhere identification of the radiative covector

The optical potential stays positive at fixed affine times, even if
a sequence of trial impacts approaches criticality. The vanishing
losses therefore identify the measured covector with C times the
second coframe row in the rotating comparison frames.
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

variable {A : Radiation} {S : D3Smooth} {θ : Voltage}

def field (A : Radiation) (S : D3Smooth) (ω : Angle) (s : ℝ) :=
  epsilon ((S.X ω).M s) (project (axes ω) (A.star (s,sky ω)))

def phase (a : ℝ) : ℂ := ⟨cos a,-sin a⟩

lemma norm_phase (a : ℝ) : ‖phase a‖ = 1 := by
  rw [Complex.norm_def,show Complex.normSq (phase a) = 1 by
    simp [phase,Complex.normSq_apply]; nlinarith [cos_sq_add_sin_sq a],Real.sqrt_one]

lemma rotate (M : M2) (v : Plane) (a : ℝ) :
    epsilon (Turn.matrix a M) (Turn.vec a v) = phase a * epsilon M v := by
  obtain ⟨hr,hi⟩ := Maxwell.epsilon_vec a M v
  exact Complex.ext (by rw [hr]; simp [phase]) (by rw [hi]; simp [phase]; ring)

structure Limit (F : Family A S θ) where
  a : ℝ
  ha : 0 < a
  index : ℕ → ℕ
  mono : StrictMono index
  tends : Tendsto (fun m => (F.Z (index m)).a) atTop (𝓝 a)

lemma Family.limit (F : Family A S θ) (hl : S.toComplete.Laws)
    (hp : S.toComplete.InitialPressure) (he : Sharp A S θ) :
    Nonempty (Limit F) := by
  obtain ⟨a,ha,σ,hs,ht⟩ := F.extract hl hp he
  exact ⟨⟨a,ha,σ,hs,ht⟩⟩

namespace Limit

variable {F : Family A S θ} (L : Limit F) (ω : Angle)

abbrev N (n : ℕ) := F.beam (L.index n) ω
abbrev test (n : ℕ) := F.Z (L.index n)

lemma compact :
    ∀ᶠ n in atTop, L.a/2 ≤ (L.test n).a ∧ (L.test n).a ≤ 2*L.a := by
  exact L.tends.eventually (Icc_mem_nhds (half_lt_self L.ha) (by linarith [L.ha]))

lemma inner (s : ℝ) : ∀ᶠ n in atTop, s ≤ horizon (L.index n) :=
  (grows.comp L.mono.tendsto_atTop).eventually (eventually_ge_atTop s)


lemma control {s : ℝ} (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    ∃ c d : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * Complex.normSq ((L.N ω n).ε s - ((L.N ω n).C s : ℂ)) ≤
      d * F.defect (L.index n) ω s := by
  let δ := (min (s/2) ((L.a/2)/32)/(2*L.a+s))^2
  let κ := 3*(L.a/2)^2/(4*(2*L.a+s)^4)
  have ha := L.ha
  have hr := (S.X ω).ρ_pos hs.le
  have hd : 0 < δ := by unfold δ; positivity
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ*(S.X ω).ρ s * δ^2,2*(κ+(S.X ω).j s),by positivity,?_⟩
  filter_upwards [L.compact] with n h
  let m := L.index n
  let N := L.N ω n
  have hv := F.slots m ω hs hn
  have hm := (F.data m).dominant_beam (F.sheet m).toComplete (F.smooth m) (F.Z m) ω
    ((F.laws m).cone ω s hs hn)
  have hε : Complex.normSq (N.ε s) ≤ N.j s := sub_nonneg.mp hm.null
  have hf := N.h.lapse_bound (half_pos ha) h.1 h.2 hs.le
  have hp := N.potential_bound (half_pos ha) h.1 h.2 hs
  rw [← F.area_eq m ω s]
  exact N.radiation_control hs hd hk hf.1 hf.2 hp hε hv.2.1 hv.2.2


lemma current {s : ℝ} (hs : 0 < s) (hn : s ∉ (S.X ω).cuts)
    (hd : Tendsto (fun m => F.defect m ω s) atTop (𝓝 0)) :
    Tendsto (fun n => (L.N ω n).ε s - ((L.N ω n).C s : ℂ)) atTop (𝓝 0) := by
  obtain ⟨c,d,hc,h⟩ := L.control ω hs hn
  have h₁ : Tendsto (fun n => d * F.defect (L.index n) ω s / c) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div,Function.comp_def] using
      (((hd.comp L.mono.tendsto_atTop).const_mul d).div_const c)
  have h₂ : Tendsto (fun n =>
      Complex.normSq ((L.N ω n).ε s - ((L.N ω n).C s : ℂ))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ => Complex.normSq_nonneg _)) ?_ h₁
    filter_upwards [h] with n hh
    exact (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le hh)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Complex.norm_def,Real.sqrt_zero] using h₂.sqrt


lemma measured {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ n in atTop,
      (L.N ω n).ε s = phase ((L.test n).angle ω) * field A S ω s := by
  filter_upwards [L.inner s] with n hn
  let m := L.index n
  have h : (L.N ω n).t s = Turn.vec ((L.test n).angle ω)
      (project (axes ω) (A.star (s,sky ω))) := by
    rw [(F.data m).beam_t (F.sheet m).toComplete (F.smooth m) (F.Z m),rotated,
      (F.old m ω hs hn).2,basis]
  rw [Beam.ε,h,F.coframe_eq m ω,rotate]
  rfl


lemma amplitude {s : ℝ} (hs : 0 < s) (hn : s ∉ (S.X ω).cuts)
    (hd : Tendsto (fun m => F.defect m ω s) atTop (𝓝 0)) :
    Tendsto (fun n => (L.N ω n).C s) atTop (𝓝 ‖field A S ω s‖) := by
  have he := tendsto_zero_iff_norm_tendsto_zero.mp (L.current ω hs hn hd)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ he
  filter_upwards [L.measured ω hs.le] with n h
  let N := L.N ω n
  have hc : 0 ≤ N.C s := div_nonneg (mul_nonneg (charge_bounds N.θ N.h.ha).1 N.hd)
    (pow_pos (N.h.pos hs.le) _).le
  have hx : ‖N.ε s‖ = ‖field A S ω s‖ := by rw [h,norm_mul,norm_phase,one_mul]
  have hy : ‖(N.C s : ℂ)‖ = N.C s := by rw [Complex.norm_real,Real.norm_of_nonneg hc]
  change Dist.dist (N.C s) _ ≤ ‖N.ε s - (N.C s : ℂ)‖
  have hv := abs_norm_sub_norm_le (N.ε s) (N.C s : ℂ)
  rw [hy,hx] at hv
  rwa [dist_comm,Real.dist_eq]

end Limit

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
