module

public import NullPenrose.ShearedComplete.CutSize

/-!
# # Compactness of the comparison radii at charged equality

A nonzero initial electric flux gives a ray and a positive time with
nonzero electric component. Vanishing of its electric square bounds
the fitted radii even at extremality, where the shift loss vanishes.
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

lemma everywhere {E : Type*} [TopologicalSpace E] [T2Space E] {f g : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (he : f =ᵐ[MeasureTheory.volume.restrict (Ioi 0)] g) : EqOn f g (Ici 0) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici] at he
  exact Measure.eqOn_of_ae_eq he hf hg (by rw [interior_Ici,closure_Ioi])

namespace Family

variable {A : Radiation} {S : D3Smooth} {θ : Voltage} (F : Family A S θ)
  (n : ℕ) (ω : Angle) {s : ℝ}

lemma area_eq (s : ℝ) : (F.beam n ω).ρ s = (S.X ω).ρ s :=
  (F.data n).beam_ρ (F.sheet n).toComplete (F.smooth n) (F.Z n) ω s

lemma coframe_eq (s : ℝ) :
    (F.beam n ω).M s = Turn.matrix ((F.Z n).angle ω) ((S.X ω).M s) :=
  (F.data n).beam_M (F.sheet n).toComplete (F.smooth n) (F.Z n) ω s

lemma electric_bound (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    ∃ D : ℝ, ∀ m,
      |A.electric (s,sky ω)| ≤
        |(F.beam m ω).radialMismatch s (A.electric (s,sky ω)) ((F.Z m).φ₁ s (sky ω))| +
        D/(F.Z m).a := by
  obtain ⟨K,_,hK⟩ := matrix_bound (S.X ω) s
  refine ⟨64*K^2*s*√((S.X ω).j s)/(S.X ω).ρ s + 1,?_⟩
  intro m
  let N := F.beam m ω
  have hm : ∀ t ∈ Icc 0 s, ∀ i j, |N.M t i j| ≤ K := by
    intro t ht i j
    unfold N
    rw [F.coframe_eq m ω]
    exact hK t ht _ i j
  have h := (F.data m).dominant_beam (F.sheet m).toComplete (F.smooth m) (F.Z m) ω
    ((F.laws m).cone ω s hs hn)
  have hε : Complex.normSq (N.ε s) ≤ N.j s := sub_nonneg.mp h.null
  have hb := pair_bound N hs.le hm hε
  rw [show N.ρ s = _ from F.area_eq m ω s] at hb
  rw [add_div,Beam.radialMismatch]
  have hc := field_bound (F.Z m) ω hs.le
  change |Maxwell.pair (N.ε s) (N.Uvec s)| ≤ 64*K^2*s*√((S.X ω).j s)/(S.X ω).ρ s/(F.Z m).a at hb
  change |A.electric _| ≤ |A.electric _ - Maxwell.pair (N.ε s) (N.Uvec s) - _| + _
  rw [abs_le] at hb hc
  rw [abs_le]
  constructor <;> linarith [le_abs_self (A.electric (s,sky ω) -
    Maxwell.pair (N.ε s) (N.Uvec s) - (F.Z m).φ₁ s (sky ω)),
    neg_le_abs (A.electric (s,sky ω) -
    Maxwell.pair (N.ε s) (N.Uvec s) - (F.Z m).φ₁ s (sky ω))]


lemma upper_ray (hs : 0 < s) (hn : s ∉ (S.X ω).cuts)
    (hd : Tendsto (fun m => F.defect m ω s) atTop (𝓝 0))
    (hp : A.electric (s,sky ω) ≠ 0) :
    ∃ B : ℝ, ∀ᶠ m in atTop, (F.Z m).a ≤ B := by
  obtain ⟨D,hD⟩ := F.electric_bound ω hs hn
  let p := |A.electric (s,sky ω)|
  have h0 : 0 < p := abs_pos.mpr hp
  have hr := (S.X ω).ρ_pos hs.le
  refine ⟨D/(p/2),?_⟩
  filter_upwards [grows.eventually (eventually_ge_atTop s),
    hd.eventually (gt_mem_nhds (show 0 < (S.X ω).ρ s * (p/2)^2 by positivity))] with m ht hm
  have he := (F.slots m ω hs hn).1
  rw [F.area_eq m ω,(F.old m ω hs.le ht).1] at he
  have hc := (lt_of_le_of_lt he hm)
  have hq := (lt_of_mul_lt_mul_left hc hr.le)
  have hb := (sq_lt_sq.mp hq)
  rw [abs_of_pos (half_pos h0)] at hb
  have hk : p/2 ≤ D/(F.Z m).a := by
    have hh := hD m
    change p ≤ _ at hh
    linarith
  exact (le_div_iff₀ (half_pos h0)).mpr
    ((mul_comm _ _).trans_le ((le_div_iff₀ (F.Z m).ha).mp hk))


lemma upper (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (he : Sharp A S θ) (hq : A.netCharge S.toComplete ≠ 0) :
    ∃ B : ℝ, ∀ᶠ m in atTop, (F.Z m).a ≤ B := by
  by_contra hb
  apply hq
  apply integral_eq_zero_of_ae
  filter_upwards [F.defect_zero hl hp he] with ω hω
  have hz : A.chargeDensity S.toComplete ω =ᵐ[MeasureTheory.volume.restrict (Ioi 0)] fun _ => 0 := by
    filter_upwards [hω] with t ht
    have hp : A.electric (t,sky ω) = 0 := by
      by_contra hn
      exact hb (F.upper_ray ω ht.1 ht.2.1 ht.2.2 hn)
    rw [chargeDensity,hp,mul_zero]
  exact everywhere (F.h.transport.ray ω) continuousOn_const hz (mem_Ici.mpr le_rfl)

lemma lower : mean S.u ≤ (F.Z n).a := by
  have hf : (∫ ω, c θ (F.Z n).a ((F.Z n).y (sky ω)) ∂skyProb) = mean S.u :=
    (F.hf n).fit
  rw [← hf]
  calc
    _ ≤ ∫ _ω : Angle, (F.Z n).a ∂skyProb :=
      integral_mono (integrable_skyProb (F.Z n).c_cont.continuousOn) (integrable_const _)
        (fun y => ((F.Z n).domain y).c_le)
    _ = _ := by rw [integral_const,probReal_univ,one_smul]


lemma upper_zero (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (he : Sharp A S θ) : θ.val = 0 → ∃ B : ℝ, ∀ᶠ m in atTop, (F.Z m).a ≤ B := by
  intro hθ
  refine ⟨2*S.toComplete.area + 2*F.C^2,Eventually.of_forall fun m => ?_⟩
  obtain ⟨hi,_,hs⟩ := F.squares hl m
  unfold Sharp at he
  rw [← he,hθ] at hs
  have hu : 0 ≤ ∫ ω, S.toComplete.lower ω + F.gap m ω ∂skyProb :=
    integral_nonneg fun ω => add_nonneg (Complete.lower_nonneg hp ω) (F.gap_nonneg m ω)
  have hb : 2*(F.sheet m).toComplete.energy ≤ 2*S.toComplete.energy + F.C^2/horizon m :=
    Cut.energy F.C hl (positive m)
  have hv := voltage_loss_nonneg (F.Z m) (F.ζ m)
  have hc := div_le_self (sq_nonneg F.C) (show 1 ≤ horizon m from one_le_pow₀ (by norm_num))
  norm_num at hs
  have ha := (F.Z m).ha
  have hq : ((F.Z m).a - S.toComplete.area)^2/(2*(F.Z m).a) ≤ F.C^2 := by linarith
  have hd := (div_le_iff₀ (by positivity : 0 < 2*(F.Z m).a)).mp hq
  apply le_of_mul_le_mul_left _ ha
  nlinarith [sq_nonneg S.toComplete.area]


lemma extract (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (he : Sharp A S θ) :
    ∃ a : ℝ, 0 < a ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun m => (F.Z (σ m)).a) atTop (𝓝 a) := by
  have ha := Complete.area_pos (S := S.toComplete) S.layered.cancellation
  have hh : ∃ B : ℝ, ∀ᶠ m in atTop, (F.Z m).a ≤ B := by
    by_cases hq : A.netCharge S.toComplete = 0
    · apply F.upper_zero hl hp he
      have hb : S.toComplete.area ≤ 2*S.toComplete.energy := S.layered.bound hl hp
      unfold Sharp at he
      rw [hq] at he
      by_contra! hn
      nlinarith [mul_pos (sq_pos_of_ne_zero hn) ha]
    exact F.upper hl hp he hq
  obtain ⟨B,hB⟩ := hh
  have hm : ∀ᶠ m in atTop, (F.Z m).a ∈ Icc (mean S.u) B :=
    hB.mono fun m h => ⟨F.lower m,h⟩
  obtain ⟨a,ha,σ,hs,h⟩ := isCompact_Icc.tendsto_subseq'
    (x := fun m => (F.Z m).a) hm.frequently
  exact ⟨a,(mean_pos S.delay.continuous S.layered.upos).trans_le ha.1,σ,hs,h⟩

end Family

end Radiation.Cut

end RN


end

end NullPenrose.ShearedFit
