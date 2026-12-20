module

public import NullPenrose.ShearedComplete.D3Mean
public import NullPenrose.ShearedComplete.D3Jacobi

/-!
# Equality criteria for a complete characteristic datum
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


namespace Complete

variable (S : Complete) (Z : Test uncharged) (ω : Angle) {s : ℝ}

def Aligned (s : ℝ) :=
  Turn.vec (Z.angle ω) (S.connection ω s) = (S.beam Z ω).ρ s • (S.beam Z ω).target s

/-- The full equality criteria on a generator. The mixed current uses both
tangential components, and the comparison Jacobi equation includes the
transmission part. -/
def Exact :=
  (S.beam Z ω).moment = 0 ∧ (S.beam Z ω).MatchedJacobi ∧
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0),
      (S.X ω).j s = 0 ∧ S.e (s,sky ω) = 0 ∧ S.mixed ω s = 0 ∧ S.Aligned Z ω s

lemma square_zero (hs : 0 < s) : S.square Z ω s = 0 ↔ S.Aligned Z ω s := by
  unfold square Aligned
  rw [div_eq_zero_iff,or_iff_left ((S.beam Z ω).ρ_pos hs.le).ne',sq_zero_iff,
    sub_eq_zero]


lemma slots (hl : S.Laws) (hc : S.Cancellation) (hg : S.gap Z ω = 0) :
    (S.beam Z ω).loss = 0 ∧ ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0),
      (S.beam Z ω).optical s = 0 ∧ (S.beam Z ω).dir s = 0 ∧
        S.matter Z ω s = 0 ∧ S.Aligned Z ω s := by
  let N := S.beam Z ω
  have hm : 0 ≤ᵐ[MeasureTheory.volume.restrict (Ioi 0)] S.remainder Z ω := by
    filter_upwards [N.domain_ae] with t ht using S.remainder_nonneg Z ω hl ht.1 ht.2
  have hi := (S.radial Z ω hl hc.slow (hc.radial Z ω)).1
  have hn := integral_nonneg_of_ae hm
  have hq : 0 ≤ (S.beam Z ω).loss := N.loss_nonneg
  rw [gap] at hg
  refine ⟨by linarith,?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hm hi).mp (by linarith),N.domain_ae]
    with t ht hh
  have ho := N.optical_nonneg hh.1
  have hd := N.dir_nonneg hh.1
  have hw : 0 ≤ S.square Z ω t := div_nonneg (sq_nonnegative _) (N.ρ_pos hh.1.le).le
  have hm' := S.matter_nonneg Z ω hl hh.1 hh.2
  simp only [remainder,optical,Pi.zero_apply] at ht
  rw [← S.square_zero Z ω hh.1]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


lemma exact_of_gap (hl : S.Laws) (hc : S.Cancellation) (hζ : (S.beam Z ω).ζ = 0)
    (hg : S.gap Z ω = 0) : S.Exact Z ω := by
  let N := S.beam Z ω
  obtain ⟨hm,ho⟩ := S.slots Z ω hl hc hg
  have hz := N.zeroFlux hζ (ho.mono (fun _ h => h.1)) (ho.mono (fun _ h => h.2.1))
  refine ⟨?_,N.matched_of_zeroFlux hz,?_⟩
  · exact NullPenrose.ShearedComplete.eq_zero_of_plus_minus hζ
      (Complex.normSq_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right N.L_pos.ne'))
  filter_upwards [ho,N.domain_ae] with s hs h
  have he : N.π₀ s = 0 := by rw [Beam.π₀,N.v_of_zeroFlux hζ hz h.1.le,mul_zero]
  have hx := hs.2.2.1
  rw [matter,show (S.beam Z ω).π₀ s = 0 from he] at hx
  obtain ⟨hj,he',hJ⟩ := (S.cone_rotated hl ω (Z.angle ω) h.1 h.2).source_zero
    (N.Uvec s) (N.F_pos h.1) hx
  refine ⟨hj,he',sq_zero_iff.mp ?_,hs.2.2.2⟩
  rw [sq,← Turn.vec_norm (Z.angle ω),hJ]
  simp


lemma gap_of_exact (he : S.Exact Z ω) : S.gap Z ω = 0 := by
  obtain ⟨hm,hj,he⟩ := he
  let N := S.beam Z ω
  have hz := N.zeroFlux_of_matched hj
  have hζ : N.ζ = 0 := by
    rw [Beam.ζ,show N.moment = 0 from hm]
    apply Complex.ext <;> simp [plus]
  have hh : (S.beam Z ω).loss = 0 := by
    rw [Beam.loss,hm,show minus (0:M2) = 0 by apply Complex.ext <;> simp [minus]]
    simp
  rw [gap,hh,zero_add]
  apply integral_eq_zero_of_ae
  filter_upwards [he,N.domain_ae] with s hs h
  obtain ⟨hj,he',hmix,ha⟩ := hs
  obtain ⟨hd,ho⟩ := N.losses_of_zeroFlux hζ hz h.1 h.2
  have ht : S.matter Z ω s = 0 := by
    simp [matter,source,remaining,hj,he',hmix,Turn.vec,P]
  rw [remainder,(S.square_zero Z ω h.1).mpr ha,ht,optical]
  change 0 + (N.dir s + N.optical s) + 0 = _
  rw [hd,ho]
  simp


theorem iff_exact {ζ : ℂ} (hf : S.Matched Z ζ) (hl : S.Laws)
    (hc : S.Cancellation) (hp : S.InitialPressure) :
    2*S.energy = S.area ↔ Z.a = S.area ∧ ζ = 0 ∧ (∀ x ∈ S2, S.p x = 0) ∧
      ∀ᵐ ω ∂skyProb, S.Exact Z ω := by
  constructor
  · intro he
    obtain ⟨ha,hz,hm,hg⟩ := hf.gap_zero hl hc hp he
    exact ⟨ha,hz,hm,hg.mono (fun ω h => S.exact_of_gap Z ω hl hc ((hf.plus ω).trans hz) h)⟩
  · rintro ⟨ha,hz,hm,he⟩
    rw [← sub_eq_zero,(hf.squares hl hc).2.2,ha,hz]
    have hh : (∫ ω, S.lower ω + S.gap Z ω ∂skyProb) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with ω hω
      rw [lower,hm (sky ω) (nVec_dot_self _ _),mul_zero,S.gap_of_exact Z ω hω,zero_add]
      rfl
    simp [hh]

end Complete

end RN


end

end NullPenrose.ShearedFit
