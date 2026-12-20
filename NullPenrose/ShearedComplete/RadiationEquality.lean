module

public import NullPenrose.ShearedComplete.RadiationMean
public import NullPenrose.ShearedComplete.RadiationArea
public import NullPenrose.ShearedComplete.D3Jacobi

/-!
# Equality on each complete charged generator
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


namespace Radiation

variable (A : Radiation) (S : Complete) (h : A.Regular) {θ : Voltage}
  (Z : Test θ) (ω : Angle) {s Q : ℝ}

def Aligned (s : ℝ) :=
  Turn.vec (Z.angle ω) (S.connection ω s) = (A.beam S h Z ω).ρ s • (A.beam S h Z ω).target s

/-- The full equality criteria on a generator. The mixed current uses both
tangential components, and the comparison Jacobi equation includes the
transmission part. -/
def Exact :=
  (A.beam S h Z ω).moment = 0 ∧ (A.beam S h Z ω).MatchedJacobi ∧
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0),
      A.Electrovac S h Z ω s ∧ A.Aligned S h Z ω s

lemma square_zero (hs : 0 < s) : A.square S h Z ω s = 0 ↔ A.Aligned S h Z ω s := by
  unfold square Aligned
  rw [div_eq_zero_iff,or_iff_left ((A.beam S h Z ω).ρ_pos hs.le).ne',sq_zero_iff,
    sub_eq_zero]


lemma slots (hl : S.Laws) (hc : S.Slow) (hw : A.Laws S Z Q) (hi : IntegrableOn (angular Z S ω) (Ioi 0)) (hg : A.gap S h Z ω = 0) :
    (A.beam S h Z ω).loss = 0 ∧ ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0),
      (A.beam S h Z ω).optical s = 0 ∧ (A.beam S h Z ω).dir s = 0 ∧
        A.excess S h Z ω s = 0 ∧ A.Aligned S h Z ω s := by
  let N := A.beam S h Z ω
  have hm : 0 ≤ᵐ[MeasureTheory.volume.restrict (Ioi 0)] A.remainder S h Z ω := by
    filter_upwards [N.domain_ae] with t ht using A.remainder_nonneg S h Z ω ht.1 (hw.cone ω t ht.1 ht.2)
  have hi := (A.radial S h Z ω hl hc hw hi).1
  have hn := integral_nonneg_of_ae hm
  have hq : 0 ≤ (A.beam S h Z ω).loss := N.loss_nonneg
  rw [gap] at hg
  refine ⟨by linarith,?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hm hi).mp (by linarith),N.domain_ae]
    with t ht hh
  have ho := N.optical_nonneg hh.1
  have hd := N.dir_nonneg hh.1
  have hs : 0 ≤ A.square S h Z ω t := div_nonneg (sq_nonnegative _) (N.ρ_pos hh.1.le).le
  have hm' := A.excess_nonneg S h Z ω (hw.cone ω t hh.1 hh.2) hh.1
  simp only [remainder,Pi.zero_apply] at ht
  rw [← A.square_zero S h Z ω hh.1]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


lemma exact_of_gap (hl : S.Laws) (hc : S.Slow) (hw : A.Laws S Z Q) (hi : IntegrableOn (angular Z S ω) (Ioi 0)) (hζ : (A.beam S h Z ω).ζ = 0)
    (hg : A.gap S h Z ω = 0) : A.Exact S h Z ω := by
  let N := A.beam S h Z ω
  obtain ⟨hm,ho⟩ := A.slots S h Z ω hl hc hw hi hg
  have hz := N.zeroFlux hζ (ho.mono (fun _ h => h.1)) (ho.mono (fun _ h => h.2.1))
  refine ⟨?_,N.matched_of_zeroFlux hz,?_⟩
  · exact NullPenrose.ShearedComplete.eq_zero_of_plus_minus hζ
      (Complex.normSq_eq_zero.mp ((div_eq_zero_iff.mp hm).resolve_right N.L_pos.ne'))
  filter_upwards [ho,N.domain_ae] with s hs hh
  have he : N.π₀ s = 0 := by rw [Beam.π₀,N.v_of_zeroFlux hζ hz hh.1.le,mul_zero]
  exact ⟨(A.excess_zero_iff S h Z ω (hw.cone ω s hh.1 hh.2) hh.1 he).mp hs.2.2.1,hs.2.2.2⟩

lemma gap_of_exact (hw : A.Laws S Z Q) (he : A.Exact S h Z ω) : A.gap S h Z ω = 0 := by
  obtain ⟨hm,hj,he⟩ := he
  let N := A.beam S h Z ω
  have hz := N.zeroFlux_of_matched hj
  have hζ : N.ζ = 0 := by
    rw [Beam.ζ,show N.moment = 0 from hm]
    apply Complex.ext <;> simp [plus]
  have hh : (A.beam S h Z ω).loss = 0 := by
    rw [Beam.loss,hm,show minus (0:M2) = 0 by apply Complex.ext <;> simp [minus]]
    simp
  rw [gap,hh,zero_add]
  apply integral_eq_zero_of_ae
  filter_upwards [he,N.domain_ae] with s hs hh
  obtain ⟨hr,ha⟩ := hs
  obtain ⟨hd,ho⟩ := N.losses_of_zeroFlux hζ hz hh.1 hh.2
  have hπ : N.π₀ s = 0 := by rw [Beam.π₀,N.v_of_zeroFlux hζ hz hh.1.le,mul_zero]
  have ht := (A.excess_zero_iff S h Z ω (hw.cone ω s hh.1 hh.2) hh.1 hπ).mpr hr
  simp only [remainder,(A.square_zero S h Z ω hh.1).mpr ha,ht,
    show (A.beam S h Z ω).dir s = 0 from hd,
    show (A.beam S h Z ω).optical s = 0 from ho,add_zero,Pi.zero_apply]

end Radiation

end RN


end

end NullPenrose.ShearedFit
