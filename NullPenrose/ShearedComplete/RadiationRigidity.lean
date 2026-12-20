module

public import NullPenrose.ShearedComplete.RadiationRealized
public import NullPenrose.ChargedPenrose

/-!
# Sharp complete charged bound and its equality criterion at every voltage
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

lemma area_pos {S : Complete} (hc : S.Cancellation) : 0 < S.area := by
  obtain ⟨hi,he⟩ := area_mean hc
  have hp : ∀ ω, 0 ≤ (S.X ω).ρ 0 := fun ω => ((S.X ω).ρ_pos le_rfl).le
  by_contra! hn
  have hz := le_antisymm hn (Real.sqrt_nonneg _)
  rw [hz,zero_pow (by norm_num)] at he
  obtain ⟨w,hw,_⟩ := sky_sequence ((integral_eq_zero_iff_of_nonneg hp hi).mp he) (0,0)
  exact ((S.X (w 0)).ρ_pos le_rfl).ne' (hw 0)

end Complete

namespace Radiation

variable (A : Radiation) (S : D3Smooth) {Q : ℝ} (h : A.Regular)

/-- Joint regularity for upgrading the a.e. rigidity identity. All the
conditions concern the original geometry and sources. -/
structure ContinuousData : Prop where
  connection : ContinuousOn S.W (Ici 0 ×ˢ S2)
  null : ∀ ω, ContinuousOn (S.X ω).j (Ioi 0)
  energy : ContinuousOn S.e (Ici 0 ×ˢ S2)
  mixed : ContinuousOn S.Jm (Ici 0 ×ˢ S2)
  first : ∀ ω i j, ContinuousOn (fun s => (S.X ω).Dm s i j) (Ioi 0)
  electric : ContinuousOn A.electric (Ici 0 ×ˢ S2)
  magnetic : ContinuousOn A.magnetic (Ici 0 ×ˢ S2)


theorem iff_exterior (θ : Voltage) (hl : S.toComplete.Laws)
    (hp : S.toComplete.InitialPressure) (hc : A.ContinuousData S)
    (hw : ∀ Z : Test θ, A.Laws S.toComplete Z Q) :
    2*S.toComplete.energy = (1-θ.val^2)*S.toComplete.area + 2*θ.val*Q ↔
      ∃ Z : Test θ, A.ExteriorData S.toComplete h Z := by
  constructor
  · intro he
    obtain ⟨Z,ζ,hf⟩ := A.fit S h θ
    obtain ⟨hζ,hm,_⟩ := hf.gap_zero hl S.layered.cancellation (hw Z) (cancellation Z S) hp he
    subst ζ
    have ht (ω) := A.exact_all S h Z ω hl hp (hw Z) (S.regularField hc.connection)
      (S.regularField hc.energy) (S.regularField hc.electric) hf he
    have hs (ω s) (hs : 0 < s) : A.AlignedState S.toComplete h Z ω s :=
      A.exact_branch S.toComplete h Z ω (ht ω) isOpen_Ioi (Subset.refl _)
        (D3Smooth.on_generator ω hc.connection) (hc.null ω)
        (D3Smooth.on_generator ω hc.energy) (D3Smooth.on_generator ω hc.mixed) (hc.first ω)
        (D3Smooth.on_generator ω hc.electric) (D3Smooth.on_generator ω hc.magnetic) _ hs
    exact ⟨Z,(A.realized_iff S.toComplete h Z hs).mpr
      (fun ω => ⟨(ht ω).1,(ht ω).2.1⟩),hm,hs⟩
  rintro ⟨Z,hZ⟩
  exact hZ.equality hl S.layered.cancellation (hw Z) (cancellation Z S)


open NullPenrose.ChargedPenrose

lemma flat_extremal (hQ : 0 ≤ Q) : NullPenrose.ChargedPenrose.ae 0 Q = Q := by
  simp [NullPenrose.ChargedPenrose.ae,show (1:ℝ)+1=2 by norm_num,Real.sqrt_sq hQ]

lemma optimized (hQ : 0 ≤ Q) {a : ℝ} (ha : 0 < a) :
    ∃ θ : Voltage, 2 * mCharged 0 Q a = (1-θ.val^2)*a + 2*θ.val*Q := by
  rw [mCharged,bStar,flat_extremal hQ,phiQ]
  rcases le_total Q a with ht|ht
  · refine ⟨⟨Q/a,div_nonneg hQ ha.le,div_le_one_of_le₀ ht ha.le⟩,?_⟩
    rw [max_eq_left ht]
    change _ = (1-(Q/a)^2)*a + 2*(Q/a)*Q
    field_simp
    ring
  refine ⟨⟨1,zero_le_one,le_rfl⟩,?_⟩
  rw [max_eq_right ht]
  have h₀ := ha.trans_le ht
  change _ = (1-(1:ℝ)^2)*a + 2*1*Q
  field_simp
  ring

include h in
theorem charged_bound (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (hQ : 0 ≤ Q) (hw : ∀ {θ : Voltage} (Z : Test θ), A.Laws S.toComplete Z Q) :
    mCharged 0 Q S.toComplete.area ≤ S.toComplete.energy := by
  obtain ⟨θ,hθ⟩ := optimized hQ (Complete.area_pos (S := S.toComplete) S.layered.cancellation)
  linarith [A.bound S h θ hl hp hw]


/-- The extremal case is included. In the reverse direction the area,
voltage, and scalar normalization all follow from the exterior rows,
the Maxwell initial charge, and the pointwise fields. -/
theorem charged_rigidity (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (hc : A.ContinuousData S) (hQ : 0 ≤ Q) (hq : A.InitialCharge S.toComplete Q)
    (hw : ∀ {θ : Voltage} (Z : Test θ), A.Laws S.toComplete Z Q) :
    S.toComplete.energy = mCharged 0 Q S.toComplete.area ↔
      ∃ (θ : Voltage) (Z : Test θ), A.ExteriorData S.toComplete h Z := by
  have ha := Complete.area_pos (S := S.toComplete) S.layered.cancellation
  obtain ⟨t,ht⟩ := optimized hQ ha
  constructor
  · intro he
    rw [← he] at ht
    exact ⟨t,(A.iff_exterior S h t hl hp hc hw).mp ht⟩
  rintro ⟨θ,Z,hz⟩
  have hm := hz.equality hl S.layered.cancellation (hw Z) (cancellation Z S)
  have hq' := hz.charge hc.electric hq
  have hu : Q ≤ S.toComplete.area := hq'.trans_le (mul_le_of_le_one_left ha.le θ.property.2)
  rw [mCharged,bStar,flat_extremal hQ,max_eq_left hu,phiQ,hq']
  rw [hq'] at hm
  field_simp
  linear_combination hm


include h in
theorem overcharged (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (hc : A.ContinuousData S) (hq : A.InitialCharge S.toComplete Q)
    (hw : ∀ {θ : Voltage} (Z : Test θ), A.Laws S.toComplete Z Q)
    (ho : S.toComplete.area < Q) :
    mCharged 0 Q S.toComplete.area < S.toComplete.energy := by
  have ha := Complete.area_pos (S := S.toComplete) S.layered.cancellation
  have hQ := ha.le.trans ho.le
  refine lt_of_le_of_ne (A.charged_bound S h hl hp hQ hw) ?_
  intro he
  obtain ⟨θ,Z,hz⟩ := (A.charged_rigidity S h hl hp hc hQ hq hw).mp he.symm
  exact ho.not_ge ((hz.charge hc.electric hq).trans_le
    (mul_le_of_le_one_left ha.le θ.property.2))

end Radiation

end RN


end

end NullPenrose.ShearedFit
