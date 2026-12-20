module

public import NullPenrose.ShearedComplete.D3Trace

/-!
# All-sky equality criteria on every smooth branch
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


namespace D3Smooth

variable (S : D3Smooth)

lemma regularField {E : Type*} [TopologicalSpace E] {F : Base → E}
    (h : ContinuousOn F (Ici 0 ×ˢ S2)) : S.layered.RegularField F :=
  fun ω s hs _ => (h (s,sky ω) ⟨hs.le,nVec_dot_self ω.1 ω.2⟩).mono
    (prod_mono Ioi_subset_Ici_self (Subset.refl _))

lemma on_generator (ω : Angle) {E : Type*} [TopologicalSpace E] {F : Base → E}
    (h : ContinuousOn F (Ici 0 ×ˢ S2)) :
    ContinuousOn (fun s => F (s,sky ω)) (Ioi 0) :=
  h.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hs => ⟨le_of_lt hs,nVec_dot_self _ _⟩)


theorem iff_all (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (hW : ContinuousOn S.W (Ici 0 ×ˢ S2))
    (hj : ContinuousOn (fun z : Angle × ℝ => (S.X z.1).j z.2) (univ ×ˢ Ioi 0))
    (he : ContinuousOn S.e (Ici 0 ×ˢ S2)) (hJ : ContinuousOn S.Jm (Ici 0 ×ˢ S2))
    (hD : ∀ ω i j, ContinuousOn (fun s => (S.X ω).Dm s i j) (Ioi 0)) :
    2*S.toComplete.energy = S.toComplete.area ↔
      ∃ Z : Test uncharged, S.toComplete.Matched Z 0 ∧ Z.a = S.toComplete.area ∧
        (∀ x ∈ S2, S.p x = 0) ∧ ∀ ω, (S.toComplete.beam Z ω).moment = 0 ∧
          (S.toComplete.beam Z ω).MatchedJacobi ∧ ∀ s, 0 < s →
            (S.X ω).j s = 0 ∧ S.e (s,sky ω) = 0 ∧
              S.toComplete.mixed ω s = 0 ∧ S.toComplete.Aligned Z ω s := by
  constructor
  · intro h
    obtain ⟨Z,hf,ha,hp₀,-⟩ := (S.iff_exact hl hp).mp h
    refine ⟨Z,hf,ha,hp₀,fun ω => ?_⟩
    have hω := S.layered.exact_all Z ω hl hp (S.regularField hW) (S.regularField he) hf h
    have hj' : ContinuousOn (S.X ω).j (Ioi 0) :=
      hj.comp (f := fun t => (ω,t)) (continuousOn_const.prodMk continuousOn_id)
        (fun _ ht => ⟨trivial,ht⟩)
    exact ⟨hω.1,hω.2.1,S.toComplete.exact_branch Z ω hω isOpen_Ioi (Subset.refl _)
      (on_generator ω hW) hj' (on_generator ω he) (on_generator ω hJ) (hD ω)⟩
  rintro ⟨Z,hf,ha,hp₀,hE⟩
  exact (S.iff_exact hl hp).mpr ⟨Z,hf,ha,hp₀,Eventually.of_forall fun ω =>
    ⟨(hE ω).1,(hE ω).2.1,(ae_restrict_mem measurableSet_Ioi).mono (hE ω).2.2⟩⟩

end D3Smooth


namespace Layered

variable (S : Layered) (ω : Angle)

/-- The one-sided equations are recovered everywhere on each open branch. -/
def interior := {s : ℝ | 0 < s ∧ s ∉ (S.X ω).cuts}

lemma interior_open : IsOpen (S.interior ω) :=
  isOpen_Ioi.inter (S.X ω).finite.isClosed.isOpen_compl

lemma Dm_cont (i j : Fin 2) :
    ContinuousOn (fun s => (S.X ω).Dm s i j) (S.interior ω) := by
  intro s hs
  obtain ⟨_,_,ha,hb,-⟩ := (S.X ω).second_off hs.1 hs.2
  exact (NonzeroImpactRay.hasDerivAt_ofPM ha hb i j).continuousAt.continuousWithinAt

lemma along {E : Type*} [TopologicalSpace E] {F : Base → E}
    (h : S.RegularField F) :
    ContinuousOn (fun s => F (s,sky ω)) (S.interior ω) := by
  intro s hs
  have hv : ContinuousWithinAt (fun r => (r,sky ω)) (S.interior ω) s :=
    continuousWithinAt_id.prodMk continuousWithinAt_const
  have hm : MapsTo (fun r => (r,sky ω)) (S.interior ω) (Ioi 0 ×ˢ S2) :=
    fun _ ht => ⟨ht.1,nVec_dot_self _ _⟩
  exact (h ω s hs.1 hs.2).comp (f := fun r => (r,sky ω)) hv hm


theorem iff_all (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (hW : S.RegularField S.W) (he : S.RegularField S.e)
    (hj : ∀ ω, ContinuousOn (S.X ω).j (S.interior ω))
    (hJ : ∀ ω, ContinuousOn (fun s => S.Jm (s,sky ω)) (S.interior ω))
    {Z : Test uncharged} {ζ : ℂ} (hf : S.toComplete.Matched Z ζ) :
    2*S.toComplete.energy = S.toComplete.area ↔
      Z.a = S.toComplete.area ∧ ζ = 0 ∧ (∀ x ∈ S2, S.p x = 0) ∧
        ∀ ω, (S.toComplete.beam Z ω).moment = 0 ∧
          (S.toComplete.beam Z ω).MatchedJacobi ∧ ∀ s ∈ S.interior ω,
            (S.X ω).j s = 0 ∧ S.e (s,sky ω) = 0 ∧
              S.toComplete.mixed ω s = 0 ∧ S.toComplete.Aligned Z ω s := by
  constructor
  · intro h
    obtain ⟨ha,hζ,hp₀,-⟩ := hf.gap_zero hl S.cancellation hp h
    subst ζ
    refine ⟨ha,rfl,hp₀,fun ω => ?_⟩
    have hω := S.exact_all Z ω hl hp hW he hf h
    exact ⟨hω.1,hω.2.1,S.toComplete.exact_branch Z ω hω (S.interior_open ω)
      (fun _ ht => ht.1) (S.along ω hW) (hj ω) (S.along ω he) (hJ ω) (S.Dm_cont ω)⟩
  rintro ⟨ha,hζ,hp₀,hE⟩
  refine (S.toComplete.iff_exact Z hf hl S.cancellation hp).mpr
    ⟨ha,hζ,hp₀,Eventually.of_forall fun ω => ⟨(hE ω).1,(hE ω).2.1,?_⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_off_finite (S.X ω).finite]
    with s hs hn using (hE ω).2.2 s ⟨hs,hn⟩

end Layered

end RN


end

end NullPenrose.ShearedFit
