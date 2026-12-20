module

public import NullPenrose.Characteristic.QuasilinearCrossTrace
public import NullPenrose.Restart.CornerStereoLegs

/-!
# A gauge extension agreeing with the known development through the corner
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix
open Pulse.Development

variable {i j : Bool} {p : Spacetime}

def revise {E : Type} [AddCommGroup E] (A B : Bool → Spacetime → E)
    (i : Bool) (p : Spacetime) := A i p + (B i (short p) - A i (short p))

theorem revise_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Bool → Spacetime → E} (hA : ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ (B i)) :
    ContDiff ℝ ∞ (revise A B i) :=
  hA.add ((hB.comp short_smooth).sub (hA.comp short_smooth))

theorem revise_short {E : Type} [AddCommGroup E] (A B : Bool → Spacetime → E)
    (hp : p 0 = 0) : revise A B i p = B i p := by
  rw [revise,short_eq hp]
  abel

theorem revise_known {E : Type} [AddCommGroup E] {A B : Bool → Spacetime → E}
    (h : A i (short p) = B i (short p)) : revise A B i p = A i p := by
  rw [revise,h,sub_self,add_zero]

theorem revise_covector {A B : Bool → Spacetime → Spacetime} (h : p ∈ domain i j)
    (hl : A i p = Rechart.pullOne (Φ i j) (A j) p)
    (hs : B i (short p) = Rechart.pullOne (Φ i j) (B j) (short p))
    (ha : A i (short p) = Rechart.pullOne (Φ i j) (A j) (short p)) :
    revise A B i p = Rechart.pullOne (Φ i j) (revise A B j) p := by
  rw [revise,hl,hs,ha]
  simp only [Rechart.pullOne,short,retime_Φ,retime_jac h,revise,Φ_one,
    Matrix.mulVec_add,Matrix.mulVec_sub]

theorem revise_scalar {E : Type} [AddCommGroup E] {A B : Bool → Spacetime → E}
    (hl : A i p = A j (Φ i j p))
    (hs : B i (short p) = B j (Φ i j (short p)))
    (ha : A i (short p) = A j (Φ i j (short p))) :
    revise A B i p = revise A B j (Φ i j p) := by
  rw [revise,hl,hs,ha]
  simp only [short,retime_Φ,revise,Φ_one]

/-- Change the gauge traces on the new short leg by adding their difference
from the old traces, constantly in the other null direction. -/
def Sources.revise_short (S : Sources) (R : LegSources 0) : Sources where
  h := revise S.h R.h
  ψ := revise S.ψ R.ψ
  smooth_h i := revise_smooth (S.smooth_h i) (R.smooth_h i)
  smooth_ψ i := revise_smooth (S.smooth_ψ i) (R.smooth_ψ i)
  covariant i j _ h := revise_covector h (S.covariant i j _ h)
    (R.covariant i j _ (retime_domain h _ _) rfl)
    (S.covariant i j _ (retime_domain h _ _))
  invariant i j _ h := revise_scalar (S.invariant i j _ h)
    (R.invariant i j _ (retime_domain h _ _) rfl)
    (S.invariant i j _ (retime_domain h _ _))

theorem Sources.revised_trace (S : Sources) (R : LegSources 0) (hp : p 0 = 0) :
    ((S.revise_short R).data i).h p = R.h i p ∧
      ((S.revise_short R).data i).ψ p = R.ψ i p :=
  ⟨Stereo.revise_short _ _ hp,Stereo.revise_short _ _ hp⟩

theorem Sources.revised_known (S : Sources) (R : LegSources 0)
    (h : S.h i (short p) = R.h i (short p) ∧ S.ψ i (short p) = R.ψ i (short p)) :
    ((S.revise_short R).data i).h p = (S.data i).h p ∧
      ((S.revise_short R).data i).ψ p = (S.data i).ψ p :=
  ⟨revise_known h.1,revise_known h.2⟩

theorem Sources.revised_jets (S : Sources) (R : LegSources 0) (hp : p 1 ≤ 0)
    (hm : ∀ᶠ q in 𝓝 p, q 1 < 0 →
      S.h i (short q) = R.h i (short q) ∧ S.ψ i (short q) = R.ψ i (short q)) (n : ℕ) :
    iteratedFDeriv ℝ n ((S.revise_short R).data i).h p =
      iteratedFDeriv ℝ n (S.data i).h p ∧
    iteratedFDeriv ℝ n ((S.revise_short R).data i).ψ p =
      iteratedFDeriv ℝ n (S.data i).ψ p :=
  ⟨Crossing.jets_of_negative ((S.revise_short R).smooth_h i) (S.smooth_h i)
    (ContinuousLinearMap.proj 1) ![0,1,0,0] rfl hp
    (hm.mono fun q hq hv => (S.revised_known R (p := q) (hq hv)).1) n,
   Crossing.jets_of_negative ((S.revise_short R).smooth_ψ i) (S.smooth_ψ i)
    (ContinuousLinearMap.proj 1) ![0,1,0,0] rfl hp
    (hm.mono fun q hq hv => (S.revised_known R (p := q) (hq hv)).2) n⟩

end NullPenrose.Characteristic.Goursat.Chart.Stereo
