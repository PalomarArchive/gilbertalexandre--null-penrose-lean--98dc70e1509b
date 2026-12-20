module

public import NullPenrose.Characteristic.PrescribedReading

/-!
# Characteristic realization in a smooth Gaussian null metric

The physical segment has the specified initial area and transverse
expansion, including a marginal initial surface when prescribed.
Vanishing of null focusing and of the mixed energy implies vanishing
of the full null stress covector in every null tetrad.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine.Segment

variable (D : Segment)

def Marginal : Prop :=
  ∀ x ∈ S2, ∀ u v, (Tetrad.standard u v).Valid D.M (atH (0,x)) →
    D.M.K (atH (0,x)) u other u + D.M.K (atH (0,x)) v other v = 0

def NoFlux (ν : ℝ) : Prop :=
  ∀ z ∈ tube D.T, ∀ F : Tetrad, F.Valid D.M (atH z) →
    ∀ a : Event, Tan z.2 a → F.einstein D.M ν (atH z) ell a = 0

end Affine.Segment

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Prescription

variable {C : Chart} {ν : ℝ} (R : Prescription C ν)
  (hg : ContDiff ℝ 6 C.M.g) (ht : ContDiff ℝ 6 C.S.T)

def segment := C.segment hg ht R.admissible.initial
def observer : Sky (R.segment hg ht).geometry := C.sky hg ht R.admissible.initial

lemma energyCondition : (R.segment hg ht).geometry.EnergyCondition ν :=
  R.admissible.energy hg ht

lemma area : (R.segment hg ht).geometry.aC = C.S.aC :=
  C.sky_area hg ht R.admissible.initial

lemma expansion {z : Base} (hz : z ∈ tube C.S.T) {u v : Event}
    (h : (Tetrad.standard u v).Valid C.M (atH z)) :
    C.M.K (atH z) u other u + C.M.K (atH z) v other v = R.p z := by
  obtain ⟨a,b,F⟩ := NullPenrose.Uniformization.CK.frame_at hz.1
  rw [Affine.expansion_eq (C.valid hz F) h]
  exact (C.expansion_eq R.convergence hz F).trans (R.matchP hz)

theorem marginal (hp : ∀ x ∈ S2, R.p (0,x) = 0) : (R.segment hg ht).Marginal := by
  intro x hx u v h
  exact (R.expansion (z := (0,x)) ⟨hx,le_rfl,(C.S.hT x hx).le⟩ h).trans (hp x hx)

local notation "D" => C.data R.convergence

lemma stress_zero {z : Base} (hz : z ∈ tube C.S.T) (hj : (D).polar.j z = 0)
    (he : R.e z = 0) {T : Tetrad} (hv : T.Valid C.M (atH z)) {a : Event}
    (ha : Tan z.2 a) : T.einstein C.M ν (atH z) ell a = 0 := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hz.1
  have he' := (R.energy hz).trans he
  have hc : (D).Dominant ν := R.admissible.optical.dominant
  have hj' := (hc.cone z hz).2.2
  rw [he',mul_zero] at hj'
  have hJ := dotProduct_self_eq_zero.mp
    (le_antisymm hj' (NullPenrose.SphereCalculus.dot_self_nonneg' _))
  rw [(C.valid hz F).einstein_eq hv,Tetrad.einstein_standard]
  change C.stress ν z u v a = _
  rw [C.stress_eq R.convergence hz F ν ha,(D).stress_eq hz F ν ha,hj,he',hJ]
  simp

theorem noFlux (hj : ∀ ω, ∀ s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2)), C.S.j ω s = 0)
    (he : ∀ z ∈ tube C.S.T, R.e z = 0) : (R.segment hg ht).NoFlux ν := by
  rintro ⟨s,x⟩ hz T hv a ha
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  exact R.stress_zero hz ((C.S.polar_focus R.convergence (θ,φ) hz.2).trans
    (hj _ s hz.2)) (he _ hz) hv ha

end Prescription

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
