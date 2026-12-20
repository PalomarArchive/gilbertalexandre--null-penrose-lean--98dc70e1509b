module

public import NullPenrose.Characteristic.SachsPhysical
public import NullPenrose.Uniformization.SachsBondi

/-!
# Positivity of the total Sachs current and the complete charged sheet

The electromagnetic stress already has nonnegative future null row.
Consequently the residual energy assumption alone gives the total
dominant condition needed to deduce the luminosity system.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

open SachsGraph

variable {M : Sachs.Metric} {a r : ℝ} {x : Sph} {u v : V3}
  {X : Luminosity.Fields} {W U : EM.TwoForm}

lemma riemannian (H : M.Restriction X a) (hr : a < r) (x : Sph) :
    Riemannian x (Smooth.deviation X (r,pt x)) := by
  let s := Sobolev.scale Sachs.exponent
  have he := Smooth.deviation_eq X Sachs.exponent r x
  have hm : Sachs.RegularMetric X.g a := H.metric.symm ▸ H.regular.metric
  have hg := perturbation (hm.covariant hr Sachs.exponent)
  refine ⟨?_,?_,?_,?_⟩
  · rw [he]
    exact hg.normal _
  · rw [he]
    exact hg.symm _
  · intro u v F
    change (SkyFamily.metric X x r u ⬝ᵥ u) * (SkyFamily.metric X x r v ⬝ᵥ v) -
      (SkyFamily.metric X x r u ⬝ᵥ v)^2 = 1
    rw [SkyFamily.metric_eq X Sachs.exponent]
    exact hm.unit_area hr Sachs.exponent x u v F
  · intro u hu hn
    rw [show Rest.Affine.angular (pt x) _ = SachsGraph.metric X r (pt x) from rfl,
      ← form_eq H]
    exact (H.regular.cut hr x).positive u ((dotProduct_comm _ _).trans hu) hn

lemma current_tan (h : M.Regular a) (hr : a < r) (x : Sph) :
    Tan (pt x) (M.current r x) := by
  have ht : M.shift (Sachs.point r x) ⬝ᵥ pt x = 0 :=
    (dotProduct_comm _ _).trans (h.cut hr x).tangent
  have hv : M.transverseCurrent r x ⬝ᵥ pt x = 0 :=
    (dotProduct_comm _ _).trans (h.lift_tangent hr x _)
  simp only [Tan,Sachs.Metric.current,Sachs.Metric.n,Sachs.Metric.N,Sachs.ell,Sachs.angular,
    Prod.snd_add,Prod.smul_snd,add_dotProduct,smul_dotProduct,zero_dotProduct,ht,hv,smul_zero,add_zero]

lemma dominant_value {z : Event} (m : M.Valid z) {T : Tetrad} (h : T.Valid (freeze m) z)
    (hl : T.l = ell) (hn : T.n = M.n z) {w : Event} (hw : Tan z.2.2 w)
    (hc : ∀ b, future M z b → contracted M W T z b ≤ -M.g z w b) :
    M.g z w w ≤ 0 ∧ M.g z w (ell + M.n z) ≤ 0 := by
  let G := freeze m
  let f : Event → ℝ := fun b => -G.g z w b
  have hf : IsLinearMap ℝ f := by
    constructor
    · intro b c; simp [f,add_comm]
    · intro r b; simp [f]
  have hp : ∀ b, Gaussian.Affine.Future T G z b → 0 ≤ f b := by
    intro b hb
    have h₀ : future M z b := by
      refine ⟨(dotProduct_comm _ _).trans hb.1,?_,?_,?_⟩
      · rw [← hl,← freeze_eq m h.hl hb.1]
        exact hb.2.1
      · rw [← hn,← freeze_eq m h.hn hb.1]
        exact hb.2.2.1
      · rw [← freeze_eq m hb.1 hb.1]
        exact hb.2.2.2
    have h₁ : W.stress G T z T.l b = contracted M W T z b := by
      rw [EM.TwoForm.stress,contracted,show G = freeze m from rfl,freeze_eq m h.hl hb.1]
    have h₂ : f b = -M.g z w b := by rw [show f b = -(freeze m).g z w b from rfl,freeze_eq m hw hb.1]
    rw [h₂]
    exact (W.causal h hb).trans (h₁.trans_le (hc b h₀))
  obtain ⟨h₁,h₂,h₃⟩ := (h.cone_iff hf).mp hp
  dsimp only [f,G] at h₁ h₂ h₃
  constructor
  · rw [← freeze_eq m hw hw,← h.contract_pair w w,Tetrad.contract]
    linarith only [h₃]
  rw [← hl,← hn,M.g_add',← freeze_eq m hw h.hl,← freeze_eq m hw h.hn]
  linarith only [h₁,h₂]

variable {H : M.Restriction X a} (hp : Physical H W U)

include hp

lemma Physical.dominant : M.Dominant a := by
  have he (r : ℝ) (hr : a < r) (x : Sph) :
      M.g (Sachs.point r x) (M.current r x) (M.current r x) ≤ 0 ∧
      M.g (Sachs.point r x) (M.current r x) (ell + M.n (Sachs.point r x)) ≤ 0 := by
    obtain ⟨u,v,F,ho⟩ := oriented_dyad (riemannian H hr x)
    exact dominant_value (H.regular.cut hr x) (valid H hr F) rfl rfl
      (current_tan H.regular hr x) (hp.causal r hr x u v F ho)
  exact ⟨fun r hr x => (he r hr x).1,fun r hr x => (he r hr x).2⟩

variable {p : Ex} (he : Sachs.Metric.FiniteEnergy X p a)

include he

theorem Physical.solves : X.Solves p a := H.solves hp.dominant he

theorem Physical.complete (Y : Smooth.Orders X) (C : Cut)
    (d : SkyFamily.Differentiated X) (ha : ∀ x : Sph, a < C.radius (pt x)) :
    ∃ F : Observer → RN.Radiation,
      ∀ O, Verified (data C O Y (hp.solves he) d ha).toComplete (F O) (total C W U) :=
  hp.verified Y (hp.solves he) C d ha

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
