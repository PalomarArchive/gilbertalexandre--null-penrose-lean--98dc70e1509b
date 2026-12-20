module

public import NullPenrose.ShearedComplete.MaxwellPressure
public import NullPenrose.ShearedComplete.MetricRest

/-!
# Reissner–Nordström traces in the original screen metric

The source-sky formulation keeps the affine level pressure and normal
connection supplied by the observer. A common Lorentz factor determines
their full angular dependence, including the drift term in the pressure.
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


namespace ScreenMetric

open RN.Maxwell

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    {ν : ℝ} (hc : S.Cross S.intrinsicGauss W e p ν)
    (D : RN.Maxwell.Field)

/-- All constrained data on every point of the original finite segment,
before changing affine levels or applying the Lorentz transformation. -/
def ChargedFields (W : Base → V3) (e p : Base → ℝ) (D : RN.Maxwell.Field) (ν : ℝ) (v : V3) (t : ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (S.T (nVec ω.1 ω.2)),
    let x := nVec ω.1 ω.2
    let f := cosh t + sinh t * (v ⬝ᵥ x)
    let u := S.aC / f
    let r := s + u
    let b := (sinh t / f) • tproj x v
    skyBlock S.q ω s = r^2 • (1 : M2) ∧
    S.B ω s = (1/r) • (1 : M2) ∧
    tproj x (W (s,x)) = (u/r) • b ∧
    p (s,x) = (-s + (u*s/r) * (b ⬝ᵥ b) - ν*(r^3-u^3) + (S.charge D / f^2)^2 * (1/u - 1/r))/r^2 ∧
    S.j ω s = 0 ∧ S.Jm W ω s = 0 ∧ e (s,x) = (S.charge D / (f*r)^2)^2 ∧
    D.t (s,x) = 0 ∧ D.p (s,x) = S.fluxMean D.p / (f*r)^2 ∧ D.b (s,x) = S.fluxMean D.b / (f*r)^2

variable (O : Observer)

lemma chargedFields_iff : S.ChargedFields W e p D ν O.v O.t ↔
    ∀ ω, ∀ s ∈ Icc 0 (S.T (nVec ω.1 ω.2)),
      let x := nVec ω.1 ω.2
      let u := S.aC / O.f x
      let r := s + u
      let f := O.f x
      skyBlock S.q ω s = r^2 • (1 : M2) ∧
      S.B ω s = (1/r) • (1 : M2) ∧
      tproj x (W (s,x)) = (u/r) • O.b x ∧
      p (s,x) = coulombTrace ν u (O.b x ⬝ᵥ O.b x) (S.charge D / O.f x ^ 2) s / r^2 ∧
      S.j ω s = 0 ∧ S.Jm W ω s = 0 ∧ e (s,x) = (S.charge D / (f*r)^2)^2 ∧
    D.t (s,x) = 0 ∧ D.p (s,x) = S.fluxMean D.p / (f*r)^2 ∧ D.b (s,x) = S.fluxMean D.b / (f*r)^2 := by
  unfold ChargedFields
  refine forall_congr' fun ω => forall_congr' fun s => forall_congr' fun _ => ?_
  have hf : O.f (nVec ω.1 ω.2) = cosh O.t + sinh O.t * (O.v ⬝ᵥ nVec ω.1 ω.2) :=
    Boost.fac_eq O.unit O.t (nVec_dot_self _ _)
  have hb : O.b (nVec ω.1 ω.2) = (sinh O.t / O.f (nVec ω.1 ω.2)) • tproj (nVec ω.1 ω.2) O.v :=
    rfl
  dsimp only
  rw [hb,hf]
  rfl

include hc in
theorem fields_of_RN (h : D.Rest (S.induced W e p hW he hp hd hp₀) O) :
    S.ChargedFields W e p D ν O.v O.t := by
  let P := S.induced W e p hW he hp hd hp₀
  apply (S.chargedFields_iff W e p D O).mpr
  intro ω s hs
  let x := nVec ω.1 ω.2
  have hx := nVec_dot_self ω.1 ω.2
  have hu : S.aC / O.f x = P.u x := by
    rw [← S.induced_area W e p hW he hp hd hp₀,← h.delay x hx,
      mul_div_cancel_left₀ _ (O.fpos _).ne']
  have hm : (E (P.X ω) s)ᵀ * E (P.X ω) s = skyBlock S.q ω s :=
    (S.realizes (S.convergence hd) ω hs).1
  have hb : block (axes ω) (P.B (s,x)) = S.B ω s :=
    S.polar_mixed (S.convergence hd) ω hs
  have hj : (P.X ω).j s = S.j ω s := (S.realizes (S.convergence hd) ω hs).2.1
  dsimp only
  rw [hu,← S.induced_charge W e p hW he hp hd hp₀ D,← S.induced_mean W e p hW he hp hd hp₀ D.p,
    ← S.induced_mean W e p hW he hp hd hp₀ D.b]
  refine ⟨?_,hb.symm.trans (h.saturation.shape ω hs), h.connection x hx _ hs,
    ?_,hj.symm.trans (h.saturation.density ω hs.1),?_,h.energy x hx _ hs,h.radiation x hx _ hs,
    h.electric x hx _ hs,h.magnetic x hx _ hs⟩
  · rw [← hm,h.saturation.coframe ω hs.1,Matrix.transpose_smul,Matrix.transpose_one,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,sq]
  · exact (S.intrinsic_pressure W e p hW he hp hd hp₀ ν hc ω hs).symm.trans
      (h.pressure_formula ν ω hs)
  · exact (S.induced_current W e p hW he hp hd hp₀ ω hs).symm.trans (h.saturation.current ω hs)


lemma charged_delay (h : S.ChargedFields W e p D ν O.v O.t) {x : V3} (hx : x ∈ S2) :
    S.R x - S.T x = S.aC / O.f x := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  let x := nVec θ φ
  have ht := S.hT x hx
  have hh := ((S.chargedFields_iff W e p D O).mp h (θ,φ) (S.T x) ⟨ht.le,le_rfl⟩).1
  have he : S.R x ^ 2 • (1 : M2) = (S.T x + S.aC / O.f x)^2 • (1 : M2) :=
    (S.graph (θ,φ)).symm.trans hh
  have he' := congrArg (fun M : M2 => M 0 0) he
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at he'
  have hR := (sq_eq_sq₀ (S.hR x hx).le
    (add_pos ht (div_pos S.aC_pos (O.fpos _))).le).mp he'
  rw [hR]
  abel

lemma charged_area (h : S.ChargedFields W e p D ν O.v O.t) (ω : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    S.volume (s,nVec ω.1 ω.2) = (s + S.aC / O.f (nVec ω.1 ω.2))^2 := by
  have he := ((S.chargedFields_iff W e p D O).mp h ω s hs).1
  apply (sq_eq_sq₀ (S.volume_pos _).le (sq_nonneg _)).mp
  rw [S.volume_sq ω hs,he]
  simp


theorem RN_of_fields (h : S.ChargedFields W e p D ν O.v O.t) :
    D.Rest (S.induced W e p hW he hp hd hp₀) O := by
  let P := S.induced W e p hW he hp hd hp₀
  have hu (x : V3) (hx : x ∈ S2) : P.u x = S.aC / O.f x := S.charged_delay W e p D O h hx
  have H := (S.chargedFields_iff W e p D O).mp h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    have hs : (0:ℝ) ∈ Icc 0 (S.T (nVec θ φ)) := ⟨le_rfl,(S.hT _ hx).le⟩
    have hq : P.q (0,nVec θ φ) = S.volume (0,nVec θ φ) :=
      ((S.coframe (S.convergence hd)).polar.q_eq (θ,φ) hs).trans
        (S.polar_radius (S.convergence hd) _ hs)
    rw [hq,S.charged_area W e p D O h (θ,φ) hs,zero_add,hu _ hx]
  · intro x hx
    rw [hu x hx,S.induced_area,mul_div_cancel₀ _ (O.fpos x).ne']
  · intro x hx
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    have h₀ := (H (θ,φ) 0 ⟨le_rfl,(S.hT _ hx).le⟩).2.2.2.1
    change p (0,nVec θ φ) = 0
    rw [h₀,coulombTrace_zero,zero_div]
  · intro x hx s hs
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    change tproj (nVec θ φ) (W (s,nVec θ φ)) =
      (P.u (nVec θ φ) / (s+P.u (nVec θ φ))) • O.b (nVec θ φ)
    rw [hu _ hx]
    exact (H (θ,φ) _ hs).2.2.1
  · intro x hx s hs
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    rw [show (S.induced W e p hW he hp hd hp₀).u _ = _ from hu _ hx,S.induced_charge]
    exact (H (θ,φ) _ hs).2.2.2.2.2.2.1
  · intro x hx s hs
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    exact (H (θ,φ) _ hs).2.2.2.2.2.2.2.1
  · intro x hx s hs
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    rw [show (S.induced W e p hW he hp hd hp₀).u _ = _ from hu _ hx,Field.Q,S.induced_mean]
    exact (H (θ,φ) _ hs).2.2.2.2.2.2.2.2.1
  · intro x hx s hs
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    rw [show (S.induced W e p hW he hp hd hp₀).u _ = _ from hu _ hx,Field.magneticCharge,S.induced_mean]
    exact (H (θ,φ) _ hs).2.2.2.2.2.2.2.2.2

include hW he hp hp₀ hc in
theorem charged_sheet_iff (hν : 0 ≤ ν)
    (hf : S.ClosedFields D)
    (hm : ∀ w : RN.Angle, ∀ t ∈ Icc 0 (S.T (RN.sky w)), S.remaining W e D w t) :
    let F := S.chargedAspect W p D ν
    SkyMomentum.energy F =
      √(‖SkyMomentum.dipole F‖^2 + ChargedPenrose.mCharged ν (S.charge D) S.aC ^ 2) ↔
      ChargedPenrose.ae ν (S.charge D) ≤ S.aC ∧
        ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ S.ChargedFields W e p D ν v t := by
  have hD := S.dominant_of_remaining W e D hm
  let A := S.induced W e p hW he hp hD hp₀
  have hA := S.induced_equations W e p hW he hp hD hp₀ D hf hm
  have hi := D.invariant_iff A hA hν
  dsimp only [A,RN.Maxwell.Gauge.threshold] at hi
  rw [S.induced_aspect W e p hW he hp hD hp₀ D ν hc,
    S.induced_area,S.induced_charge] at hi
  dsimp only
  rw [hi,and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨U,h⟩
    exact ⟨U.v,U.t,U.unit,S.fields_of_RN W e p hW he hp hD hp₀ hc D U h⟩
  · rintro ⟨v,t,hv,h⟩
    exact ⟨⟨v,t,hv⟩,S.RN_of_fields W e p hW he hp hD hp₀ D ⟨v,t,hv⟩ h⟩

end ScreenMetric

end

end NullPenrose.ShearedFit
