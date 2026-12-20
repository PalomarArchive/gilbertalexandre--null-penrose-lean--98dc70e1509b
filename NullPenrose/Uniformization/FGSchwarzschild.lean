module

public import NullPenrose.Uniformization.FGRadialLimit

/-!
# Schwarzschild–AdS rigidity of the limiting physical fields

All limits below are taken in one fixed sky. The finite radius uses
the area density, the metric uses the coframe Gram matrix and the
pressure uses the integrated cross equation. Every compact time occurs
on the finite physical branches eventually. Conversely, convergence
to the radial fields forces a common sheet to be radial.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


/-- The full Schwarzschild–AdS constrained fields, in normalized affine
coordinates along the entire limiting sheet. -/
structure SchwarzschildLimit (S : ℕ → Physical) (a ν : ℝ) : Prop where
  times : ∀ x, Tendsto (fun n => time (S n) x) atTop atTop
  radius : ∀ x s, 0 ≤ s → Tendsto (fun n => ray (S n) x s) atTop (𝓝 (s+a))
  metric : ∀ w s, 0 ≤ s →
    Tendsto (fun n => (E ((S n).X w) s)ᵀ * E ((S n).X w) s)
      atTop (𝓝 ((s+a)^2 • (1:M2)))
  optical : ∀ w s, 0 ≤ s → Tendsto (fun n => expansion ((S n).X w) s)
    atTop (𝓝 ((s+a)⁻¹ • (1:M2)))
  theta : ∀ w s, 0 ≤ s → Tendsto (fun n => Matrix.trace (expansion ((S n).X w) s))
    atTop (𝓝 (2/(s+a)))
  pressure : ∀ (w : ℝ × ℝ) s, 0 ≤ s → Tendsto (fun n => (S n).fitted.levelP ν s w.1 w.2)
    atTop (𝓝 (-(1 - 2*mν ν a/(s+a) + ν*(s+a)^2)/(s+a)))
  torsion : ∀ x s, 0 ≤ s → Tendsto (fun n => connection (S n) x s) atTop (𝓝 0)
  focusing : ∀ w s, 0 ≤ s → Tendsto (fun n => ((S n).X w).j s) atTop (𝓝 0)
  current : ∀ w s, 0 ≤ s → Tendsto (fun n => components (S n).Jm w s) atTop (𝓝 0)
  energy : ∀ x s, 0 ≤ s → Tendsto (fun n => matter (S n) x s) atTop (𝓝 0)

variable {S : ℕ → Physical} {C : Clock S} {G : Gauge C} {a ν : ℝ}

namespace Gauge.Radial
variable (h : G.Radial a)
include h

theorem schwarzschild (ha : 0 < a)
    (hcap : ∀ x, Tendsto (fun n => time (S n) x + intercept (S n) x) atTop atTop)
    (ν : ℝ) : SchwarzschildLimit S a ν := by
  have ht (x : Sph) := h.affine.time_limit x (hcap x)
  have hr (s : ℝ) (x : Sph) :
      Tendsto (fun n => s + C.jac n x*a) atTop (𝓝 (s+a)) := by
    simpa using ((C.measure_limit x).mul_const a).const_add s
  refine ⟨ht,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x s hs
    refine (hr s x).congr' ?_
    filter_upwards [(ht x).eventually (eventually_ge_atTop s)] with n hn
    exact (h.affine.ray_affine n x ⟨hs,hn⟩).symm
  · intro w s hs
    simp only [h.affine.metric _ w hs]
    exact ((hr s (skyPt w)).pow 2).smul_const _
  · intro w s hs
    simp only [h.affine.shape _ w hs]
    exact ((hr s (skyPt w)).inv₀ (by positivity)).smul_const _
  · intro w s hs
    have he (n : ℕ) : Matrix.trace (expansion ((S n).X w) s) =
        2 / (s + C.jac n (skyPt w) * a) := by
      simp [h.affine.shape n w hs,Matrix.trace]
      ring
    simp only [he]
    exact tendsto_const_nhds.div (hr s (skyPt w)) (by positivity)
  · exact fun w _ hs => h.pressure_limit ha ν w (ht (skyPt w)) hs
  · intro x s hs
    simpa only [h.torsion,smul_zero] using G.connection_limit h.affine ha x (ht x) hs
  · intro w s hs
    exact tendsto_const_nhds.congr fun n => ((h.affine.saturated n).density w hs).symm
  · intro w s hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(ht (skyPt w)).eventually (eventually_ge_atTop s)] with n hn
    rw [time_eq (S n) (pt_skyPt w).symm] at hn
    exact ((h.affine.saturated n).current w ⟨hs,hn⟩).symm
  · intro x s hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(ht x).eventually (eventually_ge_atTop s)] with n hn
    exact (h.matter_zero n x ⟨hs,hn⟩).symm

end Gauge.Radial

namespace SchwarzschildLimit
variable (h : SchwarzschildLimit S a ν)

lemma delay_mono (P : Physical) (x : Sph) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ time P x) : ray P x s - s ≤ ray P x t - t := by
  obtain ⟨w,hw⟩ := represents x
  rw [ray_eq P hw ⟨hs,hst.trans ht⟩,ray_eq P hw ⟨hs.trans hst,ht⟩]
  rw [time_eq P hw] at ht
  exact monotone_excess (P.X w) ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst

include h

lemma delay_limit (x : Sph) {t : ℕ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (ht : ∀ᶠ n in atTop, t n ∈ Icc 0 b) :
    Tendsto (fun n => ray (S n) x (t n) - t n) atTop (𝓝 a) := by
  have h₀ : Tendsto (fun n => ray (S n) x 0 - 0) atTop (𝓝 a) := by
    simpa using h.radius x _ le_rfl
  have h₁ : Tendsto (fun n => ray (S n) x b - b) atTop (𝓝 a) := by
    simpa using (h.radius x b hb).sub_const b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁
  · filter_upwards [ht,(h.times x).eventually (eventually_ge_atTop b)] with n hn hT
    exact delay_mono _ _ le_rfl hn.1 (hn.2.trans hT)
  · filter_upwards [ht,(h.times x).eventually (eventually_ge_atTop b)] with n hn hT
    exact delay_mono _ _ hn.1 hn.2 hT

lemma sampled (C : Clock S) (x : Sph) (ht : Tendsto (fun n => C.stop n x) atTop atTop)
    {t : ℝ} (hs : 0 ≤ t) : Tendsto (fun n => C.scale n x * t) atTop (𝓝 (C.v x t - a)) := by
  have hr : Tendsto (fun n => ray (S n) x (C.scale n x * t)) atTop (𝓝 (C.v x t)) :=
    C.sampled_limit tendsto_id ht hs
  let b := |C.v x t| + 1
  have hb : 0 ≤ b := by unfold b; positivity
  have ht' : ∀ᶠ n in atTop, C.scale n x*t ∈ Icc 0 b := by
    have hu : C.v x t < b := (le_abs_self _).trans_lt (lt_add_one _)
    filter_upwards [ht.eventually (eventually_ge_atTop t),hr.eventually (ge_mem_nhds hu)]
      with n hn hR
    have hw := (ray_trapped (S n) x (C.at_time n x ⟨hs,hn⟩)).1
    exact ⟨mul_nonneg (C.expanding _ _).le hs,by linarith [initial_pos (S n) x]⟩
  simpa only [sub_sub_cancel] using hr.sub (h.delay_limit x hb ht')

theorem affine (C : Clock S)
    (hcap : ∀ x, Tendsto (fun n => time (S n) x + intercept (S n) x) atTop atTop) :
    C.Affine a := by
  intro x
  have ht := C.stop_limit (hcap x)
  have hsc : Tendsto (fun n => C.scale n x) atTop (𝓝 (C.v x 1 - a)) := by
    simpa using h.sampled C x ht zero_le_one
  have he (s : ℝ) (hs : 0 ≤ s) : C.v x s = a + (C.v x 1 - a)*s := by
    have hm := tendsto_nhds_unique (h.sampled C x ht hs) (hsc.mul_const s)
    linarith
  have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul (C.v x 1 - a)).const_add a).hasDerivWithinAt
    (s := Ici 0)).congr he (he _ le_rfl)
  have hv := ((C.normalized x).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hd.derivWithin (uniqueDiffWithinAt_Ici 0))
  simp only [mul_one] at hv
  intro s hs
  rw [he s hs,← hv,one_mul]

theorem radial (ha : 0 < a) (G : Gauge C)
    (hcap : ∀ x, Tendsto (fun n => time (S n) x + intercept (S n) x) atTop atTop) :
    G.Radial a := by
  have hv := h.affine C hcap
  refine ⟨hv,?_,?_,?_⟩
  · intro x
    obtain ⟨w,hw⟩ := represents x
    have hp : Tendsto (fun n => (S n).p (pt x)) atTop (𝓝 0) := by
      have hh := h.pressure w _ le_rfl
      simp only [FittedMomentumCone.levelP_zero,zero_add] at hh
      have hz : -(1 - 2*mν ν a/a + ν*a^2)/a = 0 := by
        unfold mν
        field_simp
        ring
      rw [hz] at hh
      rw [← hw]
      exact hh
    exact tendsto_nhds_unique (G.pressure_limit hv x) hp
  · exact fun x => tendsto_nhds_unique (G.initial_limit hv x) (h.torsion x _ le_rfl)
  · exact fun x s hs => tendsto_nhds_unique (G.matter_limit hv x (h.times x) hs) (h.energy x s hs)

end SchwarzschildLimit

namespace Exhaustion

variable {A : Data} {B : A.Atlas} {O : Observer} (D : Exhaustion B a)

include D in
/-- A single exhaustion suffices for the invariant boundary inequality. -/
theorem penrose (hn : A.IsNull) :
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ≤ A.boundaryEnergy := by
  apply le_of_tendsto_of_tendsto (((D.dipole_limit hn).norm.pow 2).add_const _).sqrt
    (D.energy_limit hn)
  refine Eventually.of_forall fun n => ?_
  have hh := (D.sheet n).thm_invariant A.nu_pos.le
  rwa [D.area n] at hh

theorem schwarzschild_iff (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O)
    {C : Clock (D.boosted O)} (G : Gauge C) :
    A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ↔
      SchwarzschildLimit (D.boosted O) a A.nu := by
  rw [D.equality_iff hn ha ho G]
  exact ⟨fun h => h.schwarzschild ha (D.cap_limit O) A.nu,
    fun h => h.radial ha G (D.cap_limit O)⟩

/-- AdS limiting charges, invariant inequality and two-way rigidity on
a common physical sheet. The frame is fixed by the limiting charge. -/
theorem boundary (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O)
    {C : Clock (D.boosted O)} (G : Gauge C) :
    (∀ τ, (∀ᶠ z in 𝓝[>] (0:ℝ), Integrable (B.density τ z) skyMeasure ∧
        Integrable (fun x => B.density τ z x • (x : Fit.E3)) skyMeasure) ∧
      Tendsto (B.energy τ) (𝓝[>] 0) (𝓝 A.boundaryEnergy) ∧
      Tendsto (B.dipole τ) (𝓝[>] 0) (𝓝 A.boundaryDipole)) ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ≤ A.boundaryEnergy ∧
    (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ↔
      SchwarzschildLimit (D.boosted O) a A.nu) := by
  have hν := A.nu_pos
  have hm : 0 < mν A.nu a := by unfold mν; positivity
  have hp := D.penrose hn
  exact ⟨fun τ => ⟨(B.integrable_density hn).mono fun _ h => h τ,B.boundary_charge hn τ⟩,
    (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_pos hm))).trans_le hp,
    hp,D.schwarzschild_iff hn ha ho G⟩

end Exhaustion

end Rest

end NullPenrose.Uniformization.FG
end
