module

public import NullPenrose.ShearedComplete.MaxwellDual

/-!
# Both Maxwell constraints transform by the same duality rotation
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

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Field

variable (D : Field) (S : Physical)
  (a b : ℝ)

lemma linear_current (v w : Screen.Base → V3) (s : ℝ) (x : V3) :
    current (fun z => a • v z + b • w z) s x =
      a • current v s x + b • current w s x := by
  simp only [current,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]

lemma current_smooth {v : Screen.Base → V3} (hv : ContDiff ℝ 2 v) (s : ℝ) :
    ContDiff ℝ 1 (current v s) :=
  ((Horizon.cross_smooth hv contDiff_snd).comp
    (contDiff_const (c := s) |>.prodMk contDiff_id)).of_le (by norm_num)

lemma linear_div {u v w : Screen.Base → V3}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (ω : Angle) {s : ℝ} (ht : s < S.T (sky ω))
    (he : ∀ p : Angle, s < S.T (sky p) → u (s,sky p) = a • v (s,sky p) + b • w (s,sky p)) :
    divZS (current u) s ω = a * divZS (current v) s ω + b * divZS (current w) s ω := by
  have hf := current_smooth hv s
  have hg := current_smooth hw s
  have h₀ : ContDiff ℝ 1 (a • current v s + b • current w s) :=
    (hf.const_smul a).add (hg.const_smul b)
  have he' : ∀ θ φ, s < S.T (nVec θ φ) →
      current u s (nVec θ φ) = (a • current v s + b • current w s) (nVec θ φ) := by
    intro θ φ h
    change current u s (sky (θ,φ)) = _
    rw [current,he (θ,φ) h]
    exact linear_current a b v w s (sky (θ,φ))
  change divS (current u s) ω.1 ω.2 = _
  rw [divS_cap (current_smooth hu s) h₀ S.time.continuous he' (θ := ω.1) (φ := ω.2) ht]
  have h₁ := hf.differentiable one_ne_zero (sky ω)
  have h₂ := hg.differentiable one_ne_zero (sky ω)
  simp only [divS,divZS,divD,← show sky ω = nVec ω.1 ω.2 from rfl,
    fderiv_add (h₁.const_smul a) (h₂.const_smul b),
    fderiv_const_smul h₁,fderiv_const_smul h₂,
    add_apply,smul_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

theorem rotate_equations {a b : ℝ} (hab : a^2 + b^2 = 1)
    (h : D.Equations S) : (D.rotate S a b).Equations S := by
  refine ⟨fun ω s hs ht => ?_,fun ω s hs ht => ?_,
    fun ω _ hs => D.rotate_dec S hab _ hs (h.dec _ _ hs)⟩
  · rw [linear_div S a b ((D.rotate S a b).smooth_star S) (D.smooth_star S) D.ht ω ht
      (fun p hp => D.rotate_star S a b p ⟨hs.le, by rw [S.graph]; exact hp.le⟩)]
    refine (((h.electric ω s hs ht).const_mul a).add
      ((h.magnetic ω s hs ht).const_mul b)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => by simp only [density,rotate,Pi.add_apply]; ring
  · rw [linear_div S a (-b) (D.rotate S a b).ht D.ht (D.smooth_star S) ω ht
      (fun p _ => by simp only [rotate,neg_smul,sub_eq_add_neg])]
    refine (((h.magnetic ω s hs ht).const_mul a).add
      ((h.electric ω s hs ht).const_mul (-b))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => by simp only [density,rotate,Pi.add_apply]; ring

theorem trace_linear {u v w : Screen.Base → V3} {p q r : Screen.Base → ℝ} {x : V3}
    (he : u (S.T x,x) = a • v (S.T x,x) + b • w (S.T x,x))
    (hr : r (S.T x,x) = a * p (S.T x,x) + b * q (S.T x,x)) :
    trace S r u x = a * trace S p v x + b * trace S q w x := by
  have hc : current u (S.T x) x = a • current v (S.T x) x + b • current w (S.T x) x := by
    rw [current,he]
    exact linear_current a b v w (S.T x) x
  simp only [trace,density,hr,hc,map_add,map_smul,smul_eq_mul]
  ring

theorem rotate_H {a b : ℝ} (hab : a^2+b^2=1) (ω : Angle) :
    (D.rotate S a b).H S (sky ω) = D.H S (sky ω) := by
  have hs : S.T (sky ω) ∈ Icc 0 (S.X ω).T :=
    ⟨(S.positive _ (nVec_dot_self _ _)).le,(S.graph ω).ge⟩
  have he : (D.rotate S a b).ge S (sky ω) = a * D.ge S (sky ω) + b * D.gm S (sky ω) :=
    trace_linear S a b (D.rotate_star S a b ω hs) rfl
  have hm : (D.rotate S a b).gm S (sky ω) = a * D.gm S (sky ω) + -b * D.ge S (sky ω) :=
    trace_linear S a (-b) (by simp only [rotate,neg_smul,sub_eq_add_neg])
      (by simp only [rotate,neg_mul,sub_eq_add_neg])
  rw [H,H,he,hm,neg_mul,← sub_eq_add_neg,pair_sq hab]

theorem initial_integrable {p : Screen.Base → ℝ} (hp : Continuous p) :
    Integrable (fun ω => density S p 0 (sky ω)) skyProb :=
  integrable_skyProb (((S.q_C2.continuous.mul hp).comp
    (continuous_const.prodMk continuous_nVec)).continuousOn)

theorem charge_linear {p q r : Screen.Base → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hr : ∀ z, r z = a * p z + b * q z) :
    (∫ ω, density S r 0 (sky ω) ∂skyProb) =
      a * (∫ ω, density S p 0 (sky ω) ∂skyProb) + b * (∫ ω, density S q 0 (sky ω) ∂skyProb) := by
  have he (x : V3) : density S r 0 x = a * density S p 0 x + b * density S q 0 x := by
    simp only [density,hr]
    ring
  simp only [he]
  rw [integral_add ((initial_integrable S hp).const_mul a)
      ((initial_integrable S hq).const_mul b),integral_const_mul,integral_const_mul]

theorem rotate_charge : (D.rotate S a b).Q S = a * D.Q S + b * D.magneticCharge S :=
  charge_linear S a b D.hp D.hb (fun _ => rfl)

theorem rotate_magnetic :
    (D.rotate S a b).magneticCharge S = a * D.magneticCharge S - b * D.Q S := by
  rw [sub_eq_add_neg,← neg_mul]
  exact charge_linear S a (-b) D.hb D.hp (fun z => by simp [rotate,sub_eq_add_neg])

def totalCharge := √(D.Q S ^ 2 + D.magneticCharge S ^ 2)

theorem total_nonneg : 0 ≤ D.totalCharge S := Real.sqrt_nonneg _

/-- A single global duality angle makes the measured flux real and
nonnegative, without changing the graph energy even pointwise. -/
theorem orient (h : D.Equations S) :
    ∃ F : Field, F.Equations S ∧ F.Q S = D.totalCharge S ∧ F.magneticCharge S = 0 ∧
      (∀ ω, F.H S (sky ω) = D.H S (sky ω)) ∧
      ∃ a b : ℝ, a^2+b^2=1 ∧ F = D.rotate S a b := by
  have he : D.totalCharge S ^ 2 = D.Q S ^ 2 + D.magneticCharge S ^ 2 :=
    Real.sq_sqrt (by positivity)
  suffices ∃ a b : ℝ, a^2+b^2=1 ∧ a * D.Q S + b * D.magneticCharge S = D.totalCharge S ∧
      a * D.magneticCharge S - b * D.Q S = 0 by
    obtain ⟨a,b,hab,hq,hm⟩ := this
    exact ⟨D.rotate S a b,D.rotate_equations S hab h,(D.rotate_charge S a b).trans hq,
      (D.rotate_magnetic S a b).trans hm,D.rotate_H S hab,a,b,hab,rfl⟩
  by_cases hz : D.totalCharge S = 0
  · have hq : D.Q S = 0 := by nlinarith [sq_nonneg (D.magneticCharge S)]
    have hm : D.magneticCharge S = 0 := by nlinarith
    exact ⟨1,0,by norm_num,by simp [hq,hz],by simp [hm]⟩
  · refine ⟨D.Q S / D.totalCharge S,D.magneticCharge S / D.totalCharge S,?_,?_,?_⟩
    · field_simp
      exact he.symm
    · field_simp
      nlinarith
    · ring

end Field

end Maxwell

end RN


end

end NullPenrose.ShearedFit
