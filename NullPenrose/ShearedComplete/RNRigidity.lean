module

public import NullPenrose.ShearedComplete.RNRayEquality
public import NullPenrose.ShearedComplete.PhysicalRigidity

/-!
# Rigidity of the charged flat price, including extremal voltage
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


open NullPenrose.ShearedComplete (eqOn_skyDomain_of_ae exists_skyDomain_nVec fderiv_frame_zero)

lemma sky_zero {f : V3 → ℝ} (hc : Continuous f)
    (hz : ∀ᵐ ω ∂skyProb, f (sky ω) = 0) {x : V3} (hx : x ∈ S2) :
    f x = 0 := by
  obtain ⟨ω,hω,rfl⟩ := exists_skyDomain_nVec hx
  exact eqOn_skyDomain_of_ae (hc.comp continuous_nVec).continuousOn hz ω hω

variable {θ : Voltage} {S : Physical} {A : Current} {Q : ℝ}
  {Z : Test θ} {ζ : ℂ}

def AtEquality (Z : Test θ) (S : Physical) (A : Current) : Prop :=
  ∀ᵐ ω ∂skyProb, (Z.beam S A le_rfl ω).ζ = 0 ∧ Z.gap S A le_rfl ω = 0

namespace AtEquality

variable (h : AtEquality Z S A) (hl : A.Laws S 0 Z Q)

include h hl

lemma b_eq_zero {x : V3} (hx : x ∈ S2) : Z.b x = 0 := by
  apply dotProduct_self_eq_zero.mp
  refine sky_zero Z.smooth_y.continuous ?_ hx
  filter_upwards [h] with ω hh
  have ho := Z.gap_zero_flux S A le_rfl ω hl hh.2 hh.1
  have hd : Z.d ω = 0 := (Z.beam S A le_rfl ω).zero_impact (Z.beam_appended S A le_rfl ω) ho
  rw [← Z.d_sq,hd]
  norm_num

lemma H_eq_zero (ω : Angle) : Z.H ω = 0 := by
  have ht (x : V3) (hx : x ⬝ᵥ x = 1) := h.b_eq_zero hl hx
  obtain ⟨h₀,h₁⟩ := fderiv_frame_zero ht (Z.hb.differentiable (by norm_num)) ω.1 ω.2
  have hz : Hframe Z.b ω.1 ω.2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hframe,h₀,h₁]
  simp [Test.H,Hadapt,hz]

lemma initial_ae :
    ∀ᵐ ω ∂skyProb, (S.X ω).u = Z.a ∧ (S.X ω).r 0 = Z.a := by
  filter_upwards [h] with ω hh
  let N := Z.beam S A le_rfl ω
  have ho := Z.gap_zero_flux S A le_rfl ω hl hh.2 hh.1
  have hb : N.u = Z.a := N.intercept_of_flat_H (Z.beam_appended S A le_rfl ω) ho hh.1 (h.H_eq_zero hl ω)
  have hu : N.u = (S.X ω).u + 0 := (motion S 0 le_rfl ω).u
  have hr : N.X.r 0 = (S.X ω).r (0+0) := by
    change (Turn.ray (Z.angle ω) (motion S 0 le_rfl ω).X).r 0 = _
    rw [Turn.ray_r]
    exact (motion S 0 le_rfl ω).trace _ le_rfl
  rw [add_zero] at hu hr
  rw [← hu,← hr,N.affine_radius (Z.beam_appended S A le_rfl ω) ho le_rfl,zero_add,hb]
  exact ⟨rfl,rfl⟩


lemma area : S.aC = Z.a := by
  have he : S.aC^2 = Z.a^2 := by
    rw [← (meanArea S).2]
    exact (integral_congr_ae ((h.initial_ae hl).mono
      (fun _ hh => congrArg (fun t : ℝ => t^2) hh.2))).trans (HasMean.const _).2
  exact (sq_eq_sq₀ S.aC_pos.le Z.ha.le).mp he

lemma intercept (ω : Angle) : (S.X ω).u = S.aC := by
  rw [S.radius,h.area hl]
  apply sub_eq_zero.mp
  refine sky_zero (S.delay.continuous.sub (continuous_const (y := Z.a))) ?_
    (nVec_dot_self _ _)
  filter_upwards [h.initial_ae hl] with η he
  exact sub_eq_zero.mpr ((S.radius η).symm.trans he.1)

lemma initial (ω : Angle) : (S.X ω).r 0 = S.aC := by
  rw [h.area hl]
  apply (sq_eq_sq₀ ((S.X ω).r_pos le_rfl).le Z.ha.le).mp
  have hq (η : Angle) : S.q (0,sky η) = (S.X η).r 0 ^ 2 :=
    S.q_eq η ⟨le_rfl,(S.X η).hT.le⟩
  rw [← hq]
  apply sub_eq_zero.mp
  have hc : Continuous (fun x => S.q (0,x) - Z.a^2) :=
    (S.q_C2.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  refine sky_zero hc ?_ (nVec_dot_self _ _)
  filter_upwards [h.initial_ae hl] with η he
  exact sub_eq_zero.mpr ((hq η).trans (congrArg (fun t : ℝ => t^2) he.2))

lemma saturation (ω : Angle) : (S.X ω).r 0 = (S.X ω).u :=
  (h.initial hl ω).trans (h.intercept hl ω).symm

lemma coframe (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    E (S.X ω) s = (s+S.aC) • (1:M2) := by
  rw [E,Optical.conformal (h.saturation hl ω) hs,Optical.anticonformal (h.saturation hl ω) hs,
    h.intercept hl ω]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma focusing (ω : Angle) {s : ℝ} (hs : 0 ≤ s) : (S.X ω).j s = 0 :=
  Optical.density (h.saturation hl ω) hs

end AtEquality


lemma Fitted.atEquality (hf : Fitted S A le_rfl Z ζ) (hl : A.Laws S 0 Z Q)
    (he : (1-θ.val^2)*S.aC + 2*θ.val*Q =
      (∫ ω, (S.X ω).u ∂skyProb) +
        ∫ ω, (∫ s in Ioi (0:ℝ), A.price S 0 ω s) ∂skyProb) :
    ζ = 0 ∧ AtEquality Z S A := by
  obtain ⟨hz,hg⟩ := hf.gap_zero (.inl rfl) hl (by simpa using he)
  exact ⟨hz,hg.mono (fun ω hh => ⟨(hf.plus ω).trans hz,hh⟩)⟩

/-- The fitted solution in the equality case is the zero impact field at
the area radius, even at extremal voltage. -/
theorem flatprice_eq_data (hl : ∀ Z : Test θ, A.Laws S 0 Z Q)
    (he : (1-θ.val^2)*S.aC + 2*θ.val*Q =
      (∫ ω, (S.X ω).u ∂skyProb) +
        ∫ ω, (∫ s in Ioi (0:ℝ), A.price S 0 ω s) ∂skyProb) :
    ∃ Z : Test θ, Fitted S A le_rfl Z 0 ∧ AtEquality Z S A ∧
      Z.a = S.aC ∧ ∀ x ∈ S2, Z.b x = 0 := by
  obtain ⟨Z,ζ,hf⟩ := fit (θ := θ) S A le_rfl (.inl rfl)
  obtain ⟨rfl,h⟩ := hf.atEquality (hl Z) he
  exact ⟨Z,hf,h,(h.area (hl Z)).symm,fun _ hx => h.b_eq_zero (hl Z) hx⟩

theorem flatprice_eq (hl : ∀ Z : Test θ, A.Laws S 0 Z Q)
    (he : (1-θ.val^2)*S.aC + 2*θ.val*Q =
      (∫ ω, (S.X ω).u ∂skyProb) +
        ∫ ω, (∫ s in Ioi (0:ℝ), A.price S 0 ω s) ∂skyProb) :
    ∀ ω, (S.X ω).u = S.aC ∧ (S.X ω).r 0 = S.aC := by
  obtain ⟨Z,_,h,_⟩ := flatprice_eq_data hl he
  exact fun ω => ⟨h.intercept (hl Z) ω,h.initial (hl Z) ω⟩

end RN


end

end NullPenrose.ShearedFit
