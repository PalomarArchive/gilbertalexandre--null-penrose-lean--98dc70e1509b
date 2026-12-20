module

public import NullPenrose.ShearedComplete.D3SkyMoment

/-!
# Explicit Green representation of the coupled sky homotopy

The mean shift, the Green inverse and the fixed point criterion are
identified with angular quadratures. A fixed point in the space of
continuous fields automatically solves the classical matching equations.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

open AngularRegularity

variable (S : SkyInput) (t : ℝ) {z : State}

def invL (z : State) (x : Sph) := 1 / Schwarzschild.Lker z.1 ‖z.2 x‖

def shiftPair (z : State) (q : Sph → ℝ × ℝ) :=
  (∫ x, invL z x ∂skyMeasure)⁻¹ • ∫ x, q x ∂skyMeasure

def centered (z : State) (q : Sph → ℝ × ℝ) (x : Sph) :=
  (2:ℝ) • (invL z x • shiftPair z q - q x)

def acquire (f : Sph → ℝ) (x : Sph) :=
  ∫ y, f y • gK x y ∂skyMeasure

theorem sky_avg (f : SF) : avg f = ∫ x, f x ∂skyMeasure :=
  (integral_skyMeasure f.continuous.aestronglyMeasurable).symm

theorem scale_avg (hz : z ∈ admissible uncharged) :
    avg (intercept z) = ∫ x, Schwarzschild.intercept z.1 ‖z.2 x‖ ∂skyMeasure := by
  rw [sky_avg]
  simp_rw [intercept_eq hz]

theorem length_avg (hz : z ∈ admissible uncharged) :
    avg (invLength z) = ∫ x, invL z x ∂skyMeasure := by
  rw [sky_avg]
  simp_rw [inverse_eq hz]
  rfl

theorem mean_shift (hz : z ∈ admissible uncharged) :
    shiftPair z (response S.u S.atlas.perturbation t z) =
      ((shift S t z).re,(shift S t z).im) := by
  have hr := (realPart S t z).continuous.integrable_of_hasCompactSupport (μ := skyMeasure)
    (HasCompactSupport.of_compactSpace _)
  have hi := (imagPart S t z).continuous.integrable_of_hasCompactSupport (μ := skyMeasure)
    (HasCompactSupport.of_compactSpace _)
  unfold shiftPair
  rw [← length_avg hz]
  simp_rw [S.response_eq t hz]
  rw [integral_pair hr hi,← sky_avg,← sky_avg]
  simp [shift,offset,div_eq_inv_mul]

theorem centered_eq (hz : z ∈ admissible uncharged) (x : Sph) :
    centered z (response S.u S.atlas.perturbation t z) x =
      ((source S t z).1 x,(source S t z).2 x) := by
  rw [centered,S.mean_shift t hz,S.response_eq t hz x]
  simp [source,balance,invL,inverse_eq hz,shift,mul_comm]

theorem continuous_response (hz : z ∈ admissible uncharged) :
    Continuous (response S.u S.atlas.perturbation t z) := by
  rw [funext (S.response_eq t hz)]
  exact (realPart S t z).continuous.prodMk (imagPart S t z).continuous

theorem continuous_invL (hz : z ∈ admissible uncharged) : Continuous (invL z) := by
  rw [show invL z = invLength z from (funext (inverse_eq hz)).symm]
  exact (invLength z).continuous

theorem continuous_intercept (hz : z ∈ admissible uncharged) :
    Continuous (fun x => Schwarzschild.intercept z.1 ‖z.2 x‖) := by
  rw [← funext (intercept_eq hz)]
  exact (intercept z).continuous

theorem positive_length (hz : z ∈ admissible uncharged) :
    0 < ∫ x, invL z x ∂skyMeasure := (length_avg hz) ▸ avg_pos hz

theorem hom_apply (hz : z ∈ admissible uncharged) :
    let g := centered z (response S.u S.atlas.perturbation t z)
    let G := fun i : (ℝ × ℝ → ℝ) => acquire (i ∘ g)
    (hom S t z).1 = z.1 - (∫ x, Schwarzschild.intercept z.1 ‖z.2 x‖ ∂skyMeasure) +
      (∫ x, S.u (pt x) ∂skyMeasure) ∧
      ∀ x : Sph, (hom S t z).2 x =
        G Prod.fst x + WithLp.toLp 2 (pt x ⨯₃ WithLp.ofLp (G Prod.snd x)) := by
  dsimp only
  rw [← scale_avg hz,← S.mean_eq]
  refine ⟨rfl,fun x => ?_⟩
  simp only [acquire,Function.comp_apply,S.centered_eq t hz]
  rfl

theorem fixed_field (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    ∃ b : V3 → V3, ContDiff ℝ 2 b ∧ ∀ x : Sph,
      WithLp.toLp 2 (b (pt x)) = z.2 x ∧ b (pt x) ⬝ᵥ pt x = 0 ∧
      (divA b (pt x),curlA b (pt x)) =
        centered z (response S.u S.atlas.perturbation t z) x := by
  obtain ⟨Y,rfl,hr⟩ := regular_fixed S t hz hf
  refine ⟨Y.b,Y.hb,fun x => ⟨rfl,Y.htan _ (pt_dot_self x),?_⟩⟩
  rw [S.centered_eq t hz]
  obtain ⟨w,rfl⟩ := Unconditional.exists_skyPt_eq x
  exact Prod.ext ((angular_source Y).divergence w |>.symm.trans (hr.divergence w))
    ((angular_source Y).curl w |>.symm.trans (hr.curl w))

theorem fixed_characterization (hz : z ∈ admissible uncharged) :
    hom S t z = z ↔
      (∫ x, Schwarzschild.intercept z.1 ‖z.2 x‖ ∂skyMeasure) =
        (∫ x, S.u (pt x) ∂skyMeasure) ∧
      ∃ b : V3 → V3, ContDiff ℝ 2 b ∧ ∀ x : Sph,
        WithLp.toLp 2 (b (pt x)) = z.2 x ∧ b (pt x) ⬝ᵥ pt x = 0 ∧
        (divA b (pt x),curlA b (pt x)) =
          centered z (response S.u S.atlas.perturbation t z) x := by
  rw [← scale_avg hz,← S.mean_eq]
  refine ⟨fun hf => ⟨scale_of_fixed S t hf,S.fixed_field t hz hf⟩,?_⟩
  rintro ⟨ha,b,hb,he⟩
  have ht (x : V3) (hx : x ⬝ᵥ x = 1) : b x ⬝ᵥ x = 0 := by
    obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hx
    exact (he (skyPt (θ,φ))).2.1
  have hs (w : Angle) : sqS b w.1 w.2 < limit2 uncharged z.1 := by
    have hc := (hz (skyPt w)).lt
    unfold impact at hc
    rw [← (he (skyPt w)).1] at hc
    exact hc
  let Y : Test uncharged := ⟨z.1,b,(hz north).ha,hb,ht,hs⟩
  refine (fixed_iff S t hz).mpr ⟨ha,Y,Prod.ext rfl
    (ContinuousMap.ext fun x => (he x).1),?_⟩
  have hd (w : Angle) :
      (divF Y (skyPt w),curlF Y (skyPt w)) =
        ((source S t z).1 (skyPt w),(source S t z).2 (skyPt w)) :=
    (he (skyPt w)).2.2.trans (S.centered_eq t hz _)
  exact ⟨fun w => ((angular_source Y).divergence w).trans (congrArg Prod.fst (hd w)),
    fun w => ((angular_source Y).curl w).trans (congrArg Prod.snd (hd w))⟩

theorem green_integrable (hz : z ∈ admissible uncharged) (x : Sph) :
    let g := centered z (response S.u S.atlas.perturbation t z)
    Integrable (fun y : Sph => (g y).1 • gK x y) skyMeasure ∧
    Integrable (fun y : Sph => (g y).2 • gK x y) skyMeasure := by
  have h (f : SF) : Integrable (fun y : Sph => f y • gK x y) skyMeasure :=
    (integrable_gK x).bdd_smul ‖f‖ f.continuous.aestronglyMeasurable
      (Eventually.of_forall f.norm_coe_le_norm)
  simp only [S.centered_eq t hz]
  exact ⟨h _,h _⟩

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
