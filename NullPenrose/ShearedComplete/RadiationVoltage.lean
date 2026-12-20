module

public import NullPenrose.ShearedComplete.RadiationCarrier

/-!
# Decay of the complete test voltage and angular gradient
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


namespace Compact

def electricScale (θ : Voltage) (p : Triple) :=
  θ.val * gain θ p ^ 2 * speedAt θ p / p.1

def mixedScale (θ : Voltage) (p : Triple) :=
  electricScale θ p * lens θ p

variable {θ : Voltage} {p : Triple}

lemma smooth_electricScale (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (electricScale θ) p :=
  ((contDiffAt_const.mul ((smooth_gain hp).pow 2)).mul (smooth_speedAt hp)).div
    contDiffAt_fst hp.1.ha.ne'

lemma smooth_mixedScale (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (mixedScale θ) p :=
  (smooth_electricScale hp).mul (smooth_lens hp)

end Compact


namespace Test

variable {θ : Voltage} (Z : Test θ)

lemma electric_scale (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    let p := (Z.a,Z.y (sky ω),reciprocal θ Z.a (Z.y (sky ω)) s)
    (1+s)^2 * Z.φ₁ s (sky ω) = Compact.electricScale θ p ∧
    (1+s)^2 * (Z.φ₁ s (sky ω) * lY θ Z.a (Z.y (sky ω)) s) =
      Compact.mixedScale θ p := by
  have h := Z.domain ω
  dsimp only [Compact.mixedScale]
  have he : (1+s)^2 * Z.φ₁ s (sky ω) =
      Compact.electricScale θ (Z.a,Z.y (sky ω),reciprocal θ Z.a (Z.y (sky ω)) s) := by
    rw [Compact.electricScale,h.reciprocal_gain hs]
    simp only [Compact.speedAt,φ₁,radius,q₀,D_eq h.range,charge,reciprocal]
    field_simp [h.ha.ne', (h.pos hs).ne']
  exact ⟨he,by rw [← he,mul_assoc]; simp only [lY,Compact.lens,h.compact_l (h.ge hs),reciprocal]⟩

lemma electric_decay : ∃ C, 0 ≤ C ∧ ∀ ω s, 0 ≤ s →
    (1+s)^2 * |Z.φ₁ s (sky ω)| ≤ C ∧
    (1+s)^2 * |Z.φ₁ s (sky ω) * lY θ Z.a (Z.y (sky ω)) s| ≤ C := by
  let params (x : V3) := (Z.a,x,Z.b x)
  have hc : Continuous params := continuous_const.prodMk (continuous_id'.prodMk Z.hb.continuous)
  have hk := isCompact_S2.image hc
  have hp : ∀ q ∈ params '' S2, Sub θ q.1 (impact q.2) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨φ,ψ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    exact Z.domain (φ,ψ)
  obtain ⟨C,hC,hc⟩ := Compact.on_params (G := Compact.electricScale θ)
    (fun _ => Compact.smooth_electricScale) hk hp
  obtain ⟨D,hD,hd⟩ := Compact.on_params (G := Compact.mixedScale θ)
    (fun _ => Compact.smooth_mixedScale) hk hp
  refine ⟨C+D,by linarith,fun ω s hs => ?_⟩
  have hu : params (sky ω) ∈ params '' S2 := ⟨_,nVec_dot_self _ _,rfl⟩
  obtain ⟨he,hf⟩ := Z.electric_scale ω hs
  have ha := (hc s hs _ hu).val
  have hb := (hd s hs _ hu).val
  simp only [params,Compact.params,Compact.scale,impact,Real.norm_eq_abs] at ha hb
  change |Compact.electricScale θ (Z.a,Z.y (sky ω),reciprocal θ Z.a (Z.y (sky ω)) s)| ≤ C at ha
  change |Compact.mixedScale θ (Z.a,Z.y (sky ω),reciprocal θ Z.a (Z.y (sky ω)) s)| ≤ D at hb
  have ht := add_pos_of_pos_of_nonneg one_pos hs
  rw [← he,abs_mul,abs_of_pos (pow_pos ht _)] at ha
  rw [← hf,abs_mul,abs_of_pos (pow_pos ht _)] at hb
  exact ⟨ha.trans (le_add_of_nonneg_right (zero_le_one.trans hD)),hb.trans (le_add_of_nonneg_left (zero_le_one.trans hC))⟩


lemma gradient_decay : ∃ C, 0 ≤ C ∧ ∀ ω s, 0 ≤ s → ∀ i,
    (1+s)^2 * |project (Z.basis ω) (tgrad (Z.φ s) (sky ω)) i| ≤ C := by
  obtain ⟨J,hJ,hj⟩ := Z.electric_decay
  obtain ⟨D,hD,hd⟩ := scale_bound Z
  obtain ⟨H,hH,hh⟩ := H_bound Z
  refine ⟨J*D*H,by positivity,fun ω s hs i => ?_⟩
  rw [Z.φ_grad ω hs,electricGradient,neg_mul,(Maxwell.Field.voltage_identities Z ω hs).1]
  simp only [abs_mul,abs_neg]
  have he := (hj ω s hs).2
  rw [abs_mul] at he
  have ht := mul_le_mul (mul_le_mul he (hd ω) (abs_nonneg _) hJ)
    (hh ω 0 i) (abs_nonneg _) (by positivity)
  exact le_trans (le_of_eq (by unfold lY radius; ring)) ht

end Test


namespace Radiation

lemma density_growth (S : D3Smooth) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω s, 0 ≤ s → (S.X ω).ρ s ≤ M*(1+s)^2 := by
  obtain ⟨M,hM₀,hM⟩ := S.B.growth S.delay
  refine ⟨2*(3*M)^2,by positivity,fun ω s hs => ?_⟩
  have hb (i j : Fin 2) : |(S.X ω).M s i j| ≤ 3*M*(s+1) := by
    have he := congrArg adj (S.realize ω s hs).matrix
    rw [adj_adj] at he
    rw [← he]
    apply adj_bound
    intro k l
    rw [mul_assoc 3 M]
    exact (block_bound (unit_basis (axes_frame ω)) _ k l).trans
      (mul_le_mul_of_nonneg_left (hM s hs _ (nVec_dot_self _ _)) (by norm_num))
  have hm (i j k l) := mul_le_mul (hb i j) (hb k l) (abs_nonneg _) (by positivity)
  rw [← (S.X ω).M_det,Matrix.det_fin_two]
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul,abs_mul]
  linarith [hm 0 0 1 1,hm 0 1 1 0]


variable {θ : Voltage} (A : Radiation) (h : A.Regular) (Z : Test θ)

include h in
lemma wedge_decay :
    ∃ C, ∀ ω s, 0 ≤ s →
      |wedge (project (Z.basis ω) (tgrad (Z.φ s) (sky ω))) (A.rotated Z ω s)| ≤
        C / (1+s)^2 := by
  obtain ⟨L,hL₀,hL⟩ := Z.gradient_decay
  obtain ⟨C,hC⟩ := A.size h
  refine ⟨2*L*(3*C),fun ω s hs => ?_⟩
  let V := project (Z.basis ω) (tgrad (Z.φ s) (sky ω))
  have hu (i) : |A.rotated Z ω s i| ≤ 3*C := by
    refine (dot_bound (unit_basis (hat_frame Z.b ω.1 ω.2) i)).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right hs)).trans (hC s hs _ (nVec_dot_self _ _))) (by norm_num)
  have hm (i j) : (1+s)^2 * |V i| * |A.rotated Z ω s j| ≤ L*(3*C) :=
    mul_le_mul (hL ω s hs i) (hu j) (abs_nonneg _) hL₀
  unfold wedge
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,le_div_iff₀ (by positivity)]
  unfold V at hm
  linarith [hm 0 1,hm 1 0]


lemma voltage_decay (S : D3Smooth) :
    ∃ C, ∀ ω s, 0 ≤ s → (S.X ω).ρ s * Z.φ₁ s (sky ω)^2 ≤ C/(1+s)^2 := by
  obtain ⟨M,hM₀,hM⟩ := density_growth S
  obtain ⟨J,hJ₀,hJ⟩ := Z.electric_decay
  refine ⟨M*J^2,fun ω s hs => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have ht := pow_le_pow_left₀ (by positivity) (hJ ω s hs).1 2
  rw [mul_pow,sq_abs] at ht
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM ω s hs) (sq_nonneg _)) (sq_nonneg _)) ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht hM₀)


lemma work_upper (S : Complete) {ω : Angle} {s : ℝ} (hs : 0 < s)
    (hc : A.Cone S ω s) :
    A.payment S Z ω s ≤ S.price ω s + (S.X ω).ρ s * Z.φ₁ s (sky ω)^2 +
      2 * |wedge (project (Z.basis ω) (tgrad (Z.φ s) (sky ω))) (A.rotated Z ω s)| := by
  have hρ := (S.X ω).ρ_pos hs.le
  have hd : 0 < (active S Z ω s).det := (active_det S Z ω s).symm ▸ hρ
  rw [payment,Maxwell.work_eq _ hd.ne',active_det,Complete.price]
  have h := hc.energy
  have he : 0 ≤ (Z.φ₁ s (sky ω) - A.electric (s,sky ω))^2 +
    S.e (s,sky ω) - A.electric (s,sky ω)^2 := by
    linarith [sq_nonneg (A.magnetic (s,sky ω)),sq_nonneg (Z.φ₁ s (sky ω) - A.electric (s,sky ω))]
  linarith [mul_nonneg hρ.le he,div_nonneg (sq_nonnegative (S.connection ω s)) hρ.le,
    neg_le_abs (wedge (project (Z.basis ω) (tgrad (Z.φ s) (sky ω))) (A.rotated Z ω s))]


include h in
lemma deficit_upper (S : D3Smooth) : ∃ C, ∀ ω s, 0 < s → A.Cone S.toComplete ω s →
    A.payment S.toComplete Z ω s + angular Z S.toComplete ω s ≤
      S.toComplete.price ω s + C/(1+s)^2 := by
  obtain ⟨V,hV⟩ := voltage_decay Z S
  obtain ⟨W,hW⟩ := A.wedge_decay h Z
  obtain ⟨D,hD⟩ := majorant Z S
  refine ⟨V+2*W+D,fun ω s hs hc => ?_⟩
  have hd := (le_abs_self _).trans (hD ω s hs)
  rw [add_div,add_div,mul_div_assoc]
  linarith [A.work_upper Z S.toComplete hs hc,hV ω s hs.le,hW ω s hs.le]

end Radiation

end RN


end

end NullPenrose.ShearedFit
