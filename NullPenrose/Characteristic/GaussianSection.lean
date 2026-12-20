module

public import NullPenrose.Characteristic.GaussianNormal

/-!
# Covariant derivatives of arbitrary tangent sections

Along the horizon the background derivative of a tangent vector is
its ordinary derivative plus the round normal correction. This lets us
differentiate a connection on the trivial ambient bundle and then restrict
to tangent sections.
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

def Tangent (Y : Base → Spin) : Prop := ∀ z, z.2 ∈ S2 → Tan z.2 (Y z)

lemma field_tangent (v : Spin) : Tangent (field v) := fun _ hx => Collar.proj_tan hx _

lemma flat_smul (u v : Spin) (r : ℝ) : flat (r • u) v = r * flat u v := by
  simp only [Collar.Fields.flat, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

lemma flat_sub (u v w : Spin) : flat (u-v) w = flat u w - flat v w := by
  simp only [Collar.Fields.flat, Prod.fst_sub, Prod.snd_sub, sub_dotProduct]
  ring

lemma tangent_sub {Y Z : Base → Spin} (hY : Tangent Y) (hZ : Tangent Z) : Tangent (Y-Z) := by
  intro z hx
  change _ ⬝ᵥ z.2 = 0
  have hy : (Y z).2.2 ⬝ᵥ z.2 = 0 := hY z hx
  have hz : (Z z).2.2 ⬝ᵥ z.2 = 0 := hZ z hx
  rw [Pi.sub_apply, Prod.snd_sub, Prod.snd_sub, sub_dotProduct, hy, hz, sub_zero]

lemma tangent_rate {Y : Base → Spin} (hY : ContDiff ℝ 1 Y) (ht : Tangent Y)
    {z : Base} (hx : z.2 ∈ S2) {a : Event} (ha : Tan z.2 a) :
    (fderiv ℝ Y z (foot a)).2.2 ⬝ᵥ z.2 + (Y z).2.2 ⬝ᵥ a.2.2 = 0 := by
  have hd := Collar.tangent_velocity hY.snd.snd ht z hx ha
  rwa [along_unique hY.snd.snd (along hY z (foot a)).snd.snd] at hd

namespace Data

variable (D : Data)

def angularCorrection (a : Event) (z : Base) : Spin →L[ℝ] Spin :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => Collar.roundΓ z (field a z) v
    map_add' := by
      intro v w
      simp [Collar.roundΓ, horizontal, dotProduct_add, add_smul]
    map_smul' := by
      intro r v
      simp [Collar.roundΓ, horizontal, dotProduct_smul, smul_smul]
  }

def ambient (a : Event) (z : Base) :=
  angularCorrection a z + D.generator z (field a z)

def extend (a : Event) (Y : Base → Spin) (z : Base) :=
  fderiv ℝ Y z (direction a z) + D.ambient a z (Y z)

lemma correction_C1 (a : Event) : ContDiff ℝ 1 (angularCorrection a) :=
  contDiff_clm_apply_iff.mpr fun _ =>
    contDiff_const.prodMk (contDiff_const.prodMk
      ((contDiff_dot (field_C1 a).snd.snd contDiff_const).smul contDiff_snd))

lemma ambient_C1 (a : Event) : ContDiff ℝ 1 (D.ambient a) :=
  (correction_C1 a).add (D.coefficients_C1.clm_apply (field_C1 a))

lemma extend_C1 (a : Event) {Y : Base → Spin} (hY : ContDiff ℝ 2 Y) :
    ContDiff ℝ 1 (D.extend a Y) :=
  ((hY.fderiv_right (by norm_num)).clm_apply (direction_C1 a)).add
    ((D.ambient_C1 a).clm_apply (hY.of_le (by norm_num)))

lemma cov_C1 (a : Event) {Y : Base → Spin} (hY : ContDiff ℝ 2 Y) :
    ContDiff ℝ 1 (D.cov a Y) := by
  have hd := (hY.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply (direction_C1 a)
  exact (hd.fst.prodMk (hd.snd.fst.prodMk (contDiff_tproj contDiff_snd hd.snd.snd))).add
    ((D.coefficients_C1.clm_apply (field_C1 a)).clm_apply (hY.of_le (by norm_num)))

lemma cov_tangent (a : Event) (Y : Base → Spin) : Tangent (D.cov a Y) := by
  intro z hx
  change _ ⬝ᵥ z.2 = 0
  rw [cov, Prod.snd_add, Prod.snd_add, add_dotProduct]
  exact (congrArg₂ (· + ·) (show _ ⬝ᵥ z.2 = 0 from Collar.proj_tan hx _)
    (show _ ⬝ᵥ z.2 = 0 from D.spin_tan hx _ _)).trans (zero_add _)

lemma extend_eq (a : Event) {Y : Base → Spin} (hY : ContDiff ℝ 1 Y) (ht : Tangent Y)
    {z : Base} (hx : z.2 ∈ S2) : D.extend a Y z = D.cov a Y z := by
  change fderiv ℝ Y z (foot (field a z)) +
    (Collar.roundΓ z (field a z) (Y z) + D.spin z (field a z) (Y z)) = _
  rw [← add_assoc, Collar.normal_correction z (tangent_rate hY ht hx (field_tangent a z hx))]
  rfl

lemma extend_twice {a b : Event} (Y : Base → Spin) (hY : ContDiff ℝ 2 Y) (ht : Tangent Y)
    {z : Base} (hz : D.Tube z) (ha : Tan z.2 a) :
    D.extend a (D.extend b Y) z = D.cov a (D.cov b Y) z := by
  rw [← D.extend_eq a (D.cov_C1 b hY) (D.cov_tangent b Y) hz.1]
  have he (p : Base) (hp : p.2 ∈ S2) :=
    D.extend_eq b (hY.of_le (by norm_num)) ht hp
  have hd := Gaussian.tube_diff (D.extend_C1 b hY) (D.cov_C1 b hY)
    D.time.continuous D.hT (fun p hp => he p hp.1) hz (a := foot a) ha
  conv_lhs => rw [extend]
  conv_rhs => rw [extend]
  rw [direction, field_eq ha, hd, he z hz.1]

lemma extend_diff (a b : Event) {Y : Base → Spin} (hY : ContDiff ℝ 2 Y)
    {z : Base} (h0 : Y z = 0) :
    D.extend a (D.extend b Y) z =
      fderiv ℝ (fderiv ℝ Y) z (direction a z) (direction b z) +
      fderiv ℝ Y z (fderiv ℝ (direction b) z (direction a z)) +
      D.ambient b z (fderiv ℝ Y z (direction a z)) +
      D.ambient a z (fderiv ℝ Y z (direction b z)) := by
  have hf := along (hY.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)) z (direction a z)
  have hd := hf.clm_apply (along (direction_C1 b) z (direction a z))
  have hg := (along (D.ambient_C1 b) z (direction a z)).clm_apply
    (along (hY.of_le (by norm_num)) z (direction a z))
  rw [extend, along_unique (D.extend_C1 b hY) (hd.add hg), extend, axis_zero, h0]
  simp

lemma extend_sub (a : Event) {Y Z : Base → Spin} (hY : ContDiff ℝ 1 Y) (hZ : ContDiff ℝ 1 Z) :
    D.extend a (Y-Z) = D.extend a Y - D.extend a Z := by
  ext z : 1
  simp only [extend, fderiv_sub (hY.differentiable one_ne_zero z)
    (hZ.differentiable one_ne_zero z), sub_apply, Pi.sub_apply, map_sub]
  abel

lemma extend_commute {a b : Event} {Y : Base → Spin} (hY : ContDiff ℝ 2 Y)
    {z : Base} (ha : Tan z.2 a) (hb : Tan z.2 b) (h0 : Y z = 0) :
    D.extend a (D.extend b Y) z = D.extend b (D.extend a Y) z := by
  rw [D.extend_diff _ _ hY h0, D.extend_diff _ _ hY h0,
    hY.contDiffAt.isSymmSndFDerivAt (by norm_num) (direction a z) (direction b z),
    sub_eq_zero.mp (brackets ha hb)]
  abel

/-- Tensoriality in the differentiated section. -/
theorem curvature_eq {z : Base} (hz : D.Tube z) {a b : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0)
    {Y : Base → Spin} (hY : ContDiff ℝ 2 Y) (ht : Tangent Y) :
    D.curvature z a b (Y z) =
      D.cov a (D.cov b Y) z - D.cov b (D.cov a Y) z := by
  have hZ := field_C2 (Y z)
  have h₁ := hY.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h₂ := field_C1 (Y z)
  have he := D.extend_commute (Y := Y - field (Y z)) (hY.sub hZ) ha hb
    (by rw [Pi.sub_apply, field_eq (ht z hz.1), sub_self])
  rw [D.extend_sub a h₁ h₂, D.extend_sub b h₁ h₂,
    D.extend_sub a (D.extend_C1 b hY) (D.extend_C1 b hZ),
    D.extend_sub b (D.extend_C1 a hY) (D.extend_C1 a hZ),
    Pi.sub_apply, Pi.sub_apply] at he
  rw [curvature, Gaussian.atH_foot ha₀, Gaussian.atH_foot hb₀,
    ← D.extend_twice _ hY ht hz ha, ← D.extend_twice _ hY ht hz hb,
    ← D.extend_twice _ hZ (field_tangent _) hz ha,
    ← D.extend_twice _ hZ (field_tangent _) hz hb]
  rw [sub_eq_iff_eq_add.mp he]
  abel

end Data

end Horizon

end

end NullPenrose.ShearedFit
