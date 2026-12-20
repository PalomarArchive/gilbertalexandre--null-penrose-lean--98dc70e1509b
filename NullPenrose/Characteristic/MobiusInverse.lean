module

public import NullPenrose.Characteristic.MobiusClassification

/-!
# Smooth inversion of a sky relabeling

Extend the relabeling radially before invoking the inverse function
theorem. Length preservation detects the radial derivative, and
positive definiteness detects the tangential derivative.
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

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

open Mobius

def rad (x : V3) := Real.sqrt (x ⬝ᵥ x)

def rayMap (x : V3) := rad x • S.φ ((rad x)⁻¹ • x)

lemma rad_sq (x : V3) : rad x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (NullPenrose.SphereCalculus.dot_self_nonneg' x)

lemma rad_ne {x : V3} (hx : x ≠ 0) : rad x ≠ 0 :=
  fun he => hx (dotProduct_self_eq_zero.mp ((rad_sq x).symm.trans (by rw [he];norm_num)))

lemma direction_mem {x : V3} (hx : x ≠ 0) : (rad x)⁻¹ • x ∈ S2 := by
  change ((rad x)⁻¹ • x) ⬝ᵥ ((rad x)⁻¹ • x) = 1
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← rad_sq x]
  field_simp [rad_ne hx]

lemma rayMap_eq {x : V3} (hx : x ∈ S2) : S.rayMap x = S.φ x := by
  simp [rayMap,rad,show x ⬝ᵥ x = 1 from hx]

lemma rayMap_pair (x : V3) : S.rayMap x ⬝ᵥ S.rayMap x = x ⬝ᵥ x := by
  by_cases hx : x = 0
  · simp [hx,rayMap,rad]
  rw [rayMap,smul_dotProduct,dotProduct_smul,
    show S.φ _ ⬝ᵥ S.φ _ = 1 from S.sky (direction_mem hx),smul_eq_mul,smul_eq_mul,mul_one,
    ← sq,rad_sq]

lemma rayMap_inj : Injective S.rayMap := by
  intro x y h
  have hr : rad x = rad y := by rw [rad,rad,← S.rayMap_pair x,h,S.rayMap_pair]
  by_cases hx : x = 0
  · exact hx.trans (by
      by_contra hn
      exact rad_ne (Ne.symm hn) (hr.symm.trans (by simp [hx,rad])))
  have hy : y ≠ 0 := fun he => rad_ne hx (hr.trans (by simp [he,rad]))
  have h₁ := congrArg (fun v : V3 => (rad x)⁻¹ • v) h
  dsimp only [rayMap] at h₁
  rw [inv_smul_smul₀ (rad_ne hx),hr,inv_smul_smul₀ (rad_ne hy)] at h₁
  have h₂ := S.bij.injOn (direction_mem hx) (direction_mem hy)
  have h₃ := congrArg (fun v : V3 => rad x • v)
    (h₂ (by rw [hr];exact h₁))
  rw [smul_inv_smul₀ (rad_ne hx),hr,smul_inv_smul₀ (rad_ne hy)] at h₃
  exact h₃

lemma rayMap_C6 {x : V3} (hx : x ∈ S2) : ContDiffAt ℝ 6 S.rayMap x := by
  have hr : ContDiffAt ℝ 6 rad x :=
    (contDiff_dot contDiff_id contDiff_id).contDiffAt.sqrt
      (show x ⬝ᵥ x ≠ 0 by rw [show x ⬝ᵥ x = 1 from hx];norm_num)
  have hn : rad x ≠ 0 := by simp [rad,show x ⬝ᵥ x = 1 from hx]
  exact hr.smul (S.smooth.contDiffAt.comp x ((hr.inv hn).smul contDiffAt_id))

lemma rayMap_nonsing {x : V3} (hx : x ∈ S2) : Injective (fderiv ℝ S.rayMap x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hd := (S.rayMap_C6 hx).differentiableAt (by norm_num)
  let c := fun t : ℝ => x + t • v
  have h0 : c 0 = x := by simp [c]
  have hc : HasDerivAt c v 0 := by simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm
  have he := (hasDerivAt_dot hc hc).unique ((hasDerivAt_dot h h).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (S.rayMap_pair (c t)).symm))
  rw [hv,zero_dotProduct,dotProduct_zero,h0,dotProduct_comm x v] at he
  have ht : v ⬝ᵥ x = 0 := by linarith
  by_contra hn
  exact S.A_ne hx ht hn ((diff_on_sphere hd (S.smooth.differentiable (by norm_num) x)
    (fun _ hy => S.rayMap_eq hy) hx ht).symm.trans hv)

lemma local_inverse {x : V3} (hx : x ∈ S2) :
    ContDiffAt ℝ 6 (invFun S.rayMap) x := by
  obtain ⟨y,hy,rfl⟩ := S.bij.surjOn hx
  rw [← S.rayMap_eq hy]
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ S.rayMap y)
    (LinearMap.ker_eq_bot.mpr (S.rayMap_nonsing hy)) (LinearMap.range_eq_top.mpr
      (LinearMap.surjective_of_injective (S.rayMap_nonsing hy)))
  have hf := S.rayMap_C6 hy
  have hA : HasFDerivAt S.rayMap (A : Endo) y := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hc := hf.to_localInverse hA (by norm_num)
  have ht := (hf.hasStrictFDerivAt hA (by norm_num)).localInverse_unique
    (g := invFun S.rayMap) (Eventually.of_forall (leftInverse_invFun S.rayMap_inj))
  exact hc.congr_of_eventuallyEq ht

lemma inverse_exists :
    ∃ g : V3 → V3, ContDiff ℝ 6 g ∧ ∀ x ∈ S2, g (S.φ x) = x := by
  let f := invFun S.rayMap
  let U := {y | ContDiffAt ℝ 6 f y}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 6 f y from hy).eventually (by norm_num)
  have hs : S2 ⊆ U := fun _ hx => S.local_inverse hx
  obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between isCompact_S2 ho hs
  obtain ⟨χ,hχ,_,he,h₃⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 6) isOpen_interior isCompact_S2.isClosed h₁
  refine ⟨fun y => χ y • f y,?_,fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ K
    · exact (hχ.contDiffAt (x := p)).smul (h₂ hp)
    · refine (contDiffAt_const (c := (0:V3))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq
      have hz : χ q = 0 := by
        apply Function.notMem_support.mp
        rw [he]
        exact fun h => hq (interior_subset h)
      rw [hz,zero_smul]
  · dsimp only
    rw [(h₃ _).mp (S.sky hx),one_smul,← S.rayMap_eq hx]
    exact leftInverse_invFun S.rayMap_inj x

def inverse := S.inverse_exists.choose

lemma inverse_C6 : ContDiff ℝ 6 S.inverse := S.inverse_exists.choose_spec.1

lemma left {x : V3} (hx : x ∈ S2) : S.inverse (S.φ x) = x := S.inverse_exists.choose_spec.2 x hx

lemma right {x : V3} (hx : x ∈ S2) : S.φ (S.inverse x) = x := by
  obtain ⟨y,hy,rfl⟩ := S.bij.surjOn hx
  rw [S.left hy]

lemma inverse_maps : MapsTo S.inverse S2 S2 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := S.bij.surjOn hx
  rw [S.left hy]
  exact hy

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
