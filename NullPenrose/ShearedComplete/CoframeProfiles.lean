module

public import NullPenrose.ShearedComplete.AmplitudeBound
public import NullPenrose.Characteristic.ShearedAlgebra

/-!
# Frame-independent angular moments of a sheared coframe

For an inner coframe with adjugate `(s+u)I + (T−s)D`, the conformal perturbation
uses four contractions of the smooth ambient tensor `D`. No normalized impact
vector appears in the input to the fitting theorem.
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

/-- Time and tensor coefficient of the moving break, before the scale and impact
have been found. Time positivity is only needed on the physical sky. -/
structure Shape where
  T : V3 → ℝ
  D : ℝ → V3 → Endo
  time : ContDiff ℝ 2 T
  positive : ∀ x ∈ S2, 0 < T x
  smooth : ContDiff ℝ 2 D.uncurry

namespace Shape

variable (S : Shape)

lemma extend_time : ∃ t : V3 → ℝ, ContDiff ℝ 2 t ∧ (∀ x, 0 < t x) ∧ EqOn t S.T S2 := by
  obtain ⟨z, hz, hmin⟩ := isCompact_S2.exists_isMinOn ⟨_,north_mem_S2⟩
    S.time.continuous.continuousOn
  have h0 := S.positive z hz
  refine ⟨fun x => S.T z * Fid (S.T x / S.T z),
    contDiff_const.mul (contDiff_Fid.comp (S.time.div_const _)),
    fun x => mul_pos h0 (Fid_pos _), fun x hx => ?_⟩
  have h : 1 ≤ S.T x / S.T z := (one_le_div h0).mpr (hmin hx)
  dsimp only
  rw [Fid_eq ((by norm_num : (1:ℝ) / 2 ≤ 1).trans h), mul_div_cancel₀ _ h0.ne']

def τ : V3 → ℝ := S.extend_time.choose

lemma smooth_τ : ContDiff ℝ 2 S.τ := S.extend_time.choose_spec.1
lemma τ_pos (x : V3) : 0 < S.τ x := S.extend_time.choose_spec.2.1 x
lemma τ_eq {x : V3} (hx : x ∈ S2) : S.τ x = S.T x := S.extend_time.choose_spec.2.2 hx

lemma smooth_factor : ContDiff ℝ 2 (fun z : Arg × ℝ => S.τ z.1.1 - z.2) :=
  (S.smooth_τ.comp (contDiff_fst.comp contDiff_fst)).sub contDiff_snd

lemma smooth_tensor : ContDiff ℝ 2 (fun z : Arg × ℝ => S.D z.2 z.1.1) :=
  S.smooth.comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst))

lemma smooth_rotation : ContDiff ℝ 2 (fun z : Arg × ℝ => curlVec (S.D z.2 z.1.1)) := by
  have h (i j : Fin 3) : ContDiff ℝ 2 (fun z : Arg × ℝ => S.D z.2 z.1.1 (Pi.single i 1) j) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) j).comp (S.smooth_tensor.clm_apply contDiff_const)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

/-- Real part. The isotropic term is the trace on the tangent plane. -/
def re : Profile where
  T := S.τ
  hT := S.smooth_τ
  pos := S.τ_pos
  A p s := (S.τ p.1 - s) * Screen.tr p.1 (S.D s p.1)
  B p s := (S.τ p.1 - s) * (S.D s p.1 p.2 ⬝ᵥ p.2)
  hA := S.smooth_factor.mul
    (Screen.tr_smooth (contDiff_fst.comp contDiff_fst) S.smooth_tensor)
  hB := S.smooth_factor.mul (contDiff_dot
    (S.smooth_tensor.clm_apply (contDiff_snd.comp contDiff_fst))
    (contDiff_snd.comp contDiff_fst))
  A_deg _ _ _ := rfl
  B_deg d p s := by simp [dilate, smul_dotProduct, dotProduct_smul]; ring
  A_endpoint _ := by simp
  B_endpoint _ := by simp

/-- Imaginary part. The signs follow from coframe inversion. -/
def im : Profile where
  T := S.τ
  hT := S.smooth_τ
  pos := S.τ_pos
  A p s := -(S.τ p.1 - s) * (curlVec (S.D s p.1) ⬝ᵥ p.1)
  B p s := -(S.τ p.1 - s) * (S.D s p.1 p.2 ⬝ᵥ (p.1 ⨯₃ p.2))
  hA := S.smooth_factor.neg.mul (contDiff_dot S.smooth_rotation (contDiff_fst.comp contDiff_fst))
  hB := S.smooth_factor.neg.mul (contDiff_dot
    (S.smooth_tensor.clm_apply (contDiff_snd.comp contDiff_fst))
    (crossBL.isBoundedBilinearMap.contDiff.comp contDiff_fst))
  A_deg _ _ _ := rfl
  B_deg d p s := by simp [dilate, smul_dotProduct, dotProduct_smul]; ring
  A_endpoint _ := by simp
  B_endpoint _ := by simp

abbrev Matched (u : V3 → ℝ) := Solution u S.re.correction S.im.correction

theorem fit {u : V3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < u x) : Nonempty (S.Matched u) :=
  Profile.fit S.re S.im hu hp

lemma re_aligned {x u v : V3} (h : Frame u v x) (a d s : ℝ) :
    S.re.density a (d^2) (x,d • u) s =
      (S.T x - s) * (kY a (d^2) s * (S.D s x v ⬝ᵥ v) +
        (kY a (d^2) s + d^2 * hY a (d^2) s) * (S.D s x u ⬝ᵥ u)) := by
  simp only [Profile.density, re, S.τ_eq h.hxx, Screen.tr_eq h, map_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma im_aligned {x u v : V3} (h : Frame u v x) (a d s : ℝ) :
    S.im.density a (d^2) (x,d • u) s =
      (S.T x - s) * (kY a (d^2) s * (S.D s x v ⬝ᵥ u) -
        (kY a (d^2) s + d^2 * hY a (d^2) s) * (S.D s x u ⬝ᵥ v)) := by
  have hx : x ⨯₃ u = v := by
    rw [← h.hx, cross_cross_eq_smul_sub_smul, h.hu, dotProduct_comm v u, h.huv, one_smul,
      zero_smul, sub_zero]
  have hr : curlVec (S.D s x) ⬝ᵥ x = S.D s x u ⬝ᵥ v - S.D s x v ⬝ᵥ u :=
    h.hx ▸ curlVec_dot_cross (S.D s x) u v
  simp only [Profile.density, im, S.τ_eq h.hxx, hr, map_smul, hx,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

end Shape


end

end NullPenrose.ShearedFit
