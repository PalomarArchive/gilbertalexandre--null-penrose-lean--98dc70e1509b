module

public import NullPenrose.Characteristic.QuasilinearDomains

/-!
# A nonsingular divergence identity for the characteristic wedge

Use the longitudinal coordinate Z = T y. Multiplying the current by
the Jacobian before differentiation cancels the apparent singularity
at the tip and leaves the divergence scaled by T.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {p : Point} {L : ℝ} {e : Point → ℝ} {J : Axis → Point → ℝ}

def longitudinal : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Space)

@[simp] theorem longitudinal_apply (p : Point) : longitudinal p = p.2 0 := rfl

def scale (L : ℝ) (p : Point) : ℝ := p.1 / L

def tilt (L : ℝ) (p : Point) : ℝ := p.2 0 / L

def increment (L : ℝ) (p : Point) : ℝ := (scale L p - 1) * p.2 0

def cone (L : ℝ) (p : Point) : Point := p + increment L p • space 0

theorem cone_apply (L : ℝ) (p : Point) :
    cone L p = (p.1, Function.update p.2 0 (p.1 * p.2 0 / L)) := by
  ext i
  · simp [cone,space]
  · rcases eq_or_ne i 0 with rfl | h
    · simp [cone,space,increment,scale]
      ring
    simp [cone,space,h]

theorem regular_scale (L : ℝ) : ContDiff ℝ 1 (scale L) := by unfold scale; fun_prop

theorem regular_tilt (L : ℝ) : ContDiff ℝ 1 (tilt L) := by unfold tilt; fun_prop

theorem regular_increment (L : ℝ) : ContDiff ℝ 1 (increment L) :=
  ((regular_scale L).sub contDiff_const).mul longitudinal.contDiff

theorem regular_cone (L : ℝ) : ContDiff ℝ 1 (cone L) :=
  contDiff_id.add ((regular_increment L).smul contDiff_const)

theorem scale_derivative (L : ℝ) (p w : Point) :
    fderiv ℝ (scale L) p w = w.1 / L := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul L⁻¹
  rw [show scale L = fun q => L⁻¹ * q.1 from funext fun q => by
    unfold scale; rw [div_eq_mul_inv, mul_comm], h.fderiv]
  simp [div_eq_mul_inv,mul_comm]

theorem tilt_derivative (L : ℝ) (p w : Point) :
    fderiv ℝ (tilt L) p w = w.2 0 / L := by
  have h := (longitudinal.hasFDerivAt (x := p)).const_mul L⁻¹
  rw [show tilt L = fun q => L⁻¹ * longitudinal q from funext fun q => by
    unfold tilt; rw [longitudinal_apply,div_eq_mul_inv,mul_comm], h.fderiv]
  simp [div_eq_mul_inv,mul_comm]

theorem increment_derivative (L : ℝ) (p w : Point) :
    fderiv ℝ (increment L) p w = (scale L p - 1) * w.2 0 + p.2 0 * (w.1/L) := by
  have h := ((regular_scale L).differentiable one_ne_zero p).hasFDerivAt.sub_const (1:ℝ)
  have h' := h.mul longitudinal.hasFDerivAt
  rw [show fderiv ℝ (increment L) p = _ from h'.fderiv]
  simp [scale_derivative]

theorem cone_derivative (L : ℝ) (p w : Point) :
    fderiv ℝ (cone L) p w = w + fderiv ℝ (increment L) p w • space 0 := by
  have h := ((regular_increment L).differentiable one_ne_zero p).hasFDerivAt
  have h' := (hasFDerivAt_id (𝕜 := ℝ) p).add (h.smul_const (space 0))
  rw [show fderiv ℝ (cone L) p = _ from h'.fderiv]
  rfl

theorem cone_time (L : ℝ) (p : Point) :
    fderiv ℝ (cone L) p time = time + tilt L p • space 0 := by
  rw [cone_derivative,increment_derivative]
  simp [time,tilt,div_eq_mul_inv]

theorem cone_long (L : ℝ) (p : Point) :
    fderiv ℝ (cone L) p (space 0) = scale L p • space 0 := by
  rw [cone_derivative,increment_derivative]
  have h₁ : (space 0).2 0 = 1 := by simp [space]
  have h₂ : (space 0).1 = 0 := rfl
  simp only [h₁,h₂,zero_div,mul_one,mul_zero,add_zero,sub_smul,one_smul]
  abel

theorem cone_angular {i : Axis} (hi : i ≠ 0) (L : ℝ) (p : Point) :
    fderiv ℝ (cone L) p (space i) = space i := by
  rw [cone_derivative,increment_derivative]
  simp [space,Ne.symm hi]

def coneEnergy (L : ℝ) (e : Point → ℝ) := scale L * (e ∘ cone L)

def coneFlux (L : ℝ) (e : Point → ℝ) (J : Axis → Point → ℝ) (i : Axis) : Point → ℝ :=
  if i = 0 then J 0 ∘ cone L + tilt L * (e ∘ cone L) else coneEnergy L (J i)

theorem coneEnergy_regular (he : ContDiffAt ℝ 1 e (cone L p)) :
    ContDiffAt ℝ 1 (coneEnergy L e) p :=
  (regular_scale L).contDiffAt.mul (he.comp _ (regular_cone L).contDiffAt)

theorem coneFlux_regular (he : ContDiffAt ℝ 1 e (cone L p))
    (hJ : ∀ j, ContDiffAt ℝ 1 (J j) (cone L p)) (i : Axis) :
    ContDiffAt ℝ 1 (coneFlux L e J i) p := by
  unfold coneFlux
  split
  · exact ((hJ 0).comp _ (regular_cone L).contDiffAt).add
      ((regular_tilt L).contDiffAt.mul (he.comp _ (regular_cone L).contDiffAt))
  · exact coneEnergy_regular (hJ i)

theorem coneEnergy_derivative (he : ContDiffAt ℝ 1 e (cone L p)) (w : Point) :
    fderiv ℝ (coneEnergy L e) p w =
      scale L p * fderiv ℝ e (cone L p) (fderiv ℝ (cone L) p w) +
      e (cone L p) * (w.1/L) := by
  have h := he.differentiableAt one_ne_zero
  have h' := (regular_cone L).differentiable one_ne_zero p
  rw [coneEnergy, fderiv_mul ((regular_scale L).differentiable one_ne_zero p)
    (h.comp p h'), fderiv_comp _ h h', add_apply, smul_apply, smul_apply,
    smul_eq_mul,smul_eq_mul,ContinuousLinearMap.comp_apply,scale_derivative,Function.comp_apply]

theorem coneFlux_long (he : ContDiffAt ℝ 1 e (cone L p))
    (hJ : ContDiffAt ℝ 1 (J 0) (cone L p)) :
    fderiv ℝ (coneFlux L e J 0) p (space 0) =
      scale L p * fderiv ℝ (J 0) (cone L p) (space 0) +
      tilt L p * (scale L p * fderiv ℝ e (cone L p) (space 0)) +
      e (cone L p) * (1/L) := by
  have h := he.differentiableAt one_ne_zero
  have h' := (regular_cone L).differentiable one_ne_zero p
  have h₁ := hJ.differentiableAt one_ne_zero
  have h₂ := (regular_tilt L).differentiable one_ne_zero p
  rw [coneFlux, ite_eq_left rfl, fderiv_add (h₁.comp p h') (h₂.mul (h.comp p h')),
    fderiv_mul h₂ (h.comp p h'), fderiv_comp _ h h', fderiv_comp _ h₁ h',
    add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, tilt_derivative,
    Function.comp_apply, cone_long, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show (space 0).2 0 = 1 by simp [space], add_assoc]

theorem coneFlux_angular {i : Axis} (hi : i ≠ 0)
    (hJ : ContDiffAt ℝ 1 (J i) (cone L p)) :
    fderiv ℝ (coneFlux L e J i) p (space i) =
      scale L p * fderiv ℝ (J i) (cone L p) (space i) := by
  rw [coneFlux, ite_eq_right hi, coneEnergy_derivative hJ, cone_angular hi]
  simp [space]

theorem cone_divergence (he : ContDiffAt ℝ 1 e (cone L p))
    (hJ : ∀ j, ContDiffAt ℝ 1 (J j) (cone L p)) :
    divergence (coneEnergy L e) (coneFlux L e J) p =
      scale L p * divergence e J (cone L p) := by
  unfold divergence
  rw [coneEnergy_derivative he,cone_time,map_add,map_smul,smul_eq_mul,
    Fin.sum_univ_succ,Fin.sum_univ_succ (n := 2),coneFlux_long he (hJ 0)]
  simp_rw [fun i : Fin 2 => coneFlux_angular (e := e) (Fin.succ_ne_zero i) (hJ i.succ)]
  rw [← Finset.mul_sum, show time.1 = 1 from rfl]
  ring

end Propagation

end NullPenrose.Characteristic.Quasilinear
