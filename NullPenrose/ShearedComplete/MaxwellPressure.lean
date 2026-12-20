module

public import NullPenrose.ShearedComplete.MaxwellRest
public import NullPenrose.ShearedComplete.RestPressure

/-!
# The charged transverse pressure in the original affine sky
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



namespace RN.Maxwell

open Gauge NullPenrose.ChargedPenrose

def coulombTrace (ν u b2 c s : ℝ) : ℝ :=
  affineTrace ν u b2 s + c^2 * (1/u - 1/(s+u))

lemma coulombTrace_zero (ν u b2 c : ℝ) : coulombTrace ν u b2 c 0 = 0 := by
  simp [coulombTrace,affineTrace_zero]

lemma coulombTrace_deriv (ν u b2 c s : ℝ) (hu : 0 < u) (hs : 0 ≤ s) :
    HasDerivAt (coulombTrace ν u b2 c)
      (-1 + (u/(s+u))^2*b2 - 3*ν*(s+u)^2 + c^2/(s+u)^2) s := by
  have hr := add_pos_of_nonneg_of_pos hs hu
  have hd := (hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_id' s).add_const u) hr.ne'
  refine ((affineTrace_deriv ν u b2 s hu hs).add
    ((hd.const_sub (1/u)).const_mul (c^2))).congr_deriv ?_
  ring

namespace Field.Rest

variable {S : Physical} {D : Field} {O : Observer} (h : D.Rest S O)
include h

def vacuum (h : D.Rest S O) : Physical where
  toPolar := S.toPolar
  W := S.W
  Jm := S.Jm
  e _ _ := 0
  p := S.p
  hW := S.hW
  he := continuous_const
  hpc := S.hpc
  hp := S.hp
  cone := by
    intro ω t ht
    have hh := (S.cone ω t ht).2
    rw [h.saturation.density ω ht.1] at hh ⊢
    exact ⟨le_rfl,by simpa only [mul_zero,zero_mul] using hh⟩
  momentum := S.momentum

lemma vacuum_rest : h.vacuum.Rest O :=
  ⟨h.saturation,h.delay,h.pressure,h.connection,fun _ _ _ _ => rfl⟩

lemma cross (ω : Angle) (ν : ℝ) {s : ℝ} (hs : s ∈ Ico 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    S.fitted.cross ν s ω.1 ω.2 =
      -1 + (S.u x / (s+S.u x))^2 * (O.b x ⬝ᵥ O.b x) - 3 * ν * (s+S.u x)^2 +
        (D.totalCharge S / O.f x ^ 2)^2 / (s+S.u x)^2 := by
  dsimp only
  have hm := Ico_subset_Icc_self hs
  let x := nVec ω.1 ω.2
  have hx := nVec_dot_self ω.1 ω.2
  have ht := hs.2.le.trans (S.graph ω).le
  have he : S.fitted.innerMatter s ω.1 ω.2 =
      (D.totalCharge S / (O.f x * (s+S.u x))^2)^2 := by
    rw [S.fitted.innerMatter_eq _ _ ⟨hs.1,ht⟩]
    exact (ite_eq_left ht).trans (h.energy _ hx s ⟨hs.1,ht⟩)
  have hv : h.vacuum.fitted.innerMatter s ω.1 ω.2 = 0 := by
    rw [h.vacuum.fitted.innerMatter_eq _ _ ⟨hs.1,ht⟩]
    exact (ite_eq_left ht).trans rfl
  have hp : 0 < s + S.u x := add_pos_of_nonneg_of_pos hs.1 (S.upos x hx)
  have hr : S.fitted.rad s ω.1 ω.2 = s + S.u x := h.vacuum_rest.level_radius ω hm
  have h₀ : h.vacuum.fitted.rad s ω.1 ω.2 = s + S.u x := hr
  have hg : h.vacuum.fitted.gauss s ω.1 ω.2 = S.fitted.gauss s ω.1 ω.2 := rfl
  have hd : h.vacuum.fitted.divergence h.vacuum.fitted.torsion s ω.1 ω.2 =
      S.fitted.divergence S.fitted.torsion s ω.1 ω.2 := rfl
  have hw : h.vacuum.fitted.square h.vacuum.fitted.torsion s ω.1 ω.2 =
      S.fitted.square S.fitted.torsion s ω.1 ω.2 := rfl
  have hc := h.vacuum_rest.cross ω ν hs
  dsimp only at hc
  change _ = -1 + (S.u x / (s + S.u x))^2 * (O.b x ⬝ᵥ O.b x) - 3 * ν * (s + S.u x)^2 + _
  rw [← show h.vacuum.fitted.cross ν s ω.1 ω.2 =
    -1 + (S.u x / (s + S.u x))^2 * (O.b x ⬝ᵥ O.b x) - 3 * ν * (s + S.u x)^2 from hc]
  rw [FittedMomentumCone.cross,FittedMomentumCone.cross,he,hv,hr,h₀,hg,hd,hw]
  have hf := O.fpos x
  change _ = _ + (D.totalCharge S / O.f x ^ 2)^2 / (s+S.u x)^2
  field_simp
  ring

theorem scaled_pressure (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    S.fitted.scaledPressure ν s ω.1 ω.2 = coulombTrace ν (S.u x) (O.b x ⬝ᵥ O.b x) (D.totalCharge S / O.f x ^ 2) s := by
  dsimp only
  let x := nVec ω.1 ω.2
  let f := coulombTrace ν (S.u x) (O.b x ⬝ᵥ O.b x) (D.totalCharge S / O.f x ^ 2)
  let g := fun t => S.fitted.cross ν t ω.1 ω.2
  have hu := S.upos x (nVec_dot_self _ _)
  have hf : ContinuousOn f (Icc 0 s) :=
    continuousOn_of_forall_continuousAt fun t ht =>
      (coulombTrace_deriv ν (S.u x) _ _ t hu ht.1).continuousAt
  have hg : Continuous g :=
    Continuous.comp (g := fun z : ℝ × ℝ × ℝ => S.fitted.cross ν z.1 z.2.1 z.2.2)
      (f := fun t => (t,ω)) (FittedMomentumCone.cross_cont (K := S.fitted) S.fitted_smooth ν)
      (continuous_id.prodMk (continuous_const (y := ω)))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt f (g t) t :=
    (coulombTrace_deriv ν (S.u x) _ _ t hu ht.1.le).congr_deriv
      (h.cross ω ν ⟨ht.1.le,ht.2.trans_le hs.2⟩).symm
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf hd
    (hg.intervalIntegrable 0 s)
  have hz : f 0 = 0 := coulombTrace_zero _ _ _ _
  rw [FittedMomentumCone.scaledPressure,show S.fitted.p (nVec ω.1 ω.2) = 0 from
    h.pressure _ (nVec_dot_self _ _),mul_zero,zero_add]
  exact he.trans (by rw [hz,sub_zero])

theorem pressure_formula (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let x := nVec ω.1 ω.2
    S.fitted.levelP ν s ω.1 ω.2 =
      coulombTrace ν (S.u x) (O.b x ⬝ᵥ O.b x) (D.totalCharge S / O.f x ^ 2) s / (s+S.u x)^2 := by
  dsimp only
  have hr : S.fitted.rad s ω.1 ω.2 = s + S.u (nVec ω.1 ω.2) := h.vacuum_rest.level_radius ω hs
  rw [FittedMomentumCone.levelP,h.scaled_pressure ν ω hs,hr]

end Field.Rest

end RN.Maxwell


end

end NullPenrose.ShearedFit
