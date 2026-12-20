module

public import NullPenrose.Uniformization.GlobalRotation

/-!
# Regularity of the projected elliptic system

The inverse on the constrained Hilbert subspace depends smoothly on
the matrix and right hand side. Applying it to simultaneously rotated
coefficients gives an ambient extension of the orbit. This proves
classical regularity without assuming estimates for the unknown field.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



def transpose : End3 →L[ℝ] End3 :=
  LinearMap.toContinuousLinearMap {
    toFun A := ContinuousLinearMap.pi (fun i => dotLV (A (basis i)))
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro v
      ext i
      exact add_dotProduct (A (basis i)) (B (basis i)) v
    map_smul' c A := by
      apply ContinuousLinearMap.ext
      intro v
      ext i
      exact smul_dotProduct c (A (basis i)) v }

lemma transpose_apply (A : End3) (v : V3) (i : Fin 3) :
    transpose A v i = A (basis i) ⬝ᵥ v := rfl

lemma transpose_dot (A : End3) (u v : V3) : transpose A u ⬝ᵥ v = u ⬝ᵥ A v := by
  calc
    _ = ∑ i, v i * (A (basis i) ⬝ᵥ u) := by
      rw [dotProduct_comm]
      rfl
    _ = (∑ i, v i • A (basis i)) ⬝ᵥ u := by
      rw [sum_dotProduct]
      simp only [smul_dotProduct,smul_eq_mul]
    _ = _ := by
      simp only [← map_smul, ← map_sum,basis_decomp]
      rw [dotProduct_comm]

lemma transpose_rot (T : SkyRot) : transpose T.R = T.Rinv := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  rw [transpose_apply,dotProduct_comm,← adjoint]
  simp [basis,dotProduct_single]

def fixed : End3 →L[ℝ] Tensor :=
  LinearMap.toContinuousLinearMap {
    toFun A := ⟨fun _ => A, continuous_const⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def coefficient (A : V3 → End3) (ha : Continuous A) (R : End3) : Tensor :=
  fixed (transpose R) * resample A ha R * fixed R

lemma coefficient_smooth {A : V3 → End3} {k : ℕ} (ha : ContDiff ℝ k A) :
    ContDiff ℝ k (coefficient A ha.continuous) := by
  have hf : ContDiff ℝ k fixed := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := End3) (F := Tensor) fixed
  refine ContDiff.mul (𝕜 := ℝ) (𝔸 := Tensor) (n := k) ?_ hf
  exact ContDiff.mul (𝕜 := ℝ) (𝔸 := Tensor) (n := k) (hf.comp transpose.contDiff)
    (resample_smooth ha)

def sampled (b : V3 → V3) (hb : Continuous b) (R : End3) : Vec :=
  ContinuousMap.toLp 2 skyMeasure ℝ
    (resample (CK.lift ∘ b) (CK.lift.continuous.comp hb) R)

lemma sampled_smooth {b : V3 → V3} {k : ℕ} (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (sampled b hb.continuous) := by
  have h₁ := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := k)
    (E := C(Sph,Fit.E3)) (F := Vec) (ContinuousMap.toLp 2 skyMeasure ℝ)
  exact h₁.comp (resample_smooth (CK.lift.contDiff.comp hb))

lemma sampled_apply {b : V3 → V3} (hb : Continuous b) (R : End3) :
    ∀ᵐ x ∂skyMeasure, sampled b hb R x = CK.lift (b (R (pt x))) :=
  ContinuousMap.coeFn_toLp skyMeasure
    (resample (CK.lift ∘ b) (CK.lift.continuous.comp hb) R)


lemma fixed_smooth {k : ℕ} : ContDiff ℝ k fixed :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := End3) (F := Tensor) fixed

lemma mult_smooth {k : ℕ} : ContDiff ℝ k mult :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Tensor) (F := Vec →L[ℝ] Vec) mult

def forcing (b : V3 → V3) (hb : Continuous b) (R : End3) : Vec :=
  mult (fixed (transpose R)) (sampled b hb R)

lemma forcing_smooth {b : V3 → V3} {k : ℕ} (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (forcing b hb.continuous) :=
  (mult_smooth.comp (fixed_smooth.comp transpose.contDiff)).clm_apply (sampled_smooth hb)

lemma coefficient_rot {A : V3 → End3} (ha : Continuous A) (T : SkyRot) :
    coefficient A ha T.R = pullTensor T (resample A ha identity.R) := by
  rw [coefficient,transpose_rot]
  rfl

lemma forcing_rot {b : V3 → V3} (hb : Continuous b) (T : SkyRot) :
    forcing b hb T.R = pull T (sampled b hb identity.R) := by
  apply Lp.ext
  filter_upwards [mult_apply (fixed (transpose T.R)) (sampled b hb T.R),
    sampled_apply hb T.R,pull_ae T (sampled b hb identity.R),
    T.hmp.quasiMeasurePreserving.ae (sampled_apply hb identity.R)] with x h₁ h₂ h₃ h₄
  rw [forcing,h₁,h₂,h₃,h₄,transpose_rot]
  rfl

section Solve

variable {Z : Submodule ℝ Vec} [CompleteSpace Z] {A : V3 → End3} {b : V3 → V3}

/-- Ambient orbit of the solution after undoing the change of frame. -/
def translated (Z : Submodule ℝ Vec) [CompleteSpace Z] (ha : Continuous A) (hb : Continuous b)
    (R : End3) : Vec :=
  mult (fixed R) (solution Z (coefficient A ha R) (forcing b hb R))

lemma translated_smooth {k : ℕ} (ha : ContDiff ℝ k A) (hb : ContDiff ℝ k b)
    (h : Positive (resample A ha.continuous identity.R))
    (T : SkyRot) : ContDiffAt ℝ k (translated Z ha.continuous hb.continuous) T.R := by
  have h₁ : Positive (coefficient A ha.continuous T.R) := by
    rw [coefficient_rot]
    exact h.pullTensor T
  have h₂ := (solution_smooth Z (k := k) (b := forcing b hb.continuous T.R) h₁).comp T.R
    ((coefficient_smooth ha).prodMk (forcing_smooth hb)).contDiffAt
  have h₃ := (Z.subtypeL.contDiff (n := k)).contDiffAt.comp T.R h₂
  exact (mult_smooth.comp fixed_smooth).contDiffAt.clm_apply h₃

def read (i : Fin 3) : Vec →L[ℝ] Hilbert :=
  ((coord i).comp ofLpL).compLpL 2 skyMeasure

lemma read_apply (i : Fin 3) (u : Vec) :
    ∀ᵐ x ∂skyMeasure, read i u x = ofLpL (u x) i :=
  ((coord i).comp ofLpL).coeFn_compLp _

lemma translated_orbit (hZ : Stable Z) (ha : Continuous A) (hb : Continuous b)
    (h : Positive (resample A ha identity.R)) (i : Fin 3) :
    Orbit (read i (solution Z (resample A ha identity.R) (sampled b hb identity.R)))
      (read i ∘ translated Z ha hb) := by
  intro T
  let u : Vec := solution Z (resample A ha identity.R) (sampled b hb identity.R)
  have he : translated Z ha hb T.R = mult (fixed T.R) (pull T u) := by
    rw [translated,coefficient_rot,forcing_rot,hZ.rotate h]
  rw [comp_apply,he]
  filter_upwards [read_apply i (mult (fixed T.R) (pull T u)),mult_apply (fixed T.R) (pull T u),
    pull_ae T u,T.hmp.quasiMeasurePreserving.ae (read_apply i u)] with x hx hy hz hw
  change read i (mult (fixed T.R) (pull T u)) x = read i u (T.map x)
  rw [hx,hy,hz,hw]
  change T.R (T.Rinv (ofLpL (u (T.map x)))) i = _
  rw [T.hinv]

theorem solution_regular {k : ℕ} (hZ : Stable Z) (ha : ContDiff ℝ (k+2 : ℕ) A)
    (hb : ContDiff ℝ (k+2 : ℕ) b) (h : Positive (resample A ha.continuous identity.R)) :
    ∃ X : V3 → V3, ContDiff ℝ k X ∧ ∀ᵐ x ∂skyMeasure,
      ofLpL ((solution Z (resample A ha.continuous identity.R)
        (sampled b hb.continuous identity.R) : Vec) x) = X (pt x) := by
  let u : Vec := solution Z (resample A ha.continuous identity.R)
    (sampled b hb.continuous identity.R)
  have hg (i : Fin 3) : ∃ φ : V3 → ℝ, ContDiff ℝ k φ ∧
      ∀ᵐ x ∂skyMeasure, ofLpL (u x) i = φ (pt x) := by
    let F := translated Z ha.continuous hb.continuous
    have hs (T : SkyRot) : ContDiffAt ℝ (k+2 : ℕ) (read i ∘ F) T.R :=
      (read i).contDiff.contDiffAt.comp _ (translated_smooth ha hb h T)
    obtain ⟨φ,hφ,he⟩ := (translated_orbit hZ ha.continuous hb.continuous h i).regular hs
    refine ⟨φ,hφ,?_⟩
    filter_upwards [he,read_apply i u] with x hx hy
    exact hy.symm.trans hx
  choose φ hφ he using hg
  refine ⟨fun v i => φ i v, contDiff_pi.mpr hφ, ?_⟩
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact funext hx

end Solve

end

end NullPenrose.Uniformization.Global
