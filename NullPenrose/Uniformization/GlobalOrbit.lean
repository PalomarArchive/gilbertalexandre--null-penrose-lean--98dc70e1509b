module

public import NullPenrose.Uniformization.GlobalRepresentative
public import NullPenrose.Uniformization.CKAverage
public import NullPenrose.Uniformization.FGFlow

/-!
# Rotating a scalar distribution

Testing against a simultaneously rotated smooth function turns
strong differentiability of the L² orbit into the two weak
integration-by-parts identities defining the spherical Laplacian.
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



/-- Matrix with prescribed columns, as a continuous linear construction. -/
def columns : (Fin 3 → V3) →L[ℝ] End3 :=
  ∑ i, (ContinuousLinearMap.smulRightL ℝ V3 V3 (coord i)).comp (ContinuousLinearMap.proj i)

lemma columns_apply (M : Fin 3 → V3) (u : V3) : columns M u = ∑ i, u i • M i := by
  simp only [columns, sum_apply]
  rfl

lemma columns_eq (A : End3) : columns (fun i => A (basis i)) = A := by
  apply ContinuousLinearMap.ext
  intro u
  rw [columns_apply]
  simp only [← map_smul,← map_sum,basis_decomp]

lemma rotation_deriv (i : Fin 3) : HasDerivAt (rotFam i).R (axis i) 0 := by
  let M (t : ℝ) (j : Fin 3) := (rotFam i).R t (basis j)
  have h : HasDerivAt M (fun j => axis i (basis j)) 0 := by
    refine hasDerivAt_pi.mpr fun j => ?_
    simpa only [(rotFam i).hR0] using (rotFam i).hR 0 (basis j)
  convert columns.hasFDerivAt.comp_hasDerivAt 0 h using 1
  · exact funext fun t => (columns_eq _).symm
  · exact (columns_eq _).symm

lemma frame_deriv (T : SkyRot) (i : Fin 3) :
    HasDerivAt (fun t => (T.comp (.ofFam (rotFam i) t)).R)
      (T.R.comp (axis i)) 0 := by
  have h := (hasDerivAt_const (0:ℝ) T.R).clm_comp (rotation_deriv i)
  rw [ContinuousLinearMap.zero_comp, zero_add] at h
  exact h

/-- Simultaneous change of argument of a continuous profile. -/
def resample {E : Type} [NormedAddCommGroup E] (f : V3 → E) (hf : Continuous f)
    (A : End3) : C(Sph,E) :=
  ⟨fun x => f (A (pt x)), hf.comp (A.continuous.comp continuous_pt)⟩

lemma resample_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V3 → E} {k : ℕ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (resample f hf.continuous) := by
  let L : End3 →L[ℝ] C(Sph,V3) :=
    LinearMap.toContinuousLinearMap {
      toFun A := ⟨fun x => A (pt x), A.continuous.comp continuous_pt⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (FG.Flow.postcomp (K := Sph) (f := ⟨f,hf.continuous⟩) hf).comp L.contDiff

lemma test_deriv (φ : Smooth) (i : Fin 3) :
    HasDerivAt (fun t => resample φ.val φ.c1.continuous ((rotFam i).R t))
      (φ.rotate i).sf 0 := by
  have hd := rotation_deriv i
  have hs := resample_smooth (k := 1) (f := φ.val) (by simpa using φ.c1)
  have h := (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  refine h.congr_deriv ?_
  ext x
  have h₀ := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0 h
  have h₁ := (rotFam i).hR 0 (pt x)
  rw [(rotFam i).hR0] at h₁
  have h₂ := (φ.c1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 h₁
  rw [(rotFam i).hR0] at h₂
  exact h₀.unique h₂

def turn (i : Fin 3) (F : End3 → Hilbert) (A : End3) : Hilbert :=
  fderiv ℝ F A (A.comp (axis i))

def casimir (F : End3 → Hilbert) (A : End3) : Hilbert :=
  ∑ i, turn i (turn i F) A

lemma frame_zero (T : SkyRot) (i : Fin 3) : (T.comp (.ofFam (rotFam i) 0)).R = T.R := by
  apply ContinuousLinearMap.ext
  intro v
  change T.R ((rotFam i).R 0 v) = _
  rw [(rotFam i).hR0]

lemma turn_smooth {F : End3 → Hilbert} {k : ℕ} {A : End3} (i : Fin 3)
    (hF : ContDiffAt ℝ (k+1 : ℕ) F A) : ContDiffAt ℝ k (turn i F) A :=
  (hF.fderiv_right (by rw [Nat.cast_succ])).clm_apply (contDiffAt_id.clm_comp contDiffAt_const)

lemma casimir_smooth {F : End3 → Hilbert} {k : ℕ} {A : End3}
    (hF : ContDiffAt ℝ (k+2 : ℕ) F A) : ContDiffAt ℝ k (casimir F) A := by
  exact ContDiffAt.sum (fun i _ => turn_smooth i (turn_smooth i hF))

lemma turn_deriv {F : End3 → Hilbert} {T : SkyRot} (i : Fin 3)
    (hF : DifferentiableAt ℝ F T.R) :
    HasDerivAt (fun t => F (T.comp (.ofFam (rotFam i) t)).R) (turn i F T.R) 0 := by
  have hd : DifferentiableAt ℝ F (T.comp (.ofFam (rotFam i) 0)).R := by rw [frame_zero]; exact hF
  have he := hd.hasFDerivAt.comp_hasDerivAt 0 (frame_deriv T i)
  simp only [frame_zero] at he
  exact he

/-- Only the values of the extension on genuine rotations matter. -/
def Orbit (f : Hilbert) (F : End3 → Hilbert) : Prop :=
  ∀ T : SkyRot, (F T.R : Sph → ℝ) =ᵐ[skyMeasure] f ∘ T.map

namespace Orbit

variable {f : Hilbert} {F : End3 → Hilbert} (h : Orbit f F)

include h

lemma invariant (T S : SkyRot) (φ : SF) :
    ⟪F (T.comp S).R, incl (φ.comp ⟨S.map,S.continuous_map⟩)⟫ = ⟪F T.R, incl φ⟫ := by
  rw [L2.inner_def,L2.inner_def, ← S.integral_comp
    (fun x => inner ℝ (F T.R x) (incl φ x))]
  refine integral_congr_ae ?_
  filter_upwards [h (T.comp S), incl_ae (φ.comp ⟨S.map,S.continuous_map⟩),
    S.hmp.quasiMeasurePreserving.ae (h T),
    S.hmp.quasiMeasurePreserving.ae (incl_ae φ)] with x h₁ h₂ h₃ h₄
  change inner ℝ (F (T.comp S).R x) _ = inner ℝ (F T.R (S.map x)) (incl φ (S.map x))
  rw [h₁,h₂,h₃,h₄]
  rfl

lemma first (T : SkyRot) (i : Fin 3) (φ : Smooth) (hF : DifferentiableAt ℝ F T.R) :
    ⟪turn i F T.R, incl φ.sf⟫ = -⟪F T.R, incl (φ.rotate i).sf⟫ := by
  have ha := (turn_deriv i hF).inner ℝ
    (incl.hasFDerivAt.comp_hasDerivAt 0 (test_deriv φ i))
  have he (t : ℝ) :
      ⟪F (T.comp (.ofFam (rotFam i) t)).R,
        incl (resample φ.val φ.c1.continuous ((rotFam i).R t))⟫ = ⟪F T.R,incl φ.sf⟫ :=
    h.invariant T (.ofFam (rotFam i) t) φ.sf
  have hn : resample φ.val φ.c1.continuous ((rotFam i).R 0) = φ.sf := by
    ext x
    change φ.val ((rotFam i).R 0 (pt x)) = φ.val (pt x)
    rw [(rotFam i).hR0]
  simp only [comp_apply, he,hn,frame_zero] at ha
  exact eq_neg_of_add_eq_zero_right (ha.unique (hasDerivAt_const _ _))


lemma second (T : SkyRot) (i : Fin 3) (φ : Smooth)
    (hF : ∀ Q : SkyRot, ContDiffAt ℝ 2 F Q.R) :
    ⟪turn i (turn i F) T.R, incl φ.sf⟫ = ⟪F T.R, incl ((φ.rotate i).rotate i).sf⟫ := by
  have hd (Q : SkyRot) : DifferentiableAt ℝ F Q.R := (hF Q).differentiableAt (by norm_num)
  have he (t : ℝ) := h.first (T.comp (.ofFam (rotFam i) t)) i φ (hd _)
  have hi : ContDiffAt ℝ (1 + 1 : ℕ) F T.R := by simpa using hF T
  have h₁ := (turn_deriv (T := T) i ((turn_smooth i hi).differentiableAt (by simp))).inner ℝ
    (hasDerivAt_const (0:ℝ) (incl φ.sf))
  have h₂ := ((turn_deriv i (hd T)).inner ℝ
    (hasDerivAt_const (0:ℝ) (incl (φ.rotate i).sf))).neg
  simp only [he,inner_zero_right,zero_add] at h₁
  simp only [inner_zero_right,zero_add] at h₂
  rw [h₁.unique h₂, h.first T _ _ (hd T),neg_neg]

theorem weakLap (T : SkyRot) (hF : ∀ Q : SkyRot, ContDiffAt ℝ 2 F Q.R) :
    WeakLap (F T.R) (casimir F T.R) := by
  intro φ
  rw [casimir,sum_inner]
  exact Finset.sum_congr rfl fun i _ => h.second T i φ hF

end Orbit

end

end NullPenrose.Uniformization.Global
