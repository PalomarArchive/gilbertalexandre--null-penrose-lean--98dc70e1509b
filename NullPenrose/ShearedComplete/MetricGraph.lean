module

public import NullPenrose.ShearedComplete.MetricEndpoint

/-!
# Graph curvature and divergence from the physical radius and connection

All differentiations use the original metric, connection and graph.
Auxiliary positive extensions agree near the points where a logarithm
or reciprocal is differentiated.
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


lemma lapS_near {f g : V3 → ℝ} {θ φ : ℝ} (h : f =ᶠ[𝓝 (nVec θ φ)] g) :
    lapS f θ φ = lapS g θ φ := by
  have hg : grad f =ᶠ[𝓝 (nVec θ φ)] grad g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    ext i
    exact congrArg (fun D : V3 →L[ℝ] ℝ => D (Pi.single i 1)) hy
  rw [lapS,lapS,divS,divS,hg.fderiv_eq (𝕜 := ℝ),hg.eq_of_nhds]

lemma lapS_sphere {f g : V3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : ∀ θ φ, f (nVec θ φ) = g (nVec θ φ)) (θ φ : ℝ) : lapS f θ φ = lapS g θ φ := by
  rw [lapS_div hf,lapS_div hg]
  exact divS_congr_S2 (contDiff_tgrad hf) (contDiff_tgrad hg)
    (tgrad_congr_S2 (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) he) _ _

namespace ScreenMetric

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))

def rawKg (θ φ : ℝ) : ℝ := (1 - lapS (fun x => Real.log (S.R x)) θ φ) / S.R (nVec θ φ) ^ 2

lemma radius_near : ∃ r : V3 → ℝ, ContDiff ℝ 2 r ∧ (∀ x, 0 < r x) ∧
    ∀ x ∈ S2, r =ᶠ[𝓝 x] S.R :=
  positive_near isCompact_S2 ⟨nVec 0 0,nVec_dot_self _ _⟩ (k := 2) S.size S.hR

lemma graph_curvature (θ φ : ℝ) :
    (S.induced W e p hW he hp hd hp₀).fitted.Kg θ φ = S.rawKg θ φ := by
  obtain ⟨r,hr,hrp,hrg⟩ := S.radius_near
  let P := S.induced W e p hW he hp hd hp₀
  let G := P.fitted
  have hR : ContDiff ℝ 2 G.R := P.fitted_smooth.R_C2
  have he : ∀ a b, Real.log (G.R (nVec a b)) = Real.log (r (nVec a b)) :=
    fun a b => congrArg _ ((S.induced_size W e p hW he hp hd hp₀ a b).trans
      (hrg _ (nVec_dot_self a b)).eq_of_nhds.symm)
  have hlog : (fun x => Real.log (r x)) =ᶠ[𝓝 (nVec θ φ)] (fun x => Real.log (S.R x)) :=
    (hrg _ (nVec_dot_self θ φ)).fun_comp Real.log
  have hL := lapS_sphere (hR.log (fun x => (G.R_pos x).ne'))
    (hr.log (fun x => (hrp x).ne')) he θ φ
  rw [P.fitted_smooth.Kg_eq,rawKg,S.induced_size,hL,lapS_near hlog]


include hW in
lemma extend_Z :
    ∃ A : V3 → V3, ContDiff ℝ 1 A ∧ ∀ x ∈ S2, A =ᶠ[𝓝 x] S.rawZ W := by
  obtain ⟨r,hr,hrp,hrg⟩ := S.radius_near
  let A := fun x => tproj x (W (S.T x,x)) -
    (1/(2*r x ^ 2)) • tproj x (dual (radial S.q (S.T x,x)) (tgrad S.T x)) +
    (1/r x) • tgrad S.R x
  have hT : ContDiff ℝ 1 (fun x => (S.T x,x)) :=
    (S.time.of_le (by norm_num)).prodMk contDiff_id
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have hn : ContDiff ℝ 1 (fun x => 1/(2*r x ^ 2)) :=
    contDiff_const.div (contDiff_const.mul (hr1.pow 2))
      fun x => mul_ne_zero two_ne_zero (pow_ne_zero _ (hrp x).ne')
  have hm := (radial_C1 (S.smooth.of_le (by norm_num))).comp hT
  have hk := contDiff_tgrad (S.time.of_le (by norm_num))
  refine ⟨A, ((contDiff_tproj contDiff_id (hW.comp hT)).sub
    (hn.smul (contDiff_tproj contDiff_id ((smooth_dual hm).clm_apply hk)))).add
      ((contDiff_const.div hr1 (fun x => (hrp x).ne')).smul (contDiff_tgrad S.size)),?_⟩
  intro x hx
  filter_upwards [hrg _ hx] with y hy
  simp only [A,rawZ,hy]

lemma graph_divergence (θ φ : ℝ) :
    divS (S.induced W e p hW he hp hd hp₀).fitted.Z θ φ = divS (S.rawZ W) θ φ := by
  obtain ⟨A,hA,hg⟩ := S.extend_Z W hW
  let P := S.induced W e p hW he hp hd hp₀
  have hZ : ContDiff ℝ 1 P.fitted.Z := FittedMomentumCone.Z_C1 P.fitted_smooth
  have he : ∀ a b, P.fitted.Z (nVec a b) = A (nVec a b) :=
    fun a b => (S.graph_connection W e p hW he hp hd hp₀ (a,b)).trans
      (hg _ (nVec_dot_self a b)).eq_of_nhds.symm
  rw [divS_congr_S2 hZ hA he,divS,divS,(hg _ (nVec_dot_self θ φ)).fderiv_eq (𝕜 := ℝ)]

end ScreenMetric


end

end NullPenrose.ShearedFit
