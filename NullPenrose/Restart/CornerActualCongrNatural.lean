module

public import NullPenrose.Restart.CornerActualCongrTransport
public import NullPenrose.Restart.CornerActualCongrNormal

/-!
# Coordinate independence of the transverse geodesics and their opposite normals
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Chart.TransverseFamily

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat pair)
open Matrix
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature

variable {g g' : Spacetime → Mat} {Φ : Spacetime → Spacetime}
    {D D' : Set Spacetime} {X N T X' N' T' : Plane → Spacetime}
    {Γ V L Γ' V' L' : ℝ × Plane → Spacetime} {x y : Plane}
    {K K' : Set Plane} {ε ε' δ δ' : ℝ} {I : Set ℝ} {α : Plane → Plane}

namespace Family

/-- On the known side one needs the isometry germ only off the cut.
The C¹ transformed phase curve obeys the equation up to the corner
by continuity, even if the chosen smooth extensions beyond it differ. -/
theorem natural (h : Family g D X N K Γ V ε) (h' : Family g' D' X' N' K' Γ' V' ε')
    (hI : IsPreconnected I) (h₀ : 0 ∈ I)
    (he : I ⊆ Ioo (-ε) ε) (he' : I ⊆ Ioo (-ε') ε')
    (hx : x ∈ K) (hy : y ∈ K') (hX : X' y = Φ (X x))
    (hN : N' y = fderiv ℝ Φ (X x) (N x))
    (hφ : ContDiffAt ℝ 3 Φ (X x)) (hr : Gauge.Regular g' (X' y))
    (hc : ∀ t ∈ I, t ≠ 0 → Rechart.Change Φ g g' (Γ (t,x)))
    (t : ℝ) (ht : t ∈ I) :
    Γ' (t,y) = Φ (Γ (t,x)) ∧ V' (t,y) = fderiv ℝ Φ (Γ (t,x)) (V (t,x)) := by
  let A := lift Φ ∘ phase Γ V x
  have ha : A 0 = phase Γ' V' y 0 := by
    simp only [A,lift,Function.comp_apply,phase,h.initial _ hx,h.velocity _ hx,
      h'.initial _ hy,h'.velocity _ hy,hX,hN]
  have hm : ContDiffAt ℝ 1 (phase Γ V x) 0 :=
    ((((h.smooth _ (he h₀) _ hx).prodMk (h.regular _ (he h₀) _ hx)).of_le (by simp)).comp 0
      (contDiffAt_id.prodMk contDiffAt_const))
  have hA : ContDiffAt ℝ 1 A 0 := by
    exact (lift_regular (p := Γ (0,x)) (v := V (0,x))
      (by rwa [h.initial x hx] : ContDiffAt ℝ 3 Φ _)).comp 0 hm
  have hd (s : ℝ) (hs : s ∈ I) (h0 : s ≠ 0) :
      HasDerivAt A (rawSpray g' (A s)) s :=
    lift_deriv (γ := fun t => Γ (t,x)) (W := fun t => V (t,x)) (hc s hs h0)
      (h.tangent s (he hs) x hx) (h.geodesic s (he hs) x hx)
  have hj (s : ℝ) (hs : s ∈ I) : ContDiffAt ℝ 1 (rawSpray g') (A s) := by
    by_cases hh : s = 0
    · subst s
      rw [ha,phase,h'.initial y hy]
      exact rawSpray_regular hr
    exact rawSpray_regular (hc _ hs hh).target
  have hu := unique_path_except_initial hd (fun s hs => h'.phase_deriv hy s (he' hs))
    hI hj hA h₀ ha t ht
  exact ⟨congrArg Prod.fst hu.symm,congrArg Prod.snd hu.symm⟩

end Family


theorem fixed_time_deriv {t : ℝ} (hΓ : DifferentiableAt ℝ Γ (t,x)) :
    HasFDerivAt (fun z => Γ (t,z)) (screenMap Γ (t,x)) x := by
  have hi : HasFDerivAt (fun z => (t,z)) (ContinuousLinearMap.inr ℝ ℝ Plane) x :=
    (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x)
  exact hΓ.hasFDerivAt.comp x hi

theorem screenMap_natural {t : ℝ}
    (hΓ : DifferentiableAt ℝ Γ (t,x)) (hΓ' : DifferentiableAt ℝ Γ' (t,α x))
    (ha : DifferentiableAt ℝ α x) (hφ : DifferentiableAt ℝ Φ (Γ (t,x)))
    (he : ∀ᶠ z in 𝓝 x, Γ' (t,α z) = Φ (Γ (t,z))) (w : Plane) :
    screenMap Γ' (t,α x) (fderiv ℝ α x w) =
      fderiv ℝ Φ (Γ (t,x)) (screenMap Γ (t,x) w) := by
  have h₁ := (fixed_time_deriv hΓ').comp x ha.hasFDerivAt
  have h₂ := hφ.hasFDerivAt.comp x (fixed_time_deriv hΓ)
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) w

/-- With the cut fixed and the affine generator transformed, the second
normalized null normal is forced by pointwise uniqueness. -/
theorem Opposite.natural (h : Opposite g Γ V T K L δ)
    (h' : Opposite g' Γ' V' T' K' L' δ')
    (t : ℝ) (ht : t ∈ Ioo (-δ) δ) (ht' : t ∈ Ioo (-δ') δ')
    (hx : x ∈ K) (hy : α x ∈ K')
    (hΓ : DifferentiableAt ℝ Γ (t,x)) (hΓ' : DifferentiableAt ℝ Γ' (t,α x))
    (ha : DifferentiableAt ℝ α x) (hs : Surjective (fderiv ℝ α x))
    (hφ : DifferentiableAt ℝ Φ (Γ (t,x)))
    (hg : g (Γ (t,x)) = Rechart.pull (jacMat Φ (Γ (t,x))) (g' (Φ (Γ (t,x)))))
    (he : ∀ᶠ z in 𝓝 x, Γ' (t,α z) = Φ (Γ (t,z)))
    (hv : V' (t,α x) = fderiv ℝ Φ (Γ (t,x)) (V (t,x))) :
    L' (t,α x) = fderiv ℝ Φ (Γ (t,x)) (L (t,x)) := by
  apply Eq.symm
  apply h'.unique t ht' _ hy
  rw [he.self_of_nhds,hv]
  have hN := h.normal t ht x hx
  refine ⟨?_,?_,fun v => ?_⟩
  · rw [pair_pull hφ hg,hN.null]
  · rw [pair_pull hφ hg,hN.normalized]
  · obtain ⟨w,rfl⟩ := hs v
    rw [screenMap_natural hΓ hΓ' ha hφ he,pair_pull hφ hg,hN.orthogonal]


end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
