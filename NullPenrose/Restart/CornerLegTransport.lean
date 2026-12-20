module

public import NullPenrose.Restart.CornerGoursat

/-!
# Smooth transport for an affine equation on a compact parameter domain
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Leg

abbrev Parameters := ℝ × Plane

/-- Components of a smooth right hand side may be defined only on the
angular chart. A derivative at zero recovers their linear terms. -/
def linear (R : Parameters × F → F) (z : Parameters) : F →L[ℝ] F :=
  (fderiv ℝ R (z,0)).comp (ContinuousLinearMap.inr ℝ Parameters F)

def offset (R : Parameters × F → F) (z : Parameters) := R (z,0)

variable {R : Parameters × F → F} {z : Parameters}

theorem coefficients (h : ContDiffAt ℝ ∞ R (z,0)) :
    ContDiffAt ℝ ∞ (linear R) z ∧ ContDiffAt ℝ ∞ (offset R) z := by
  have he : ContDiffAt ℝ ∞ (fun y => (y,(0:F))) z :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ⟨((h.fderiv_right (m := ∞) (by simp)).comp z he).clm_comp contDiffAt_const,
    h.comp z he⟩

def AffineAt (R : Parameters × F → F) (z : Parameters) : Prop :=
  ∀ y (t : ℝ), R (z,t • y) = R (z,0) + t • (R (z,y) - R (z,0))

theorem reconstruct (h : ContDiffAt ℝ ∞ R (z,0)) (ha : AffineAt R z)
    (y : F) : R (z,y) = linear R z y + offset R z := by
  have hd : HasDerivAt (fun t : ℝ => (z,t • y)) (0,y) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) z).prodMk
      ((hasDerivAt_id' (0:ℝ)).smul_const y)
  have hf : DifferentiableAt ℝ R (z,(0:ℝ) • y) := by
    rw [zero_smul]
    exact h.differentiableAt (by simp)
  have hx : HasDerivAt (fun t : ℝ => R (z,t • y)) (linear R z y) 0 := by
    have hh := hf.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
    rw [zero_smul] at hh
    exact hh
  have hs : HasDerivAt (fun t : ℝ => R (z,t • y)) (R (z,y) - R (z,0)) 0 := by
    simp only [ha y]
    simpa only [one_smul,zero_add] using (hasDerivAt_const (0:ℝ) (R (z,0))).fun_add
      ((hasDerivAt_id' (0:ℝ)).smul_const (R (z,y) - R (z,0)))
  rw [hx.unique hs,offset,sub_add_cancel]

def generator (Y : Parameters → F) (z : Parameters) :=
  deriv (fun t => Y (t,z.2)) z.1

theorem generator_spec {Y : Parameters → F} (hy : ContDiff ℝ ∞ Y) (z : Parameters) :
    HasDerivAt (fun t => Y (t,z.2)) (generator Y z) z.1 :=
  (((hy.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).differentiableAt).hasDerivAt

theorem generator_eq {Y : Parameters → F} (hy : ContDiff ℝ ∞ Y) (z : Parameters) :
    generator Y z = D (1,0) Y z :=
  (generator_spec hy z).unique ((hy.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)))

theorem generator_smooth {Y : Parameters → F} (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (generator Y) := by
  rw [show generator Y = D (1,0) Y from funext (generator_eq hy)]
  exact D_smooth hy _

theorem generator_add {Y Z : Parameters → F} (hy : ContDiff ℝ ∞ Y) (hz : ContDiff ℝ ∞ Z)
    (z : Parameters) : generator (Y + Z) z = generator Y z + generator Z z :=
  ((generator_spec hy z).add (generator_spec hz z)).deriv

theorem generator_linear (L : F →L[ℝ] F) {Y : Parameters → F} (hy : ContDiff ℝ ∞ Y)
    (z : Parameters) : generator (L ∘ Y) z = L (generator Y z) :=
  (L.hasFDerivAt.comp_hasDerivAt _ (generator_spec hy z)).deriv

theorem solve [CompleteSpace F] {K O : Set Parameters}
    (hk : IsCompact K) (ho : IsOpen O) (hi : K ⊆ O)
    (h : ∀ z ∈ O, ContDiffAt ℝ ∞ R (z,0)) (ha : ∀ z ∈ K, AffineAt R z) :
    ∃ Y : Parameters → F, ContDiff ℝ ∞ Y ∧ (∀ x, Y (0,x) = 0) ∧
      ∀ z ∈ K, generator Y z = R (z,Y z) := by
  obtain ⟨A,hA,he⟩ := extend_near hk ho hi
    (show ContDiffOn ℝ ∞ (linear R) O from fun z hz =>
      (coefficients (h z hz)).1.contDiffWithinAt)
  obtain ⟨B,hB,hb⟩ := extend_near hk ho hi
    (show ContDiffOn ℝ ∞ (offset R) O from fun z hz =>
      (coefficients (h z hz)).2.contDiffWithinAt)
  obtain ⟨Y,hy,h₀,hY⟩ := Transport.solve hA hB
    (show ContDiff ℝ ∞ (fun _ : Plane => (0 : F)) from contDiff_const)
  refine ⟨Y,hy,h₀,?_⟩
  rintro ⟨v,x⟩ hz
  rw [reconstruct (h _ (hi hz)) (ha _ hz),← (he _ hz).eq_of_nhds,← (hb _ hz).eq_of_nhds]
  exact (hY v x).deriv

end Leg

end Chart

end

end NullPenrose.Characteristic.Goursat
