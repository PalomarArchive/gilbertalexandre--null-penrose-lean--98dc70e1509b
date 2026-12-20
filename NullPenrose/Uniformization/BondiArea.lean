module

public import NullPenrose.Uniformization.BondiEvolution
public import NullPenrose.Uniformization.SkyRadialJacobian

/-!
# Area transport from the luminosity determinant

The uniformization equation gives the tangent Gram determinant of the
sky diffeomorphism. The unit area gauge fixes its Jacobian. Inverting
the change of variables then identifies the physical area on every
finite terminal sheet with the fixed generator measure.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

variable {α : Exponent} [S : FunctionScale α]

variable {e : E}

variable {A : M} {φ : Sph ≃ₜ Sph}

theorem area_change (hA : UnitArea A) (he : Uniformizes A e)
    (hφ : ∀ x, pt (φ x) = changeSky e (pt x)) :
    MeasurePreserving φ (skyMeasure.withDensity fun x =>
      ENNReal.ofReal ((radius e x ^ 2)⁻¹)) skyMeasure := by
  refine AngularMeasure.change_of_sky hφ
    (fun x => (changeSky_C1 e x).differentiableAt one_ne_zero)
    (((radius e).sf.continuous.measurable.pow_const 2).inv)
    (fun _ => inv_nonneg.mpr (sq_nonneg _)) ?_
  intro x
  obtain ⟨u,v,H⟩ := CK.frame_at (pt_dot_self x)
  refine ⟨u,v,H,?_⟩
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm, H.hux]
  have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm, H.hvx]
  have h := hA x u v H
  have h₂ : Real.exp (2 * e.1 x) = radius e x ^ 2 := by
    rw [two_mul, Real.exp_add, radius_apply, sq]
  rw [he x u u hu hu, he x u v hu hv, he x v v hv hv, h₂] at h
  have hp : 0 < radius e x := by rw [radius_apply]; exact Real.exp_pos _
  dsimp only
  field_simp
  linear_combination h

theorem generator_area (hA : UnitArea A) (he : Uniformizes A e)
    (hφ : ∀ x, pt (φ x) = changeSky e (pt x)) :
    MeasurePreserving (φ.symm ∘ skyPt)
      (skyProb.withDensity fun ω => ENNReal.ofReal (radius e (φ.symm (skyPt ω)) ^ 2))
      skyMeasure := by
  have hm := (radius e).sf.continuous.measurable.pow_const (2:ℕ)
  refine AngularMeasure.inverse_sky (R := fun x => ENNReal.ofReal (radius e x ^ 2))
    (area_change hA he hφ) hm.inv.ennreal_ofReal hm.ennreal_ofReal ?_
  intro x
  have hp : 0 < radius e x := by rw [radius_apply]; exact Real.exp_pos _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

end NullPenrose.Uniformization.Bondi
