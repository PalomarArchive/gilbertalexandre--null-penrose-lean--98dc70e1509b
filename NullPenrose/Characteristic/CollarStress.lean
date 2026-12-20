module

public import NullPenrose.Characteristic.CollarModel

/-!
# Curvature of the dyonic family

Calculate the actual normal Einstein contraction without assuming the
cross constraint. In the tilted foliation the angular divergence terms
cancel, leaving the two Maxwell contributions and no remainder.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

open Boost

namespace Model

variable (M : Model)

def primitive (s : ℝ) (x : V3) : ℝ :=
  let r := M.R (s, x)
  M.u x - r + M.ν * (M.u x ^ 3 - r ^ 3) + M.price x * (1 / M.u x - 1 / r)

lemma qp (s : ℝ) (x : V3) :
    M.fields.q (s, x) * M.fields.p (s, x) = M.primitive s x := by
  rw [M.density]
  change M.R (s, x) ^ 2 * (M.primitive s x / M.R (s, x) ^ 2) = _
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (M.R_pos _).ne')]

lemma primitive_deriv {s : ℝ} (hs : 0 ≤ s) (x : V3) :
    HasDerivAt (fun t => M.primitive t x)
      (-1 - 3 * M.ν * M.R (s, x)^2 + M.price x / M.R (s, x)^2) s := by
  have hr := M.R_deriv hs x
  have hi := (hasDerivAt_const s (1:ℝ)).div hr (M.R_pos _).ne'
  have h := (((hasDerivAt_const s (M.u x)).sub hr).add
    (((hasDerivAt_const s (M.u x ^ 3)).sub (hr.pow 3)).const_mul M.ν)).add
    (((hasDerivAt_const s (1 / M.u x)).sub hi).const_mul (M.price x))
  convert h using 1
  · rfl
  ring

lemma pressure_eq {s : ℝ} (hs : 0 ≤ s) (x : V3) :
    let z := (s, x)
    M.fields.q z * (ds M.fields.p z + 2 * M.fields.rho z * M.fields.p z) =
      -1 - 3 * M.ν * M.fields.q z + M.price x / M.fields.q z := by
  have h := (M.fields.along_q s x).mul
    (hasDerivAt_ds (M.fields.hp1.differentiable one_ne_zero) s x)
  have he := h.unique ((M.primitive_deriv hs x).congr_of_eventuallyEq
    (Eventually.of_forall fun t => M.qp t x))
  dsimp only
  rw [← M.density] at he
  linarith

lemma kinetic (s : ℝ) (x : V3) :
    M.fields.W (s, x) ⬝ᵥ M.fields.W (s, x) =
      (M.price x - M.C x) / M.fields.q (s, x) := by
  rw [M.connection, smul_dotProduct, dotProduct_smul, M.density, price]
  simp only [smul_eq_mul]
  ring

lemma einstein {s : ℝ} (hs : 0 ≤ s) (θ φ : ℝ) :
    M.fields.EinsteinLN s θ φ + 3 * M.ν =
      M.C (nVec θ φ) / M.fields.q (s, nVec θ φ) ^ 2 := by
  have hp := M.pressure_eq hs (nVec θ φ)
  have hq := M.fields.q_pos (s, nVec θ φ)
  have hd := M.div_cancel hs θ φ
  rw [M.fields.EinsteinLN_eq, M.kinetic, ← sub_add_eq_sub_sub (1:ℝ), hd, sub_zero]
  field_simp at hp ⊢
  linarith

theorem physical {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (ht : ∀ θ φ, 0 < T (nVec θ φ)) :
    M.fields.Physical M.ν T where
  smooth := hT
  positive := ht
  marginal θ φ := by rw [Fields.expansion_other, M.initial]
  normalized θ φ := by
    rw [Fields.expansion_ell, M.rate (ht θ φ).le, Fields.cutRadius, graphPoint, M.radius]
    ring
  null θ φ _ hs := M.focus hs.1.le θ φ
  dec θ φ s hs :=
    M.fields.dominant_of_components (M.focus hs.1 θ φ).ge
      (by rw [M.einstein hs.1]; exact div_nonneg (M.C_nn _) (sq_nonneg _))
      (M.mixed hs.1 θ φ)

end Model

end Collar

end

end NullPenrose.Characteristic
