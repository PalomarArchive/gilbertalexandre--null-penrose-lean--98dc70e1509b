module

public import NullPenrose.Characteristic.RotatingRho
public import NullPenrose.NullConstraints

/-!
# The rotating-shear exchange from momentum

At a fixed generator take round normal coordinates in the oriented frame adapted to the
impact vector. Write `A = E' E⁻¹`, `P = cof(E) w = r 𝔴`, `L = -J d^∇E / dΩ` and `ψ = E^{-*}Y`.
The two components of `w' + tr(A) w = J_m - (div_q B - d tr B)` imply
`(L-P)' = A (L+P) - cof(E) J_m`. Pairing with `ψ` differentiates the primitive
`ψ·(L-P)`. This accounts for the full matter term and needs no diagonal or constant
eigenframe assumption.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.Characteristic.RotRay
open NullPenrose.NullConstraints (betaF betaC tinv omF fder cdθ)
open NullPenrose.GeneralCoframeReduction (ofPM)

abbrev Plane := Fin 2 → ℝ
abbrev Jet := Fin 2 → M2

/-- Angular exterior derivative of the coframe in round normal coordinates. -/
def L (d : Jet) : Plane := ![d 0 1 1 - d 1 1 0, d 1 0 0 - d 0 0 1]

/-- Cofactor action on a covector. -/
def P (E : M2) (w : Plane) : Plane :=
  ![E 1 1 * w 0 - E 1 0 * w 1, E 0 0 * w 1 - E 0 1 * w 0]

lemma P_eq (E : M2) (w : Plane) : P E w = (cof E).mulVec w := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, cof, Fin.sum_univ_two, P] <;> ring

/-- Commuted coframe equation `∂s D_i E = (D_i A) E + A D_i E`. -/
def mixed (E A : M2) (dE dA : Jet) : Jet := fun i => dA i * E + A * dE i

/-- Right-hand side of the coordinate momentum constraint. -/
def rhs (E A : M2) (dE dA : Jet) (w j : Plane) : Plane := fun i =>
  -(A 0 0 + A 1 1) * w i + j i - betaC E (dE 0) (dE 1) A (dA 0) (dA 1) i

/-- Algebraic cancellation of the angular derivatives of the optical tensor. -/
lemma L_mixed {E A : M2} (hE : E.det ≠ 0) (hA : A 1 0 = A 0 1) (dE dA : Jet) (i : Fin 2) :
    L (mixed E A dE dA) i =
      A i 0 * L dE 0 + A i 1 * L dE 1 -
        E.det * betaF E (dE 0) (dE 1) A (dA 0) (dA 1) i := by
  fin_cases i <;>
    simp [L, mixed, Matrix.mul_apply, Fin.sum_univ_two, betaF, fder, tinv, omF, cdθ, cof, hA] <;>
    field_simp <;> ring

/-- The cofactor action converts the physical source to the moving frame. -/
lemma P_rhs {E A : M2} (hA : A 1 0 = A 0 1) (dE dA : Jet) (w j : Plane) (i : Fin 2) :
    P (A * E) w i + P E (rhs E A dE dA w j) i =
      -(A i 0 * P E w 0 + A i 1 * P E w 1) + P E j i -
        E.det * betaF E (dE 0) (dE 1) A (dA 0) (dA 1) i := by
  fin_cases i <;>
    simp only [P, rhs, betaC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hA] <;> ring

/-- The moving-frame differential equation for `L - r 𝔴`, with no angular derivatives on its
right-hand side other than `L` itself. -/
theorem hasDerivAt_difference {E : ℝ → M2} {w : ℝ → Plane} {d : ℝ → Jet} {s : ℝ}
    {A : M2} {dA : Jet} {j : Plane}
    (hE : (E s).det ≠ 0) (hA : A 1 0 = A 0 1)
    (hEs : ∀ i k, HasDerivAt (fun t => E t i k) ((A * E s) i k) s)
    (hds : ∀ i k l, HasDerivAt (fun t => d t i k l) (mixed (E s) A (d s) dA i k l) s)
    (hws : ∀ i, HasDerivAt (fun t => w t i) (rhs (E s) A (d s) dA (w s) j i) s)
    (i : Fin 2) :
    HasDerivAt (fun t => L (d t) i - P (E t) (w t) i)
      (A i 0 * (L (d s) 0 + P (E s) (w s) 0) + A i 1 * (L (d s) 1 + P (E s) (w s) 1) -
        P (E s) j i) s := by
  have hd : HasDerivAt (fun t => L (d t) i) (L (mixed (E s) A (d s) dA) i) s := by
    fin_cases i
    · exact (hds 0 1 1).sub (hds 1 1 0)
    · exact (hds 1 0 0).sub (hds 0 0 1)
  have hp : HasDerivAt (fun t => P (E t) (w t) i) (P (A * E s) (w s) i +
      P (E s) (rhs (E s) A (d s) dA (w s) j) i) s := by
    fin_cases i
    · refine (((hEs 1 1).mul (hws 0)).sub ((hEs 1 0).mul (hws 1))).congr_deriv ?_
      simp only [P, Fin.zero_eta, Matrix.cons_val_zero]; ring
    · refine (((hEs 0 0).mul (hws 1)).sub ((hEs 0 1).mul (hws 0))).congr_deriv ?_
      simp only [P, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  refine (hd.sub hp).congr_deriv ?_
  rw [L_mixed hE hA, P_rhs hA]
  ring

/-! ## The actual coframe of the comparison ray -/

variable (N : NonzeroImpactRay)

def frame (s : ℝ) : M2 := ofPM (N.X.α s) (N.X.β s)
def optical (s : ℝ) : M2 := !![a00 N s, a01 N s; a10 N s, a11 N s]

lemma frame_det (s : ℝ) : (frame N s).det = Dt N s := by
  rw [Matrix.det_fin_two]
  rfl

lemma frame_optical {s : ℝ} (hs : 0 ≤ s) (k : Fin 2) :
    (optical N s * frame N s) 0 k = N.x₁ s k ∧
      (optical N s * frame N s) 1 k = N.y₁ s k := by
  have he : ∀ k, frame N s 0 k = N.x s k := fun _ => rfl
  have hf : ∀ k, frame N s 1 k = N.y s k := fun _ => rfl
  have hd := Dt_pos N hs
  simp only [optical, Matrix.mul_apply, Fin.sum_univ_two, he, hf, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, a00, a01, a10, a11]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;>
    field_simp [hd.ne'] <;> simp only [Dt, wedge] <;> ring

section Derivatives

variable {N} {s : ℝ} (hs : 0 < s) (hT : s ≠ N.X.T)
include hs hT

lemma optical_symm : optical N s 1 0 = optical N s 0 1 := by
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (e5 hs hT)).resolve_left (Dt_pos N hs.le).ne')).symm

lemma frame_deriv (i k : Fin 2) :
    HasDerivAt (fun t => frame N t i k) ((optical N s * frame N s) i k) s := by
  fin_cases i
  · rw [Fin.zero_eta, (frame_optical N hs.le k).1]
    exact (hasDerivAt_pi.mp (hasDerivAt_x hs hT)) k
  · rw [Fin.mk_one, (frame_optical N hs.le k).2]
    exact (hasDerivAt_pi.mp (hasDerivAt_y hs hT)) k

omit hs hT in
lemma P_norm (hs' : 0 ≤ s) (w : Plane) :
    P (frame N s) w 0 ^ 2 + P (frame N s) w 1 ^ 2 =
      Dt N s ^ 2 * (NullConstraints.evF (frame N s) w 0 ^ 2 +
        NullConstraints.evF (frame N s) w 1 ^ 2) := by
  have hd := (Dt_pos N hs').ne'
  simp [P, NullConstraints.evF, tinv, cof, frame_det]
  field_simp
  ring

end Derivatives

variable (d : ℝ → Jet) (w Jm : ℝ → Plane) (e : ℝ → ℝ)

/-- The physical flat density `|𝔴|² + r²e`, with `𝔴 = cof(E) w / r`. -/
def flat (s : ℝ) : ℝ :=
  let p := P (frame N s) (w s)
  (p 0 ^ 2 + p 1 ^ 2) / Dt N s + Dt N s * e s

/-- `r² J_m(V)`. -/
def matter (s : ℝ) : ℝ :=
  P (frame N s) (Jm s) 0 * ψ0 N s + P (frame N s) (Jm s) 1 * ψ1 N s

/-- `2𝔴·𝔴_* + r²J_m(V)`. -/
def crossTerm (s : ℝ) : ℝ :=
  2 * (P (frame N s) (w s) 0 * (N.d * k N.a (N.R s) / 2 - B0 N s) -
    P (frame N s) (w s) 1 * B1 N s) + matter N Jm s

/-- The current square from the first variation. -/
def current (s : ℝ) : ℝ :=
  let p := P (frame N s) (w s)
  let d := Dt N s
  ((p 0 - d * (N.d * k N.a (N.R s) / 2 - B0 N s)) ^ 2 +
    (p 1 + d * B1 N s) ^ 2) / d + (d * e s - matter N Jm s + jVr N s)

/-- The radial component `X·ℒE` of the angular pairing. -/
def xLie (s : ℝ) : ℝ := N.d * k N.a (N.R s) * L (d s) 0

/-- Continuous primitive `ψ·(ℒE - r𝔴)`. -/
def primitive (s : ℝ) : ℝ :=
  ψ0 N s * (L (d s) 0 - P (frame N s) (w s) 0) +
    ψ1 N s * (L (d s) 1 - P (frame N s) (w s) 1)

/-- The dominant energy condition in the moving orthonormal frame. -/
def Cone : Prop := ∀ s, 0 ≤ s → 0 ≤ e s ∧
  NullConstraints.evF (frame N s) (Jm s) 0 ^ 2 +
    NullConstraints.evF (frame N s) (Jm s) 1 ^ 2 ≤ 4 * N.X.j s * e s

lemma matter_le (hc : Cone N Jm e) {s : ℝ} (hs : 0 < s) :
    |matter N Jm s| ≤ Dt N s * e s + jVr N s := by
  have hd := Dt_pos N hs.le
  have hj := N.X.hj0 s
  obtain ⟨he, hbound⟩ := hc s hs.le
  let p := P (frame N s) (Jm s)
  have hp : p 0 ^ 2 + p 1 ^ 2 ≤ Dt N s ^ 2 * (4 * N.X.j s * e s) := by
    unfold p
    rw [P_norm hs.le]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
  have hm : matter N Jm s = p 0 * ψ0 N s + p 1 * ψ1 N s := rfl
  rw [hm, jVr, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  calc
    _ ≤ (p 0 ^ 2 + p 1 ^ 2) * (ψ0 N s ^ 2 + ψ1 N s ^ 2) := by
      nlinarith only [sq_nonneg (p 0 * ψ1 N s - p 1 * ψ0 N s)]
    _ ≤ Dt N s ^ 2 * (4 * N.X.j s * e s) * (ψ0 N s ^ 2 + ψ1 N s ^ 2) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := by
      nlinarith only [sq_nonneg (Dt N s * e s - N.X.j s * Dt N s *
        (ψ0 N s ^ 2 + ψ1 N s ^ 2))]

lemma current_nonneg (hc : Cone N Jm e) {s : ℝ} (hs : 0 < s) :
    0 ≤ current N w Jm e s := by
  have hd := Dt_pos N hs.le
  have hm := (le_abs_self _).trans (matter_le N Jm e hc hs)
  exact add_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hd.le) (by linarith)

lemma current_eq {s : ℝ} (hs : 0 < s) :
    current N w Jm e s = flat N w e s - crossTerm N w Jm s +
      (wstSq N s + jVr N s) := by
  have hd := Dt_pos N hs.le
  simp only [current, flat, crossTerm, wstSq]
  field_simp
  ring

lemma cross_bound (hc : Cone N Jm e) {s : ℝ} (hs : 0 < s) :
    |crossTerm N w Jm s| ≤ flat N w e s + (wstSq N s + jVr N s) := by
  have hd := Dt_pos N hs.le
  have hm := matter_le N Jm e hc hs
  have hl := (abs_le.mp hm).1
  have hu := (abs_le.mp hm).2
  apply abs_le.mpr
  constructor
  · have hp : 0 ≤ ((P (frame N s) (w s) 0 + Dt N s *
        (N.d * k N.a (N.R s) / 2 - B0 N s)) ^ 2 +
        (P (frame N s) (w s) 1 - Dt N s * B1 N s) ^ 2) / Dt N s := by positivity
    simp only [flat, crossTerm, wstSq]
    field_simp at hp ⊢
    nlinarith only [hp, mul_le_mul_of_nonneg_left hl hd.le]
  · linarith only [current_nonneg N w Jm e hc hs, current_eq N w Jm e hs]

section Pointwise

variable {N d w Jm} {s : ℝ} (hs : 0 < s) (hT : s ≠ N.X.T)
include hs hT

/-- Pairing the two momentum components with the propagated test covector. -/
theorem hasDerivAt_primitive {dA : Jet}
    (hd : ∀ i j k, HasDerivAt (fun t => d t i j k)
      (mixed (frame N s) (optical N s) (d s) dA i j k) s)
    (hw : ∀ i, HasDerivAt (fun t => w t i)
      (rhs (frame N s) (optical N s) (d s) dA (w s) (Jm s) i) s) :
    HasDerivAt (primitive N d w) (xLie N d s - crossTerm N w Jm s) s := by
  have he : (frame N s).det ≠ 0 := by rw [frame_det]; exact (Dt_pos N hs.le).ne'
  have h := hasDerivAt_difference he (optical_symm hs hT) (frame_deriv hs hT) hd hw
  refine (((hasDerivAt_ψ0 hs hT).mul (h 0)).add
    ((hasDerivAt_ψ1 hs hT).mul (h 1))).congr_deriv ?_
  have hsym : a10 N s = a01 N s := optical_symm hs hT
  simp only [optical, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, B0, B1, xLie, crossTerm, matter, hsym]
  ring

end Pointwise

/-! ## Convergence on the half-line -/

/-- The nonnegative truncated integrals in the rotating Picone calculation have a finite
limit. Consequently their densities are genuinely integrable. -/
theorem integrable_rho :
    IntegrableOn (fun s => wstSq N s + jVr N s) (Ioi 0) := by
  have hT := N.X.hT
  have hi : ∀ S, N.X.T ≤ S → IntervalIntegrable
      (fun s => wstSq N s + jVr N s) volume 0 S :=
    fun _ hS => N.intervalIntegrable_pieces hS (continuousOn_rho_in N) (continuousOn_rhoT N)
      fun _ hs => rho_tail N hs
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto N.Xi 0 ?_
    (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop) ?_
  · intro S
    have h : 0 ≤ max N.X.T S := hT.le.trans (le_max_left _ _)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp
      (hi _ (le_max_left _ _))).mono_set (Ioc_subset_Ioc_right (le_max_right _ _))
  · refine (rho_general N).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with S hS
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hS] at hs
    have hp := Dt_pos N hs.1
    have hj := N.X.hj0 s
    exact (Real.norm_of_nonneg (by unfold wstSq jVr; positivity)).symm

theorem Xi_integral : N.Xi = ∫ s in Ioi (0:ℝ), (wstSq N s + jVr N s) :=
  Xi_eq_general N (integrable_rho N)

/-- Componentwise momentum and the commuted coframe equation away from the break.
The angular derivatives of `A` are local and need not be supplied as functions of `s`. -/
def Law : Prop := ∀ s, 0 < s → s ≠ N.X.T → ∃ dA : Jet,
  (∀ i j k, HasDerivAt (fun t => d t i j k)
    (mixed (frame N s) (optical N s) (d s) dA i j k) s) ∧
  (∀ i, HasDerivAt (fun t => w t i)
    (rhs (frame N s) (optical N s) (d s) dA (w s) (Jm s) i) s)

lemma primitive_deriv (hm : Law N d w Jm) {s : ℝ} (hs : 0 < s) (hT : s ≠ N.X.T) :
    HasDerivAt (primitive N d w) (xLie N d s - crossTerm N w Jm s) s := by
  obtain ⟨_, hd, hw⟩ := hm s hs hT
  exact hasDerivAt_primitive hs hT hd hw

/-- Measurability of the exchange density follows from the derivative identity. -/
lemma integrable_cross (hc : Cone N Jm e) (hm : Law N d w Jm)
    (hF : IntegrableOn (flat N w e) (Ioi 0)) (hL : IntegrableOn (xLie N d) (Ioi 0)) :
    IntegrableOn (crossTerm N w Jm) (Ioi 0) := by
  have he : crossTerm N w Jm =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun s => xLie N d s - deriv (primitive N d w) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae
      (show ∀ᵐ s : ℝ, s ≠ N.X.T from Measure.ae_ne _ _)] with s hs hT
    rw [(primitive_deriv N d w Jm hm hs hT).deriv]
    ring
  refine Integrable.mono' (hF.add (integrable_rho N)) ?_ ?_
  · exact (hL.aestronglyMeasurable.sub
      (measurable_deriv _).aestronglyMeasurable).congr he.symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    exact cross_bound N w Jm e hc hs

lemma integrable_current (hc : Cone N Jm e) (hm : Law N d w Jm)
    (hF : IntegrableOn (flat N w e) (Ioi 0)) (hL : IntegrableOn (xLie N d) (Ioi 0)) :
    IntegrableOn (current N w Jm e) (Ioi 0) :=
  ((hF.sub (integrable_cross N d w Jm e hc hm hF hL)).add
    (integrable_rho N)).congr_fun (fun _ hs => (current_eq N w Jm e hs).symm) measurableSet_Ioi

/-- Every integrable scalar density on an infinite ray decays along some sequence. -/
lemma vanishing_sequence {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n => g (t n)) atTop (𝓝 0) := by
  have small : ∀ n : ℕ, ∃ s : ℝ, (n:ℝ) < s ∧ ‖g s‖ ≤ ((n:ℝ) + 1)⁻¹ := by
    intro n
    by_contra! h
    have hi : IntegrableOn (fun _ : ℝ => ((n:ℝ) + 1)⁻¹) (Ioi (n:ℝ)) := by
      have hg' := hg.mono_set (Ioi_subset_Ioi (by positivity : (0:ℝ) ≤ n))
      refine Integrable.mono' hg'.norm aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ) + 1)⁻¹)]
      exact (h s hs).le
    simp [integrableOn_const_iff, show (n:ℝ) + 1 ≠ 0 by positivity] at hi
  choose t ht he using small
  refine ⟨t, tendsto_atTop_mono (fun n => (ht n).le) tendsto_natCast_atTop_atTop, ?_⟩
  exact squeeze_zero_norm he
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma frame_tail {s : ℝ} (hs : N.X.T ≤ s) :
    frame N s = !![s + N.X.u, 0; 0, s + N.X.u] := by
  have h := tail_rows N hs
  ext i j
  fin_cases i
  · change N.x s j = _
    rw [h.1]
    rfl
  · change N.y s j = _
    rw [h.2]
    rfl

lemma flat_tail {s : ℝ} (hs : N.X.T ≤ s) :
    flat N w e s = w s 0 ^ 2 + w s 1 ^ 2 + (s + N.X.u) ^ 2 * e s := by
  have ht : 0 < s + N.X.u := by linarith [N.X.hTu]
  have he : Dt N s = (s + N.X.u) ^ 2 := by
    rw [← frame_det, frame_tail N hs, Matrix.det_fin_two]; simp; ring
  simp [flat, P, frame_tail N hs, he]
  field_simp

lemma primitive_tail {s : ℝ} (hs : N.X.T ≤ s) :
    primitive N d w s =
      Yv N s 0 * (L (d s) 0 / (s + N.X.u) - w s 0) +
      Yv N s 1 * (L (d s) 1 / (s + N.X.u) - w s 1) := by
  have ht : 0 < s + N.X.u := by linarith [N.X.hTu]
  simp [primitive, ψ0, ψ1, Dt, wedge, (tail_rows N hs).1, (tail_rows N hs).2,
    frame_tail N hs, P]
  field_simp

/-- No boundary condition on the current is needed. Finite energy forces the connection
to decay along a sequence. On the appended end the angular derivative `ℒE` is constant. -/
theorem primitive_vanishing_sequence (hc : Cone N Jm e)
    (hF : IntegrableOn (flat N w e) (Ioi 0))
    (hL : ∃ g : Plane, ∀ᶠ s in atTop, L (d s) = g) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n => primitive N d w (t n)) atTop (𝓝 0) := by
  obtain ⟨t, ht, hflat⟩ := vanishing_sequence hF
  have he := ht.eventually (eventually_ge_atTop N.X.T)
  have hw : ∀ i, Tendsto (fun n => w (t n) i) atTop (𝓝 0) := fun i => by
    have hilim := hflat.sqrt
    rw [Real.sqrt_zero] at hilim
    refine squeeze_zero_norm' ?_ hilim
    filter_upwards [he] with n hn
    have he0 := (hc _ (le_trans N.X.hT.le hn)).1
    have hn0 : 0 ≤ (t n + N.X.u) ^ 2 * e (t n) := mul_nonneg (sq_nonneg _) he0
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, flat_tail N w e hn]
    apply Real.sqrt_le_sqrt
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [sq_nonneg (w (t n) 0), sq_nonneg (w (t n) 1)]
  obtain ⟨g, hg⟩ := hL
  have hY : ∀ i, Tendsto (fun n => Yv N (t n) i) atTop (𝓝 (N.d * N.Tm 0 i)) := fun i => by
    simpa [Yv, Function.comp_def] using ((N.tendsto_Ix i).const_mul N.d).comp ht
  have hσ := tendsto_atTop_add_const_right _ N.X.u ht
  have hpart := fun i => (hY i).mul (((tendsto_const_nhds (x := g i)).div_atTop hσ).sub (hw i))
  have hz := (hpart 0).add (hpart 1)
  simp only [sub_zero, mul_zero, add_zero] at hz
  refine ⟨t, ht, hz.congr' ?_⟩
  filter_upwards [he, ht.eventually hg] with n hn hn'
  rw [primitive_tail N d w hn, hn']

lemma primitive_zero : primitive N d w 0 = 0 := by
  simp [primitive, ψ0, ψ1, Yv, Ix, wedge]

/-- The radial exchange across one break. The only matching condition used here is
continuity of the two components of `ℒE - r𝔴` (the trace calculation below derives it). -/
theorem exchange (hc : Cone N Jm e) (hm : Law N d w Jm)
    (hF : IntegrableOn (flat N w e) (Ioi 0)) (hL : IntegrableOn (xLie N d) (Ioi 0))
    (htail : ∃ g : Plane, ∀ᶠ s in atTop, L (d s) = g)
    (hmatch : ∀ i, ContinuousOn (fun s => L (d s) i - P (frame N s) (w s) i) (Ici 0)) :
    ∫ s in Ioi (0:ℝ), xLie N d s = ∫ s in Ioi (0:ℝ), crossTerm N w Jm s := by
  have hp : ContinuousOn (primitive N d w) (Ici 0) :=
    ((continuousOn_ψ0 N).mul (hmatch 0)).add ((continuousOn_ψ1 N).mul (hmatch 1))
  have hi := integrable_cross N d w Jm e hc hm hF hL
  let f := fun s => xLie N d s - crossTerm N w Jm s
  have hf : IntegrableOn f (Ioi 0) := hL.sub hi
  have hT := N.X.hT
  have hft : ∀ S, N.X.T ≤ S → (∫ s in (0:ℝ)..S, f s) = primitive N d w S := by
    intro S hS
    have ii : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b :=
      fun ha hab => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hf.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (hp.mono Icc_subset_Ici_self)
      (fun s hs => primitive_deriv N d w Jm hm hs.1 hs.2.ne) (ii le_rfl hT.le)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
      (hp.mono fun _ ht => hT.le.trans ht.1)
      (fun s hs => primitive_deriv N d w Jm hm (hT.trans hs.1) hs.1.ne') (ii hT.le hS)
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii le_rfl hT.le) (ii hT.le hS),
      h1, h2, primitive_zero]
    ring
  obtain ⟨t, ht, hz⟩ := primitive_vanishing_sequence N d w Jm e hc hF htail
  have hzero : ∫ s in Ioi (0:ℝ), f s = 0 := by
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hf ht) (hz.congr' ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop N.X.T)] with n hn
    exact (hft _ hn).symm
  simpa only [f, integral_sub hL hi, sub_eq_zero] using hzero


/-! ## Matching across a graph -/

/-- Outer minus inner derivative of the coframe at the break. -/
def jump : M2 := 1 - ofPM (N.X.α₁ N.X.T) (N.X.β₁ N.X.T)

/-- The trace-free condition follows from `[r']=0`, the symmetry from twist-freeness. -/
theorem jump_entries : jump N 1 1 = -jump N 0 0 ∧ jump N 1 0 = jump N 0 1 := by
  simp [jump, N.X.α₁_tail le_rfl, ofPM]

/-- Angular derivatives and the connection have continuous one-sided traces. If `t = dT`,
the differentiated equality of the coframes on the graph gives `[D_i E] = -t_i [E']`.
Continuity of `w - B* dT` gives `(T + u)[w] = [E']* t` since `E(T) = (T + u) Id`.
All values on the graph itself are the inner traces. -/
def Joint : Prop :=
  (∀ i j k, ContinuousOn (fun s => d s i j k) (Icc 0 N.X.T)) ∧
  (∀ i, ContinuousOn (fun s => w s i) (Icc 0 N.X.T)) ∧
  ∃ (R : ℝ → Jet) (W : ℝ → Plane) (t : Plane),
    (∀ i j k, ContinuousOn (fun s => R s i j k) (Ici N.X.T)) ∧
    (∀ i, ContinuousOn (fun s => W s i) (Ici N.X.T)) ∧
    (∀ s, N.X.T < s → R s = d s ∧ W s = w s) ∧
    (∀ i, R N.X.T i = d N.X.T i - t i • jump N) ∧
    ∀ i, (N.X.T + N.X.u) * (W N.X.T i - w N.X.T i) =
      jump N 0 i * t 0 + jump N 1 i * t 1

theorem Joint.ofContinuous
    (hd : ∀ i j k, ContinuousOn (fun s => d s i j k) (Ici 0))
    (hw : ∀ i, ContinuousOn (fun s => w s i) (Ici 0)) :
    Joint N d w := by
  exact ⟨fun i j k => (hd i j k).mono Icc_subset_Ici_self,
    fun i => (hw i).mono Icc_subset_Ici_self,
    d, w, 0, fun i j k => (hd i j k).mono (Ici_subset_Ici.mpr N.X.hT.le),
    fun i => (hw i).mono (Ici_subset_Ici.mpr N.X.hT.le),
    fun _ _ => ⟨rfl, rfl⟩, by simp, by simp⟩

lemma trace_match {R : Jet} {W t : Plane}
    (hR : ∀ i, R i = d N.X.T i - t i • jump N)
    (hW : ∀ i, (N.X.T + N.X.u) * (W i - w N.X.T i) =
      jump N 0 i * t 0 + jump N 1 i * t 1) (i : Fin 2) :
    L R i - P (frame N N.X.T) W i =
      L (d N.X.T) i - P (frame N N.X.T) (w N.X.T) i := by
  have h := hW i
  rw [frame_tail N le_rfl]
  fin_cases i <;>
    simp [L, P, hR, (jump_entries N).1, (jump_entries N).2] at h ⊢ <;> linarith

lemma continuousOn_frame (i j : Fin 2) : ContinuousOn (fun t => frame N t i j) (Ici 0) := by
  fin_cases i
  · exact (continuous_apply j).comp_continuousOn N.continuousOn_x
  · exact (continuous_apply j).comp_continuousOn N.continuousOn_y

lemma continuousOn_difference {S : Set ℝ} (hs : S ⊆ Ici 0)
    (hd : ∀ i j k, ContinuousOn (fun s => d s i j k) S)
    (hw : ∀ i, ContinuousOn (fun s => w s i) S) (i : Fin 2) :
    ContinuousOn (fun s => L (d s) i - P (frame N s) (w s) i) S := by
  have he := fun i j => (continuousOn_frame N i j).mono hs
  fin_cases i
  · exact ((hd 0 1 1).sub (hd 1 1 0)).sub
      (((he 1 1).mul (hw 0)).sub ((he 1 0).mul (hw 1)))
  · exact ((hd 1 0 0).sub (hd 0 0 1)).sub
      (((he 0 0).mul (hw 1)).sub ((he 0 1).mul (hw 0)))

/-- The jump in `ℒE` is cancelled by that in `r𝔴`. -/
theorem Joint.matching (hj : Joint N d w) (i : Fin 2) :
    ContinuousOn (fun s => L (d s) i - P (frame N s) (w s) i) (Ici 0) := by
  obtain ⟨hd, hw, R, W, t, hR, hW, he, hjR, hjW⟩ := hj
  have hc := continuousOn_difference N d w Icc_subset_Ici_self hd hw i
  rw [← Icc_union_Ici_eq_Ici N.X.hT.le]
  refine hc.union_of_isClosed
    ((continuousOn_difference N R W (Ici_subset_Ici.mpr N.X.hT.le) hR hW i).congr ?_)
    isClosed_Icc isClosed_Ici
  intro s hs
  rcases eq_or_lt_of_le (show N.X.T ≤ s from hs) with h|h
  · subst s
    exact (trace_match N d w hjR hjW i).symm
  · simp only [(he s h).1, (he s h).2]

/-- The pairing used by the sky integral. All three radial integrability conclusions come
from finite flat energy, the dominant energy bound and the angular derivative of the field. -/
theorem radial_pairing (hc : Cone N Jm e) (hm : Law N d w Jm) (hj : Joint N d w)
    (hF : IntegrableOn (flat N w e) (Ioi 0)) (hL : IntegrableOn (xLie N d) (Ioi 0))
    (htail : ∃ g : Plane, ∀ᶠ s in atTop, L (d s) = g) :
    (∫ s in Ioi (0:ℝ), current N w Jm e s) - N.Xi - N.lin =
      (∫ s in Ioi (0:ℝ), flat N w e s) - ∫ s in Ioi (0:ℝ), (xLie N d s + N.linI s) := by
  have hi := integrable_cross N d w Jm e hc hm hF hL
  have hs : IntegrableOn (fun s => flat N w e s - crossTerm N w Jm s) (Ioi 0) := hF.sub hi
  have hm' := exchange N d w Jm e hc hm hF hL htail (hj.matching N d w)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => current_eq N w Jm e hs),
    integral_add hs (integrable_rho N), integral_add hL (integrableOn_linI N),
    Xi_integral, lin_eq_general, hm']
  rw [integral_sub hF hi]
  ring

end

end NullPenrose.Characteristic.Momentum
