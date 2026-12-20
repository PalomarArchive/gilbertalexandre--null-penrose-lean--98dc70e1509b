module

public import NullPenrose.ShearedComplete.RotatingMomentum
public import NullPenrose.ShearedSkyTransport

/-!
# Angular transport in the adapted frame

We represent the coframe by an ambient endomorphism whose tangent block is
`adj E = (cof E)ᵀ`. Restriction of its angular differential to the tangent plane gives the
covariant derivative in round normal coordinates. No derivative of the polar frame or of
`arg b` occurs. In particular the formulas apply at the poles and at every zero of `b`.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.RayFamily NullPenrose.SkyTransport
open NullPenrose.AdaptedFrame
open NullPenrose.ShearedSkyTransport (divZS)

abbrev Endo := V3 →L[ℝ] V3

lemma rotated_frame {u v n : V3} (F : Frame u v n) {c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) :
    Frame (c • u + d • v) (-d • u + c • v) n := by
  have hc := F.hu
  have hd := F.hv
  have hcd := F.huv
  have hdc : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans hcd
  constructor
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hc, hd, hcd, hdc]
    linarith
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hc, hd, hcd, hdc]
    linarith
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hc, hd, hcd, hdc]
    ring
  · have hcross : crossProduct v u = -n := by rw [← F.hx, cross_anticomm]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, F.hx,
      hcross, map_neg, smul_zero, zero_add, add_zero, smul_neg, neg_smul, neg_neg, smul_smul]
    rw [← add_smul, ← sq, ← sq, add_comm, h, one_smul]

lemma hat_frame (b : V3 → V3) (θ φ : ℝ) :
    Frame (ehat b θ φ 0) (ehat b θ φ 1) (nVec θ φ) := by
  simpa [ehat] using rotated_frame (frameS θ φ) (cos_sq_add_sin_sq (ψ b θ φ))

lemma ehat_dot (b : V3 → V3) (θ φ : ℝ) (i j : Fin 2) :
    ehat b θ φ i ⬝ᵥ ehat b θ φ j = if i = j then 1 else 0 := by
  have F := hat_frame b θ φ
  fin_cases i <;> fin_cases j
  · exact F.hu
  · exact F.huv
  · exact (dotProduct_comm _ _).trans F.huv
  · exact F.hv

lemma ehat_tan (b : V3 → V3) (θ φ : ℝ) (i : Fin 2) :
    ehat b θ φ i ⬝ᵥ nVec θ φ = 0 := by
  fin_cases i
  · exact (hat_frame b θ φ).hux
  · exact (hat_frame b θ φ).hvx

lemma trace_rot (A : Endo) (u v : V3) {c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) :
    A u ⬝ᵥ u + A v ⬝ᵥ v =
      A (c • u + d • v) ⬝ᵥ (c • u + d • v) +
      A (-d • u + c • v) ⬝ᵥ (-d • u + c • v) := by
  simp only [map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination -(A u ⬝ᵥ u + A v ⬝ᵥ v) * h

lemma trace_hat (A : Endo) (b : V3 → V3) (θ φ : ℝ) :
    A (eθ θ φ) ⬝ᵥ eθ θ φ + A (eφ θ φ) ⬝ᵥ eφ θ φ =
      A (ehat b θ φ 0) ⬝ᵥ ehat b θ φ 0 + A (ehat b θ φ 1) ⬝ᵥ ehat b θ φ 1 := by
  simpa [ehat] using trace_rot A (eθ θ φ) (eφ θ φ) (cos_sq_add_sin_sq (ψ b θ φ))

/-- The comparison field `X = k_a(R_{|b|²}) b` on the ambient space. -/
def test (a : ℝ) (b : V3 → V3) (s : ℝ) (x : V3) : V3 :=
  kap a (b x ⬝ᵥ b x) s • b x

lemma test_eq (a : ℝ) (b : V3 → V3) (s : ℝ) :
    test a b s = Zs a b (fun _ => 1 - s) s := by
  funext x
  simp [test, Zs]

section Test

variable {a s θ φ : ℝ} {b : V3 → V3} (ha : 0 < a) (hb : ContDiff ℝ 1 b)
  (hs : 0 ≤ s)
include ha hb hs

lemma dtest {x : V3} (hy : b x ⬝ᵥ b x ∈ YD a) :
    DifferentiableAt ℝ (test a b s) x := by
  rw [test_eq]
  exact differentiableAt_Zs ha hb contDiff_const hs hy

lemma dtest_apply {x : V3} (hy : b x ⬝ᵥ b x ∈ YD a) (v : V3) :
    fderiv ℝ (test a b s) x v =
      kap a (b x ⬝ᵥ b x) s • fderiv ℝ b x v +
      (kap' a (b x ⬝ᵥ b x) s * (2 * (fderiv ℝ b x v ⬝ᵥ b x))) • b x := by
  rw [test_eq, fderiv_Zs_apply ha hb contDiff_const hs hy]
  simp

variable (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (hy : sqS b θ φ ∈ YD a)
include htan hy

lemma dtest_components (i j : Fin 2) :
    fderiv ℝ (test a b s) (nVec θ φ) (ehat b θ φ j) ⬝ᵥ ehat b θ φ i =
    (if i = 0 then kap a (sqS b θ φ) s + 2 * sqS b θ φ * kap' a (sqS b θ φ) s
      else kap a (sqS b θ φ) s) * Hadapt b θ φ i j := by
  rw [dtest_apply ha hb hs hy, Hadapt_apply]
  change (kap a (sqS b θ φ) s • _ +
    (kap' a (sqS b θ φ) s * (2 * (_ ⬝ᵥ b (nVec θ φ)))) • b (nVec θ φ)) ⬝ᵥ _ = _
  rw [b_eq_adapted htan θ φ, add_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, ehat_dot]
  have hsq := Real.sq_sqrt (show 0 ≤ sqS b θ φ from dot_self_nonneg' _)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, smul_eq_mul, ↓reduceIte,
    zero_ne_one, one_ne_zero]
  · linear_combination 2 * kap' a (sqS b θ φ) s *
      (fderiv ℝ b (nVec θ φ) (ehat b θ φ j) ⬝ᵥ ehat b θ φ 0) * hsq
  · ring

end Test


/-- The ray and its optical data are written in the adapted frame at this point. -/
structure Aligned (N : NonzeroImpactRay) (a : ℝ) (b : V3 → V3) (θ φ : ℝ) : Prop where
  ha : N.a = a
  hd : N.d = Real.sqrt (sqS b θ φ)
  hH : N.H = Hadapt b θ φ

namespace Aligned

variable {N : NonzeroImpactRay} {a s θ φ : ℝ} {b : V3 → V3} (h : Aligned N a b θ φ)
include h

theorem hy : sqS b θ φ ∈ YD a := by
  have hlt := N.hr.hd
  rw [h.ha, h.hd] at hlt
  have hp := N.hr.ha
  rw [h.ha] at hp
  have hq : 0 ≤ sqS b θ φ := dot_self_nonneg' _
  exact YD_of_sub hp hq ((Real.sqrt_lt hq (dc_pos hp).le).mp hlt)

/-- The comparison ray is necessarily the canonical one. -/
theorem ray (hs : 0 ≤ s) : N.R s = rayY a (sqS b θ φ) s := by
  have ht := travel_comp N.hr N.hR0 hs
  rw [travel_eq, h.ha, h.hd, Real.sq_sqrt (show 0 ≤ sqS b θ φ from dot_self_nonneg' _)] at ht
  have hp := N.hr.ha
  have hR := N.hr.hge _ hs
  rw [h.ha] at hp hR
  calc
    _ = rayY a (sqS b θ φ) (travelY a (sqS b θ φ) (N.R s)) :=
      (rayY_travelY hp h.hy (by linarith)).symm
    _ = _ := by rw [ht]

theorem kap_eq (hs : 0 ≤ s) :
    kap a (sqS b θ φ) s = k N.a (N.R s) := by rw [h.ha, h.ray hs]; rfl

theorem Kray_eq (hs : 0 ≤ s) :
    kap a (sqS b θ φ) s + 2 * sqS b θ φ * kap' a (sqS b θ φ) s =
      Green.Kray N.a N.d N.R (lr N.a N.d N.R) s := by
  rw [h.kap_eq hs, add_comm, ← eq_sub_iff_add_eq, RoundRay.Kray_sub_k, h.ha, h.hd,
    h.ray hs, D_eq, lker_eq, Real.sq_sqrt (show 0 ≤ sqS b θ φ from dot_self_nonneg' _)]
  unfold kap'
  ring

lemma test_eq (hs : 0 ≤ s) (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) :
    test a b s (nVec θ φ) = (N.d * k N.a (N.R s)) • ehat b θ φ 0 := by
  change kap a (sqS b θ φ) s • b (nVec θ φ) = _
  rw [h.kap_eq hs, b_eq_adapted htan, smul_smul, h.hd, mul_comm]

lemma dtest_eq (hs : 0 ≤ s) (hb : ContDiff ℝ 1 b)
    (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (i j : Fin 2) :
    fderiv ℝ (test a b s) (nVec θ φ) (ehat b θ φ j) ⬝ᵥ ehat b θ φ i =
    (if i = 0 then Green.Kray N.a N.d N.R (lr N.a N.d N.R) s else k N.a (N.R s)) * N.H i j := by
  rw [dtest_components (h.ha ▸ N.hr.ha) hb hs htan h.hy, h.Kray_eq hs, h.kap_eq hs, h.hH]

end Aligned

/-! ## The coframe and its angular derivative -/

/-- The real adjugate, a linear involution in dimension two. -/
def adj (A : M2) : M2 := !![A 1 1, -A 0 1; -A 1 0, A 0 0]

lemma adj_adj (A : M2) : adj (adj A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

/-- Tangent block of an ambient operator. -/
def block (U : Fin 2 → V3) (A : Endo) : M2 := Matrix.of fun i j => A (U j) ⬝ᵥ U i

/-- `C` realizes the adjugate of the coframe on a tangent plane, preserving the
orthogonal splitting. Its action on the normal line is unrestricted. -/
structure Represents (U : Fin 2 → V3) (n : V3) (C : Endo) (E : M2) : Prop where
  matrix : block U C = adj E
  normal : ∀ i, C n ⬝ᵥ U i = 0
  tangent : ∀ i, C (U i) ⬝ᵥ n = 0

namespace Represents

variable {U : Fin 2 → V3} {n : V3} {C : Endo} {E : M2} (h : Represents U n C E)
include h

lemma entries (i j : Fin 2) : C (U j) ⬝ᵥ U i = adj E i j :=
  congrFun (congrFun h.matrix i) j

lemma components (F : Frame (U 0) (U 1) n) (v : V3) (i : Fin 2) :
    C v ⬝ᵥ U i = adj E i 0 * (v ⬝ᵥ U 0) + adj E i 1 * (v ⬝ᵥ U 1) := by
  conv_lhs => rw [F.decomp v]
  simp only [map_add, map_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, h.entries, h.normal]
  ring

end Represents

/-- Recover the covariant derivatives of the coframe from the ambient adjugate.
All derivatives are taken at fixed affine parameter. -/
def jet (U : Fin 2 → V3) (n : V3) (C : V3 → Endo) : Jet := fun i =>
  adj (block U (fderiv ℝ C n (U i)))

lemma leibniz_entry {N : NonzeroImpactRay} {a s θ φ : ℝ} {b : V3 → V3}
    (h : Aligned N a b θ φ) (hs : 0 ≤ s) (hb : ContDiff ℝ 1 b)
    (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) {C : V3 → Endo}
    (hc : DifferentiableAt ℝ C (nVec θ φ))
    (he : Represents (ehat b θ φ) (nVec θ φ) (C (nVec θ φ)) (frame N s))
    (i : Fin 2) :
    fderiv ℝ (fun x => C x (test a b s x)) (nVec θ φ) (ehat b θ φ i) ⬝ᵥ ehat b θ φ i =
      (adj (frame N s) i 0 * (Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.H 0 i) +
       adj (frame N s) i 1 * (k N.a (N.R s) * N.H 1 i)) +
      N.d * k N.a (N.R s) * block (ehat b θ φ)
        (fderiv ℝ C (nVec θ φ) (ehat b θ φ i)) i 0 := by
  rw [fderiv_clm_apply hc (dtest (h.ha ▸ N.hr.ha) hb hs h.hy)]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_dotProduct]
  rw [he.components (hat_frame b θ φ), h.dtest_eq hs hb htan, h.dtest_eq hs hb htan,
    h.test_eq hs htan, map_smul, smul_dotProduct]
  simp [block]

/-- The angular Leibniz identity is a consequence of the differential of the
ambient adjugate and of the comparison-ray equation. -/
theorem leibniz {N : NonzeroImpactRay} {a s θ φ : ℝ} {b : V3 → V3}
    (h : Aligned N a b θ φ) (hs : 0 ≤ s) (hb : ContDiff ℝ 1 b)
    (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) {C : ℝ → V3 → Endo}
    (hc : DifferentiableAt ℝ (C s) (nVec θ φ))
    (he : Represents (ehat b θ φ) (nVec θ φ) (C s (nVec θ φ)) (frame N s)) :
    divZS (fun t x => C t x (test a b t x)) s (θ, φ) =
      xLie N (fun t => jet (ehat b θ φ) (nVec θ φ) (C t)) s + N.linI s := by
  have hx : ∀ k, frame N s 0 k = N.x s k := fun _ => rfl
  have hy : ∀ k, frame N s 1 k = N.y s k := fun _ => rfl
  simp only [divZS, divD]
  rw [trace_hat _ b, leibniz_entry h hs hb htan hc he, leibniz_entry h hs hb htan hc he]
  simp only [xLie, L, jet, adj, NonzeroImpactRay.linI, wedge, NonzeroImpactRay.rowOf,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hx, hy]
  ring

end

end NullPenrose.Characteristic.Momentum
