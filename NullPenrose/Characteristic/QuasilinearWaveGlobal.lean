module

public import NullPenrose.Characteristic.QuasilinearWaveRecover
public import NullPenrose.Restart.CornerContinuation

/-!
# Changing spatial scales for a globally continued characteristic equation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Reduction
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}

variable {P : Principal F} {A : Symbol} {L₀ L δ : ℝ}
variable {f g : Slice → F} {B : ℝ → Slice → F} {U V : ℝ} {K : Set Plane}

theorem positive_scaled {M : Coeff} (h : Positive M) {r : ℝ} (hr : 0 < r) :
    Positive (r • M) := by
  intro x hx
  refine (mul_pos hr (h x hx)).trans_eq ?_
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem section_rescaled (h : ∀ i j, A i j = A j i)
    (h₀ : 0 < L₀) (L : ℝ) :
    sectionMatrix L A = (L₀^2 * (L^2)⁻¹) • sectionMatrix L₀ A := by
  have hc {x : ℝ} : x * (L^2)⁻¹ = (L₀^2 * (L^2)⁻¹) * (x * (L₀^2)⁻¹) := by
    rw [mul_comm (L₀^2),mul_mul_mul_comm,mul_inv_cancel₀ (by positivity),mul_one,mul_comm]
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul]
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [section_zero,section_zero,hc]
  · rw [section_cross,section_cross,hc]
  · rw [section_symmetric L h,section_symmetric L₀ h,section_cross,section_cross,hc]
  rw [section_angular,section_angular,hc]

/-- The continuation can be chosen first. The spatial period can then
grow to accommodate the compact support of the prescribed correction. -/
theorem global_rescaled (h : P.Global L₀) (h₀ : 0 < L₀) (hL : 0 < L) :
    P.Global L := by
  intro z
  obtain ⟨⟨ha,hb⟩,hc⟩ := h z
  refine ⟨⟨?_,?_⟩,hc⟩
  · rwa [lapse_eq,← lapse_eq L₀]
  rw [section_rescaled hc h₀ L]
  exact positive_scaled hb (by positivity)

theorem normalized_coefficients (h : P.Global L) (z : Point × F) :
    Symmetric ((P.normalized L).C z) ∧ Positive ((P.normalized L).C z) := by
  have hh := h (decode L z.1,z.2)
  refine ⟨?_,positive_scaled hh.1.2 (reciprocal_pos _)⟩
  intro i j
  exact congrArg (fun x : ℝ => P.factor L z • x) (section_symmetric L hh.2 i j)

theorem solve_normalized [FiniteDimensional ℝ F] (h : P.Global L)
    (hA : Approximation P.reduced f g B U V K)
    (ht : (0:ℝ) ∈ Ioo a b) (hL : 0 < L) (hδ : 0 < δ)
    (hx : ∀ ε > 0, ∀ p : Point, B ε (decode L p) ≠ 0 → ‖p.2‖ < 1/3) :
    ∃ ρ, (((P.normalized L).perturbation (g ∘ decode L)).periodize L).Hyperbolic a b ρ ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ w,
        ((P.normalized L).perturbation (g ∘ decode L)).Interior L
          (fun p => P.factor L (p,g (decode L p)) • B ε (decode L p)) a b 0 δ w ∧
        ∀ q ∈ Transverse.slab ε V K, ε ≤ U → encode L q ∈ region a b →
          ‖(encode L q).2‖ ≤ 1/4 → P.op (g + w ∘ encode L) q = 0 := by
  have hu := hA.smooth.comp (decode L).contDiff
  have hφ : ContDiff ℝ ∞ (fun p => P.factor L (p,g (decode L p))) :=
    (P.factor_smooth L).comp (contDiff_id.prodMk hu)
  obtain ⟨ρ,hρ,he⟩ := (P.normalized_regular L).corner_solve hA hu hφ ht hL hδ
    (fun _ _ _ => (normalized_coefficients h _).1)
    (fun _ _ => (normalized_coefficients h _).2) hx
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with ε hh hε
  obtain ⟨w,hw,_⟩ := hh
  refine ⟨w,hw,fun q hq hU ht hx => recover_slab P hA hL hε hU hw hq ht hx ?_ ?_⟩
  · exact congrFun (P.op_eq hA.smooth).symm _
  exact fun _ _ => Ioo_subset_Icc_self (h _).1.1

end NullPenrose.Characteristic.Quasilinear.Wave
