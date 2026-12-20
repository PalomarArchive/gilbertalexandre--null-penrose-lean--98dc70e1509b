module

public import NullPenrose.Characteristic.CollarInvariant

/-!
# Maxwell two-forms in the affine null frame

All six electromagnetic components are present. We compute the Hodge
dual using the oriented frame with volume density q and the inverse
metric with off-diagonal null block. No hypothesis eliminates the
outgoing tangential components.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

open Matrix

/-- Electric and magnetic scalars, and the two mixed screen one-forms
raised with the round screen metric. -/
structure Maxwell where
  P : ℝ × V3 → ℝ
  B : ℝ × V3 → ℝ
  t : ℝ × V3 → V3
  j : ℝ × V3 → V3
  hP : ContDiff ℝ 1 P
  hB : ContDiff ℝ 1 B
  ht : ContDiff ℝ 1 t
  hj : ContDiff ℝ 1 j
  tt : ∀ z, z.2 ⬝ᵥ z.2 = 1 → t z ⬝ᵥ z.2 = 0
  jt : ∀ z, z.2 ⬝ᵥ z.2 = 1 → j z ⬝ᵥ z.2 = 0

namespace Maxwell

variable (M : Maxwell) (F : Fields)

/-- Evaluation on vectors in the spacetime tangent plane. -/
def form (z : ℝ × V3) (a b : E) : ℝ :=
  M.P z * (a.1 * b.2.1 - a.2.1 * b.1) + F.q z * M.B z * triple z.2 a.2.2 b.2.2 +
    (a.1 * (M.t z ⬝ᵥ b.2.2) - b.1 * (M.t z ⬝ᵥ a.2.2)) +
    (a.2.1 * (M.j z ⬝ᵥ b.2.2) - b.2.1 * (M.j z ⬝ᵥ a.2.2))

lemma form_add (z : ℝ × V3) (a b c : E) :
    M.form F z (a + b) c = M.form F z a c + M.form F z b c := by
  simp only [form, Prod.fst_add, Prod.snd_add, triple_add_mid, dotProduct_add]
  ring

lemma form_smul (z : ℝ × V3) (a b : E) (c : ℝ) :
    M.form F z (c • a) b = c * M.form F z a b := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, triple_smul_mid, dotProduct_smul, smul_eq_mul]
  ring

lemma form_swap (z : ℝ × V3) (a b : E) : M.form F z b a = - M.form F z a b := by
  rw [form, form, triple_swap23 z.2 a.2.2 b.2.2]
  ring

lemma form_self (z : ℝ × V3) (a : E) : M.form F z a a = 0 := by
  linarith [M.form_swap F z a a]

lemma form_pair (z : ℝ × V3) : M.form F z ell other = M.P z := by
  simp [form, ell, other, triple_zero_right]

lemma form_ell (z : ℝ × V3) (e : V3) : M.form F z ell (horizontal e) = M.t z ⬝ᵥ e := by
  simp [form, ell, horizontal, triple]

lemma form_other (z : ℝ × V3) (e : V3) : M.form F z other (horizontal e) = M.j z ⬝ᵥ e := by
  simp [form, other, horizontal, triple]

lemma form_screen (z : ℝ × V3) (e f : V3) :
    M.form F z (horizontal e) (horizontal f) = F.q z * M.B z * triple z.2 e f := by
  simp [form, horizontal]

lemma form_area (s θ φ : ℝ) :
    M.form F (s, nVec θ φ) (horizontal (eθ θ φ)) (horizontal (eφ θ φ)) =
      F.q (s, nVec θ φ) * M.B (s, nVec θ φ) := by
  rw [M.form_screen, triple, eθ_cross_eφ]
  simp only [nVec_unit, mul_one]

/-- Hodge star in the oriented null frame. -/
def dual : Maxwell where
  P := M.B
  B z := -M.P z
  t z := -(z.2 ⨯₃ M.t z)
  j z := z.2 ⨯₃ M.j z
  hP := M.hB
  hB := M.hP.neg
  ht := (crossBL.isBoundedBilinearMap.contDiff.comp (contDiff_snd.prodMk M.ht)).neg
  hj := crossBL.isBoundedBilinearMap.contDiff.comp (contDiff_snd.prodMk M.hj)
  tt z _ := by rw [neg_dotProduct, cross_self_dot, neg_zero]
  jt z _ := cross_self_dot _ _

/-- In this frame raising both indices exchanges the two null slots
with minus signs and multiplies each screen slot by the inverse area
density. The six identities compute the complementary minors of the
oriented volume form acting on the raised two-form. -/
theorem hodge (s θ φ : ℝ) :
    let z := (s, nVec θ φ)
    let q := F.q z
    let e := horizontal (eθ θ φ)
    let f := horizontal (eφ θ φ)
    let A := M.form F z
    let D := M.dual.form F z
    D ell other = q * (A e f / q^2) ∧
    D e f = -q * A ell other ∧
    D ell e = -q * (-A ell f / q) ∧
    D ell f = q * (-A ell e / q) ∧
    D other e = q * (-A other f / q) ∧
    D other f = -q * (-A other e / q) := by
  have hq := F.q_pos (s, nVec θ φ)
  simp only [form_pair, form_area, form_ell, form_other, dual, neg_dotProduct,
    nVec_cross_dot_eθ, nVec_cross_dot_eφ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

lemma dual_twice (z : ℝ × V3) (hz : z.2 ⬝ᵥ z.2 = 1) (a b : E) :
    M.dual.dual.form F z a b = -M.form F z a b := by
  have ht := (dotProduct_comm z.2 (M.t z)).trans (M.tt z hz)
  have hj := (dotProduct_comm z.2 (M.j z)).trans (M.jt z hz)
  simp only [dual, form, map_neg, neg_neg, cross_cross_eq_smul_sub_smul', ht, hj, hz,
    zero_smul, one_smul, zero_sub, neg_dotProduct]
  ring

/-- Contract the second slot using the inverse metric in the null frame. -/
def contraction (s θ φ : ℝ) (a b : E) : ℝ :=
  let z := (s, nVec θ φ)
  let A := M.form F z
  let e := horizontal (eθ θ φ)
  let f := horizontal (eφ θ φ)
  (-(A a ell * A b other + A a other * A b ell)) +
    (A a e * A b e + A a f * A b f) / F.q z

/-- Maxwell stress with the normalization of the Einstein equation. -/
def stress (s θ φ : ℝ) (a b : E) : ℝ :=
  M.contraction F s θ φ a b + M.dual.contraction F s θ φ a b

theorem stress_null (s θ φ : ℝ) :
    let z := (s, nVec θ φ)
    M.stress F s θ φ ell ell = 2 * (M.t z ⬝ᵥ M.t z) / F.q z := by
  have ht : M.t (s, nVec θ φ) ⬝ᵥ nVec θ φ = 0 := M.tt _ (nVec_unit θ φ)
  simp only [stress, contraction, form_self, form_pair, form_ell, dual, neg_dotProduct,
    nVec_cross_dot_eθ, nVec_cross_dot_eφ]
  rw [(frameS θ φ).dot_eq _ (M.t _), ht]
  ring

theorem stress_cross (s θ φ : ℝ) :
    let z := (s, nVec θ φ)
    M.stress F s θ φ ell other = M.P z ^ 2 + M.B z ^ 2 := by
  dsimp only [stress, contraction]
  rw [M.form_swap F _ ell other, M.dual.form_swap F _ ell other]
  simp only [form_self, form_pair, form_ell, form_other, dual, neg_dotProduct,
    nVec_cross_dot_eθ, nVec_cross_dot_eφ]
  ring

end Maxwell

end Collar

end

end NullPenrose.Characteristic
