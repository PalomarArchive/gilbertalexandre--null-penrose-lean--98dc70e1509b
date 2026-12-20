module

public import NullPenrose.Characteristic.CollarMetric

/-!
# Covariant differentiation along the null cylinder

The round correction in ambient coordinates makes this connection
tangent-preserving. It is symmetric, metric-compatible and affine along
the distinguished null rays.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus

namespace Collar

/-- The correction to the ambient derivative for the product of a flat
coordinate plane and the round sphere. -/
def roundΓ (z : ℝ × V3) (a b : E) : E := horizontal ((a.2.2 ⬝ᵥ b.2.2) • z.2)

/-- Covariant derivatives of angular components are ordinary derivatives
with their normal components removed. -/
lemma normal_correction (z : ℝ × V3) {a b d : E}
    (hd : d.2.2 ⬝ᵥ z.2 + b.2.2 ⬝ᵥ a.2.2 = 0) :
    d + roundΓ z a b = proj z.2 d := by
  rw [dotProduct_comm b.2.2] at hd
  have h := eq_neg_of_add_eq_zero_left hd
  simp [proj, roundΓ, horizontal, tproj, h]
  ext <;> simp

/-- A curve through a unit vector with prescribed tangent speed. -/
lemma sphere_curve {x v : V3} (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ x = 0) :
    ∃ c : ℝ → V3, c 0 = x ∧ HasDerivAt c v 0 ∧ ∀ t, c t ⬝ᵥ c t = 1 := by
  by_cases hz : v = 0
  · exact ⟨fun _ => x, rfl, hz.symm ▸ hasDerivAt_const (0 : ℝ) x, fun _ => hx⟩
  let r := Real.sqrt (v ⬝ᵥ v)
  have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_not_ge (fun h => hz (eq_zero_of_dot_self_le h)))
  have hs : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dot_self_nonneg' _)
  let e := r⁻¹ • v
  have he : e ⬝ᵥ e = 1 := by
    rw [show e = r⁻¹ • v from rfl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← hs]
    field_simp
  have hxe : x ⬝ᵥ e = 0 := by rw [dotProduct_comm]; simp [e, smul_dotProduct, hv]
  refine ⟨fun t => gc x e (t * r), by simp [gc_zero], ?_, fun t => gc_unit hx he hxe _⟩
  have h := (hasDerivAt_gc_zero x e).scomp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).mul_const r) (by simp)
  rw [one_mul, show r • e = v from smul_inv_smul₀ hr.ne' _] at h
  exact h

lemma tangent_velocity {V : ℝ × V3 → V3} (hV : ContDiff ℝ 1 V)
    (h : ∀ y, y.2 ⬝ᵥ y.2 = 1 → V y ⬝ᵥ y.2 = 0)
    (z : ℝ × V3) (hx : z.2 ⬝ᵥ z.2 = 1) {a : E} (ha : Tan z.2 a) :
    fderiv ℝ V z (foot a) ⬝ᵥ z.2 + V z ⬝ᵥ a.2.2 = 0 := by
  obtain ⟨c, hc, hd, hunit⟩ := sphere_curve hx ha
  let y := fun t => (z.1 + t * a.1, c t)
  have hy : y 0 = z := by simp [y, hc]
  have hy' : HasDerivAt y (foot a) 0 := by
    have h₁ := (((hasDerivAt_id' (0 : ℝ)).mul_const a.1).const_add z.1).prodMk hd
    rw [one_mul] at h₁
    exact h₁
  have hv := ((hV.differentiable one_ne_zero) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hy' hy.symm
  have he : (fun t => V (y t) ⬝ᵥ c t) = (fun _ => 0) := funext fun t => h _ (hunit t)
  have hh : HasDerivAt (fun t => V (y t) ⬝ᵥ c t)
      (fderiv ℝ V z (foot a) ⬝ᵥ c 0 + V (y 0) ⬝ᵥ a.2.2) 0 := by
    let vec := fderiv ℝ V z (foot a)
    have hd' (i : Fin 3) := (hasDerivAt_pi.mp hv i).mul (hasDerivAt_pi.mp hd i)
    have hd'' := ((hd' 0).add (hd' 1)).add (hd' 2)
    simp only [dot3]
    convert hd'' using 1
    · rfl
    simp only [Function.comp_apply]
    ring
  rw [he, hc, hy] at hh
  exact hh.unique (hasDerivAt_const _ _)

namespace Fields

variable (F : Fields)

/-- Ambient expression of the induced Levi-Civita connection along the
hypersurface. The extra round term is normal in the ambient representation. -/
def conn (z : ℝ × V3) (a b : E) : E := roundΓ z a b + F.Γ z a b

lemma conn_symmetric (z : ℝ × V3) (a b : E) : F.conn z a b = F.conn z b a := by
  rw [conn, conn, roundΓ, roundΓ, F.Γ_symmetric, dotProduct_comm]

lemma conn_metric (z : ℝ × V3) {a b c : E} (hc : Tan z.2 c) :
    F.metric (atH z) (F.conn z a b) c = F.metric (atH z) (F.Γ z a b) c := by
  rw [conn, F.metric_add, F.metric_atH]
  simp only [Tan] at hc
  simp [roundΓ, horizontal, smul_dotProduct, dotProduct_comm z.2 c.2.2, hc]

lemma conn_compatible (z : ℝ × V3) {a b c : E} (ha : Tan z.2 a) (hb : Tan z.2 b)
    (hc : Tan z.2 c) :
    fderiv ℝ (fun y => F.metric y b c) (atH z) a =
      F.metric (atH z) (F.conn z a b) c + F.metric (atH z) b (F.conn z a c) := by
  rw [F.Γ_metric z ha hb hc, F.conn_metric z hc, F.metric_symm (atH z) b (F.conn z a c),
    F.conn_metric z hb, F.metric_symm (atH z) b]

lemma conn_affine (z : ℝ × V3) : F.conn z ell ell = 0 := by
  rw [conn, F.geodesic]
  simp [roundΓ, ell, horizontal]

/-- The induced covariant derivative of an ambient representation of a
tangent field on the null surface. -/
def cov (z : ℝ × V3) (a : E) (B : ℝ × V3 → E) : E :=
  fderiv ℝ B z (foot a) + F.conn z a (B z)

lemma cov_tan (z : ℝ × V3) (hx : z.2 ⬝ᵥ z.2 = 1) {a : E} (ha : Tan z.2 a)
    {B : ℝ × V3 → E} (hB : ContDiff ℝ 1 B)
    (ht : ∀ y, y.2 ⬝ᵥ y.2 = 1 → Tan y.2 (B y)) : Tan z.2 (F.cov z a B) := by
  have hV : ContDiff ℝ 1 (fun y => (B y).2.2) := hB.snd.snd
  have h := tangent_velocity hV ht z hx ha
  have hd : fderiv ℝ (fun y => (B y).2.2) z (foot a) = (fderiv ℝ B z (foot a)).2.2 := by
    let L : E →L[ℝ] V3 := (ContinuousLinearMap.snd ℝ ℝ V3).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × V3))
    change fderiv ℝ (L ∘ B) z (foot a) = _
    rw [fderiv_comp z L.differentiableAt ((hB.differentiable one_ne_zero) z),
      L.hasFDerivAt.fderiv]
    rfl
  rw [hd] at h
  rw [cov, conn, ← add_assoc, normal_correction z (a := a) (b := B z) h]
  have h1 := proj_tan hx (fderiv ℝ B z (foot a))
  have h2 := F.Γ_tan z hx ha (ht _ hx)
  simp only [Tan, Prod.snd_add, add_dotProduct] at h1 h2 ⊢
  rw [h1, h2, add_zero]

lemma Γ_C1 (a b : E) : ContDiff ℝ 1 (fun z => F.Γ z a b) := by
  have hW : ContDiff ℝ 1 F.W := F.hW.of_le (by norm_num)
  have hq : ContDiff ℝ 1 F.q := F.q_C2.of_le (by norm_num)
  have hw (c : V3) : ContDiff ℝ 1 (fun z => F.W z ⬝ᵥ c) := F.read_shift_C1 c
  have hu (c : V3) : ContDiff ℝ 1 (fun z => F.U z ⬝ᵥ c) := contDiff_dot F.U_C1 contDiff_const
  have ha : ContDiff ℝ 1 (fun z => (a.1 * b.2.1 + b.1 * a.2.1) / F.q z) :=
    contDiff_const.div hq (fun z => (F.q_pos z).ne')
  unfold Γ
  apply ContDiff.prodMk
  · exact ((((F.piN_C1.mul hq).mul contDiff_const).add
      (contDiff_const.mul (hw _))).add (contDiff_const.mul (hw _)))
  apply ContDiff.prodMk
  · exact ((((F.rho_C1.mul hq).mul contDiff_const).sub
      (contDiff_const.mul (hw _))).sub (contDiff_const.mul (hw _)))
  · apply ContDiff.sub
    · apply ContDiff.add
      · apply ContDiff.add
        · apply ContDiff.add
          · exact (F.rho_C1.smul contDiff_const).add (F.piN_C1.smul contDiff_const)
          · exact ha.smul hW
        · exact (hu _).smul contDiff_const
      · exact (hu _).smul contDiff_const
    · exact (contDiff_const (c := a.2.2 ⬝ᵥ b.2.2)).smul F.U_C1

lemma conn_C1 (a b : E) : ContDiff ℝ 1 (fun z => F.conn z a b) := by
  have hh : ContDiff ℝ 1 (fun z => roundΓ z a b) :=
    contDiff_const.prodMk (contDiff_const.prodMk
      ((contDiff_const (c := a.2.2 ⬝ᵥ b.2.2)).smul contDiff_snd))
  exact hh.add (F.Γ_C1 a b)

lemma conn_ell_other (z : ℝ × V3) :
    F.conn z ell other = (0, 0, (1 / F.q z) • F.W z) := by
  rw [conn, F.Γ_ell_other]
  simp [roundΓ, ell, other, horizontal]

lemma conn_ell (z : ℝ × V3) (e : V3) :
    F.conn z ell (horizontal e) = (F.W z ⬝ᵥ e, 0, F.rho z • e) := by
  rw [conn, F.Γ_ell]
  simp [roundΓ, ell, horizontal]

lemma conn_other (z : ℝ × V3) (e : V3) :
    F.conn z other (horizontal e) = (0, -(F.W z ⬝ᵥ e), F.piN z • e) := by
  rw [conn, F.Γ_other]
  simp [roundΓ, other, horizontal]

lemma conn_screen (z : ℝ × V3) (e f : V3) :
    F.conn z (horizontal e) (horizontal f) =
      (F.piN z * F.q z * (e ⬝ᵥ f), F.rho z * F.q z * (e ⬝ᵥ f),
      (e ⬝ᵥ f) • z.2 + ((F.U z ⬝ᵥ e) • f + (F.U z ⬝ᵥ f) • e - (e ⬝ᵥ f) • F.U z)) := by
  rw [conn, F.Γ_screen]
  simp [roundΓ, horizontal]

end Fields

end Collar

end

end NullPenrose.Characteristic
