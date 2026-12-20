module

public import NullPenrose.Characteristic.CollarEinstein
public import NullPenrose.Characteristic.ChargedInvariant

/-!
# Moving cuts of an affine null collar

We differentiate actual spherical great circles lifted to the graph. Their
covariant accelerations compute the second fundamental form, including the
Laplacian, torsion, and quadratic slope terms in the moving-break formula.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

def graphPoint (T : V3 → ℝ) (x : V3) : ℝ × V3 := (T x, x)

def cutDir (T : V3 → ℝ) (x e : V3) : E := (tgrad T x ⬝ᵥ e, 0, e)

def cutCurve (T : V3 → ℝ) (x e : V3) (t : ℝ) : E :=
  atH (graphPoint T (gc x e t))

def cutVelocity (T : V3 → ℝ) (x e : V3) (t : ℝ) : E :=
  cutDir T (gc x e t) (-sin t • x + cos t • e)

lemma cutVelocity_zero (T : V3 → ℝ) (x e : V3) : cutVelocity T x e 0 = cutDir T x e := by
  simp [cutVelocity, gc_zero]

lemma cutCurve_deriv {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) {x e : V3}
    (hx : x ⬝ᵥ x = 1) (he : e ⬝ᵥ e = 1) (hxe : x ⬝ᵥ e = 0) (t : ℝ) :
    HasDerivAt (cutCurve T x e) (cutVelocity T x e t) t := by
  have hg := hasDerivAt_gc x e t
  have htan : (-sin t • x + cos t • e) ⬝ᵥ gc x e t = 0 := by
    have h := hasDerivAt_dot hg hg
    rw [show (fun t => gc x e t ⬝ᵥ gc x e t) = fun _ => 1 from funext (gc_unit hx he hxe)] at h
    have heq := h.unique (hasDerivAt_const t 1)
    rw [dotProduct_comm (gc x e t)] at heq
    linarith
  rw [cutVelocity, cutDir, tgrad_dot_tan htan]
  exact (((hT.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hg).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk hg)

lemma cutVelocity_deriv {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) {x : V3}
    (hx : x ⬝ᵥ x = 1) (e : V3) :
    deriv (cutVelocity T x e) 0 = (fderiv ℝ (tgrad T) x e ⬝ᵥ e, 0, -x) := by
  have hg := ((contDiff_tgrad hT).differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x e) (gc_zero x e).symm
  have h := hasDerivAt_dot hg (hasDerivAt_gc' x e 0)
  have hd := h.prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_gc' x e 0))
  unfold cutVelocity
  simpa [Function.comp_def, gc_zero, dotProduct_neg, tgrad_tan T x hx, cutDir]
    using hd.deriv

namespace Fields

variable (F : Fields)

/-- Future null normal normalized against the affine generator. -/
def cutNormal (T : V3 → ℝ) (x : V3) : E :=
  let z := graphPoint T x
  let d := tgrad T x
  ((d ⬝ᵥ d) / (2 * F.q z), 1, (1 / F.q z) • d)

lemma cutNormal_tan (T : V3 → ℝ) {x : V3} (hx : x ⬝ᵥ x = 1) :
    Tan x (F.cutNormal T x) := by simp [Tan, cutNormal, smul_dotProduct, tgrad_tan T x hx]

theorem cutNormal_null (T : V3 → ℝ) (x : V3) :
    F.metric (atH (graphPoint T x)) (F.cutNormal T x) (F.cutNormal T x) = 0 ∧
    F.metric (atH (graphPoint T x)) (F.cutNormal T x) ell = -1 ∧
    ∀ e, F.metric (atH (graphPoint T x)) (F.cutNormal T x) (cutDir T x e) = 0 := by
  have hq := (F.q_pos (graphPoint T x)).ne'
  simp only [metric_atH, cutNormal, cutDir, ell, smul_dotProduct, dotProduct_smul,
    dotProduct_zero, smul_eq_mul]
  refine ⟨?_, ?_, fun e => ?_⟩ <;> field_simp <;> ring

theorem induced_metric (T : V3 → ℝ) (x e f : V3) :
    F.metric (atH (graphPoint T x)) (cutDir T x e) (cutDir T x f) =
      F.q (graphPoint T x) * (e ⬝ᵥ f) := by simp [metric_atH, cutDir]

def cutW (T : V3 → ℝ) (x : V3) : V3 :=
  F.W (graphPoint T x) - F.rho (graphPoint T x) • tgrad T x

theorem cutW_eq (T : V3 → ℝ) (x e : V3) :
    let z := graphPoint T x
    (-F.metric (atH z) (F.cutNormal T x) (F.conn z (cutDir T x e) ell)) = F.cutW T x ⬝ᵥ e := by
  have hq := (F.q_pos (graphPoint T x)).ne'
  simp [metric_atH, conn, roundΓ, Γ, horizontal, cutDir, cutNormal, cutW, ell, sub_dotProduct,
    smul_dotProduct, dotProduct_smul]
  field_simp
  ring

def cutAccel (T : V3 → ℝ) (x e : V3) : E :=
  deriv (cutVelocity T x e) 0 + F.conn (graphPoint T x) (cutDir T x e) (cutDir T x e)

def cutForm (T : V3 → ℝ) (x e : V3) : ℝ :=
  - F.metric (atH (graphPoint T x)) (F.cutNormal T x) (F.cutAccel T x e)

lemma cutForm_eq {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) {x e : V3}
    (hx : x ⬝ᵥ x = 1) (he : e ⬝ᵥ e = 1) :
    let z := graphPoint T x
    let d := tgrad T x
    F.cutForm T x e =
      F.piN z * F.q z + fderiv ℝ (tgrad T) x e ⬝ᵥ e +
      2 * (d ⬝ᵥ e) * (F.W z ⬝ᵥ e) - 2 * (F.U z ⬝ᵥ e) * (d ⬝ᵥ e) + d ⬝ᵥ F.U z +
      F.rho z * (d ⬝ᵥ d) / 2 - 2 * F.rho z * (d ⬝ᵥ e)^2 := by
  have hq := (F.q_pos (graphPoint T x)).ne'
  simp [cutForm, metric_atH, cutAccel, cutVelocity_deriv hT hx, conn, roundΓ, Γ,
    horizontal, cutDir, cutNormal, he, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_sub, graphPoint]
  simp only [graphPoint] at hq
  field_simp
  ring

def cutExpansion (T : V3 → ℝ) (θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  (F.cutForm T x (eθ θ φ) + F.cutForm T x (eφ θ φ)) / F.q (graphPoint T x)

theorem cutExpansion_eq {T : V3 → ℝ} (hT : ContDiff ℝ 2 T) (θ φ : ℝ) :
    let x := nVec θ φ
    let z := graphPoint T x
    let d := tgrad T x
    F.cutExpansion T θ φ = F.p z +
      (lapS T θ φ + 2 * (d ⬝ᵥ F.W z) - F.rho z * (d ⬝ᵥ d)) / F.q z := by
  let x := nVec θ φ
  let z := graphPoint T x
  have hq := (F.q_pos z).ne'
  have hd (b : V3) : tgrad T x ⬝ᵥ b =
      (tgrad T x ⬝ᵥ eθ θ φ) * (b ⬝ᵥ eθ θ φ) + (tgrad T x ⬝ᵥ eφ θ φ) * (b ⬝ᵥ eφ θ φ) := by
    rw [(frameS θ φ).dot_eq, tgrad_tan T _ (nVec_unit θ φ), zero_mul, add_zero]
  dsimp only [cutExpansion]
  rw [F.cutForm_eq hT (nVec_unit θ φ) (eθ_dot_self θ φ),
    F.cutForm_eq hT (nVec_unit θ φ) (eφ_dot_self θ φ), lapS_div hT, divS, hd (F.U z),
    hd (F.W z), hd (tgrad T x), piN]
  dsimp only [z, x] at hq ⊢
  field_simp
  ring

end Fields

end Collar

end

end NullPenrose.Characteristic
