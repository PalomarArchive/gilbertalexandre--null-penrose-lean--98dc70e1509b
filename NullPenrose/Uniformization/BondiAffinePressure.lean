module

public import NullPenrose.Uniformization.BondiAffineGraph

/-!
# Transverse expansion at affine infinity

The translation of the affine cuts contributes the round
Laplacian of the intercept. Integrating over the original sky
removes this term after the conformal change of measure.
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

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

variable (O : Observer) (S : Expansion)
variable {R : ℝ → V3 → ℝ} {U : V3 → ℝ}

/-- Graph expansion before rescaling the generator. -/
def graphPressure (R : ℝ → V3 → ℝ) (s : ℝ) (y : V3) :=
  let v := level O (R s y) y
  let F := flux O S R s y
  S.p (v,y) + divergence (flux O S R s) y / v +
    2 * (S.w (v,y) ⬝ᵥ F) / v + S.κ (v,y) * (logSlope O R s y ⬝ᵥ F)

def laplacian (U : V3 → ℝ) (x : Sph) :=
  divergence (tgrad U) (pt x)

lemma graph_pressure_limit {x : Sph} (L : Levels R U (pt x)) :
    Tendsto (fun t => level O (R t (pt x)) (pt x)^2 * graphPressure O S R t (pt x) +
      level O (R t (pt x)) (pt x) * (1 + divergence O.b (pt x))) atTop
      (𝓝 (2 * S.m x + laplacian U x / O.f (pt x))) := by
  have h := L.radial_graph O
  have hF := flux_limit O S L
  have hw := (tendsto_dot ((S.connection x).comp h) hF).const_mul 2
  have hκ := ((S.lapse x).comp h).mul (tendsto_dot (logSlope_limit O L) hF)
  have hd := (laplace_limit O S L).div_const (O.f (pt x))
  have h₁ := ((((S.pressure x).comp h).add hd).add hw).add hκ
  rw [dotProduct_neg, mul_neg, zero_mul, add_zero, add_div,
    mul_div_cancel_left₀ _ (O.fpos _).ne', add_left_comm, add_assoc,
    show ∀ z q : ℝ, z + (q + -z) = q by intros; ring] at h₁
  refine h₁.congr' ?_
  filter_upwards [L.positive] with t ht
  simp only [Function.comp_apply, graphPressure, smul_dotProduct, smul_eq_mul]
  have he : R t (pt x) = level O (R t (pt x)) (pt x) * O.f (pt x) :=
    (div_mul_cancel₀ _ (O.fpos _).ne').symm
  generalize hv : level O (R t (pt x)) (pt x) = v
  rw [hv] at he
  have hp : 0 < v := hv ▸ level_positive O ht _
  rw [he]
  field_simp [(O.fpos _).ne']
  ring

lemma observed_graph_limit {x : Sph} (L : Levels R U (pt x)) :
    Tendsto (fun t => R t (pt x)^2 * (O.f (pt x) * graphPressure O S R t (pt x)) +
      R t (pt x)) atTop (𝓝 (2 * S.boostedMass O (sky O x) + factor O x ^ 2 * laplacian U x)) := by
  have h := (graph_pressure_limit O S L).const_mul (factor O x ^ 3)
  rw [S.boosted_eq, transformed_apply, factor]
  rw [factor,
    show O.f (pt x)^3 * (2 * S.m x + laplacian U x / O.f (pt x)) =
      2 * (O.f (pt x)^3 * S.m x) + O.f (pt x)^2 * laplacian U x by
      field_simp [(O.fpos _).ne']] at h
  refine h.congr fun t => ?_
  rw [level, Expansion.div_b]
  field_simp [(O.fpos _).ne']
  ring

abbrev Bundle := V3 → Ray

namespace Bundle
variable (B : Bundle)

def sectionRadius (s : ℝ) (x : V3) := (B x).radius s

def offset (x : V3) := (B x).intercept

def pressure (s : ℝ) (x : V3) :=
  (B x).lapse (sectionRadius B s x) *
    (O.f x * graphPressure O S (sectionRadius B) s x)

def mass (s : ℝ) (x : Sph) :=
  sectionRadius B s (pt x) ^ 2 * pressure O S B s (pt x) + s

def terminal (x : Sph) :=
  2 * S.boostedMass O (sky O x) + factor O x ^ 2 * laplacian (offset B) x - offset B (pt x)

theorem affine_limit {x : Sph} (L : Levels (sectionRadius B) (offset B) (pt x)) :
    Tendsto (fun s => mass O S B s x) atTop (𝓝 (terminal O S B x)) := by
  let b := B (pt x)
  have h₁ := (b.lapse_tendsto.comp b.radius_tendsto).mul (observed_graph_limit O S L)
  have h₂ := b.deficit_order.lower.comp b.radius_tendsto
  have h := (h₁.add h₂).sub b.radius_shift
  rw [one_mul, add_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, pow_one, Ray.deficit, b, mass, pressure, sectionRadius]
  ring

end Bundle

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
