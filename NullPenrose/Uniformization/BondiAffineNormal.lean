module

public import NullPenrose.Uniformization.BondiAffineScreen

/-!
# Connection and matter in the affine foliation

We keep the original generator labels. The change of the screen
normal includes the derivative of the full lapse along a section,
including its angular dependence. The contracted matter tensor on
that graph obeys the cone bound by a null rotation followed by the
rescaling of the affine tangent.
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

structure Radiation where
  j : Base3 → ℝ
  e : Base3 → ℝ
  J : Base3 → V3

namespace Gauge
variable (D : Gauge) (O : Observer) (S : Expansion) (T : Radiation)

def Calibrated := ∀ (y : V3), y ⬝ᵥ y = 1 → ∀ t ≥ D.origin y,
  D.κ (t,y) = S.κ (level O t y,y) / O.f y

def scale (s : ℝ) (y : V3) := O.f y * (D.rays y).lapse (D.R s y)

lemma scale_pos (s : ℝ) (y : V3) : 0 < D.scale O s y :=
  mul_pos (O.fpos y) ((D.rays y).lapse_positive _)

lemma affine_speed (s : ℝ) (y : V3) :
    HasDerivAt (fun t => D.tilted O t y) (D.scale O s y)⁻¹ s := by
  rw [scale,mul_inv_rev,← div_eq_mul_inv]
  exact ((D.rays y).radius_derivative s).div_const (O.f y)

def logLapse (s : ℝ) (y : V3) := log ((D.rays y).lapse (D.R s y))

def cometric (s : ℝ) (y : V3) := reciprocal (follows O D.R S.A s y)

def connection (s : ℝ) (y : V3) :=
  let r := D.tilted O s y
  let d := r • logSlope O D.R s y
  let B := r⁻¹ • ContinuousLinearMap.id ℝ V3 + S.σ r y
  project y (S.w (r,y) + S.κ (r,y) • d - ShearedFit.Tensor.dual B d -
    O.b y - tgrad (D.logLapse s) y)

def vector (s : ℝ) (y : V3) := D.cometric O S s y (D.connection O S s y)

lemma connection_tan (s : ℝ) (x : Sph) :
    D.connection O S s (pt x) ⬝ᵥ pt x = 0 := by
  rw [dotProduct_comm]
  exact project_tan _ _

lemma connection_pair (s : ℝ) {x : Sph} {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    D.connection O S s (pt x) ⬝ᵥ u =
      let r := D.tilted O s (pt x)
      let d := r • logSlope O D.R s (pt x)
      S.w (r,pt x) ⬝ᵥ u + S.κ (r,pt x) * (d ⬝ᵥ u) -
        (d ⬝ᵥ S.shape r (pt x) u) - (O.b (pt x) ⬝ᵥ u) -
          fderiv ℝ (D.logLapse s) (pt x) u := by
  have hu' : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm,hu]
  simp only [connection, project_apply, sub_dotProduct, smul_dotProduct,
    hu',mul_zero,sub_zero, add_dotProduct, ShearedFit.Tensor.dual_dot,
    tgrad,tproj_dot_tan hu, grad_dot,smul_eq_mul]
  rw [dotProduct_comm _ (D.tilted O s (pt x) • logSlope O D.R s (pt x)), smul_dotProduct,smul_eq_mul]
  rfl

lemma vector_tan {s : ℝ} (h : D.Normalized O S s) (x : Sph) :
    D.vector O S s (pt x) ⬝ᵥ pt x = 0 :=
  (h x).dual_tangent (D.connection_tan O S s x)

lemma vector_lower {s : ℝ} (h : D.Normalized O S s) (x : Sph) :
    D.screen O S s (pt x) (D.vector O S s (pt x)) =
      D.tilted O s (pt x) ^ 2 • D.connection O S s (pt x) := by
  rw [screen,smul_apply,vector,cometric,(h x).inverse (D.connection_tan O S s x)]

def incoming (s : ℝ) (y : V3) :=
  let z := (D.tilted O s y,y)
  Matter.incoming (D.cometric O S s y) z.1 (T.j z) (T.e z) (T.J z) (logSlope O D.R s y)

def outgoing (s : ℝ) (y : V3) :=
  T.j (D.tilted O s y,y) / D.scale O s y ^ 2

def mixedFlux (s : ℝ) (y : V3) :=
  let z := (D.tilted O s y,y)
  Matter.mixed z.1 (T.j z) (D.scale O s y) (T.J z) (logSlope O D.R s y)

def Dominant (s : ℝ) :=
  ∀ x : Sph, let z := (D.tilted O s (pt x),pt x)
    Matter.Cone (D.cometric O S s (pt x)) z.1 (T.j z) (T.e z) (T.J z) ∧
      T.J z ⬝ᵥ pt x = 0

lemma cone {s : ℝ} (hs : 0 ≤ s) (h : D.Normalized O S s) (ht : D.Dominant O S T s)
    (x : Sph) :
    Matter.Cone (D.cometric O S s (pt x)) (D.tilted O s (pt x))
      (D.outgoing O T s (pt x)) (D.incoming O S T s (pt x)) (D.mixedFlux O T s (pt x)) ∧
      D.mixedFlux O T s (pt x) ⬝ᵥ pt x = 0 := by
  have hb : logSlope O D.R s (pt x) ⬝ᵥ pt x = 0 := by
    rw [logSlope, add_dotProduct, neg_dotProduct, smul_dotProduct,O.btan (pt_dot_self x),
      tgrad_tan _ _ (pt_dot_self x), smul_zero, neg_zero, zero_add]
  exact (ht x).1.transform (h x).positive (ht x).2 hb (D.tilted_positive O hs _)
    (D.scale_pos O _ _)

def cost (s : ℝ) (x : Sph) :=
  Matter.charge (D.cometric O S s (pt x)) (D.connection O S s (pt x)) +
    D.tilted O s (pt x) ^ 2 * D.incoming O S T s (pt x)

lemma cost_nonneg {s : ℝ} (hs : 0 ≤ s) (h : D.Normalized O S s) (ht : D.Dominant O S T s)
    (x : Sph) : 0 ≤ D.cost O S T s x :=
  add_nonneg ((h x).positive.nonneg (D.connection_tan O S s x))
    (mul_nonneg (sq_nonneg _) (D.cone O S T hs h ht x).1.incoming_nonneg)

theorem cost_zero {s : ℝ} (hs : 0 ≤ s) (h : D.Normalized O S s) (ht : D.Dominant O S T s)
    {x : Sph} : D.cost O S T s x = 0 ↔
      D.connection O S s (pt x) = 0 ∧ D.incoming O S T s (pt x) = 0 := by
  constructor
  · intro he
    have hn := (D.cone O S T hs h ht x).1.incoming_nonneg
    have hr := sq_pos_of_pos (D.tilted_positive O hs (pt x))
    have hy := D.connection_tan O S s x
    obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg ((h x).positive.nonneg hy)
      (mul_nonneg hr.le hn)).mp he
    exact ⟨Classical.byContradiction (fun hz => ((h x).positive.strict _ hy hz).ne' ha),
      (mul_eq_zero.mp hb).resolve_left hr.ne'⟩
  rintro ⟨ha,hb⟩
  simp [cost,ha,hb,Matter.charge]

theorem scale_derivative (h : D.Calibrated O S) {s : ℝ} (hs : 0 < s)
    {y : V3} (hy : y ⬝ᵥ y = 1) :
    HasDerivAt (fun t => D.scale O t y) (S.κ (D.tilted O s y,y)) s := by
  have hr := (D.rays y).radius_gt hs
  have hq := (((D.rays y).lapse_derivative hr).comp s
    ((D.rays y).radius_derivative s)).const_mul (O.f y)
  have he : (D.rays y).κ (D.R s y) = S.κ (D.tilted O s y,y) / O.f y :=
    h y hy _ hr.le
  change HasDerivAt (fun t => D.scale O t y)
    (O.f y * ((D.rays y).lapse (D.R s y) * (D.rays y).κ (D.R s y) *
      ((D.rays y).lapse (D.R s y))⁻¹)) s at hq
  rw [he] at hq
  convert hq using 1
  field_simp [(O.fpos y).ne', ((D.rays y).lapse_positive _).ne']

theorem geodesic (h : D.Calibrated O S) {s : ℝ} (hs : 0 < s)
    {y : V3} (hy : y ⬝ᵥ y = 1) :
    HasDerivAt (fun t => deriv (fun r => D.tilted O r y) t)
      (-S.κ (D.tilted O s y,y) * deriv (fun r => D.tilted O r y) s ^ 2) s := by
  simp only [(D.affine_speed O _ y).deriv]
  convert (D.scale_derivative O S h hs hy).inv (D.scale_pos O s y).ne' using 1
  rw [inv_pow,div_eq_mul_inv]

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
