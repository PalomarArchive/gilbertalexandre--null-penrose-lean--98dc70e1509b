module

public import NullPenrose.Uniformization.BondiSchwarzschild
public import NullPenrose.Uniformization.BondiChargedRigidity
public import NullPenrose.Uniformization.BondiRNEmbedding

/-!
# Reading off the geometry in the original luminosity chart

For each cut and observer, pull back the two-metric and the normal
connection in the adapted basis. This removes the intermediate
optical coframes and the Jacobi variables from the equality test.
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
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder

namespace Reading

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x)) {θ : Voltage} (Z : Test θ) (ω : RN.Angle)

def axesBack (O : Observer) (Z : Test θ) (ω : RN.Angle) (i : Fin 2) :=
  Tensor.dual (O.U (O.x (RN.sky ω))) (Z.basis ω i)

lemma back_tangent (i : Fin 2) :
    axesBack O Z ω i ⬝ᵥ pt (sourceAt O ω) = 0 := by
  rw [axesBack,dual_dot,← sourceAt_pt,O.normal (pt_dot_self _), sent,dotProduct_comm]
  exact Exterior.basis_tangent Z ω i

def angularMetric (X : Luminosity.Fields) (x : V3) (r : ℝ) (u : V3) :=
  let H i j := (X.g i j).val (r,x) - Ambient.sphere i j x
  u - (x ⬝ᵥ u) • x + (fun i => (fun j => H j i) ⬝ᵥ u)

def q (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a)
    (d : SkyFamily.Differentiated X) (Z : Test θ) (ω : RN.Angle) (s : ℝ) : M2 :=
  let x := O.x (RN.sky ω)
  let R := (SkyFamily.affine C O Y h d).R s x
  let U := axesBack O Z ω
  Matrix.of fun i j => R^2 * (angularMetric X x (R/O.f x) (U j) ⬝ᵥ U i)

theorem q_eq {s : ℝ} (hs : 0 ≤ s) :
    let M := (((data C O Y h d ha).X ω).rotated (Z.angle ω)).M s
    Mᵀ*M = q C O Y h d Z ω s := by
  dsimp only
  let H := rays_of_fields C O Y h d ha
  let D := SkyFamily.affine C O Y h d
  have hg := H.ray_gram ω hs
  rw [D3Ray.rotated_M,←Turn.matrix_transpose,←Turn.matrix_mul]
  change Turn.matrix _ (((H.ray ω).M s)ᵀ * (H.ray ω).M s) = _
  rw [hg,metric,Turn.matrix_smul,←block_lift,←Turn.block_basis]
  ext i j
  change distance O D ω s ^ 2 *
      (O.U (pt (sourceAt O ω)) (angular (pt (sourceAt O ω)) (Smooth.deviation X (position O D ω s))
        (axesBack O Z ω j)) ⬝ᵥ Z.basis ω i) = _
  rw [← dual_dot,dotProduct_comm]
  rfl

def shape (X : Luminosity.Fields) (r : ℝ) (x u : V3) :=
  let H (y : Base3) (i j) := (X.g i j).val y - Ambient.sphere i j y.2
  let L (y : Base3) (v : V3) : V3 := fun i => (fun j => H y j i) ⬝ᵥ v
  let V := fderiv ℝ (fun z => L z u) (r,x) (1,0)
  r⁻¹ • u + (1/2:ℝ) • (V - (L (r,x) V - (∑ i, L (r,x) (Pi.single i 1) i) • V))

lemma shape_eq (r : ℝ) (x u : V3) :
    (Y.expansion h).shape r x u = shape X r x u := by
  have hd : DifferentiableAt ℝ (Smooth.deviation X) (r,x) := by
    apply Smooth.matrix.differentiableAt.comp (r,x)
    exact differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
      ((X.g i j).smooth.differentiable (by simp) _).sub (by unfold Ambient.sphere;fun_prop)
  let A := Smooth.deviation X
  have he : fderiv ℝ (fun z => A z u) (r,x) (1,0) =
      fderiv ℝ A (r,x) (1,0) u := by
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const u (r,x))).fderiv]
    simp [A]
  rw [Expansion.shape,Expansion.σ,optical,smul_apply,ContinuousLinearMap.comp_apply,
    reciprocal_apply,correction_apply,trace3_apply]
  change r⁻¹ • u + (1/2:ℝ) • (fderiv ℝ A (r,x) (1,0) u -
    (A (r,x) (fderiv ℝ A (r,x) (1,0) u) -
      (∑ i, A (r,x) (Pi.single i 1) i) • (fderiv ℝ A (r,x) (1,0) u))) = _
  rw [←he]
  rfl

def ζ (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a)
    (d : SkyFamily.Differentiated X) (Z : Test θ) (ω : RN.Angle) (s : ℝ) : Plane :=
  let x := O.x (RN.sky ω)
  let D := SkyFamily.affine C O Y h d
  let r := D.tilted O s x
  let g := r • logSlope O D.R s x
  fun i =>
    let u := axesBack O Z ω i
    O.f x * (Smooth.connection X (r,x) ⬝ᵥ u +
      X.kappa r x * (g ⬝ᵥ u) - (g ⬝ᵥ shape X r x u) - (O.b x ⬝ᵥ u) -
        fderiv ℝ (D.logLapse s) x u)

theorem ζ_eq (s : ℝ) :
    Exterior.components Z ω ((data C O Y h d ha).W (s,RN.sky ω)) = ζ C O Y h d Z ω s := by
  let x := pt (sourceAt O ω)
  let D := SkyFamily.affine C O Y h d
  let S := Y.expansion h
  ext i
  change (O.f x • O.U x (D.connection O S s x)) ⬝ᵥ Z.basis ω i = _
  rw [smul_dotProduct,smul_eq_mul,←dual_dot,dotProduct_comm]
  change O.f x * (D.connection O S s (pt (sourceAt O ω)) ⬝ᵥ axesBack O Z ω i) = _
  have he := D.connection_pair O S s (back_tangent O Z ω i)
  dsimp only at he
  rw [he,shape_eq]
  rfl

/-- The affine level function reconstructed from nonaffinity and the inner radius. -/
def lapse (C : Cut) (O : Observer) (X : Luminosity.Fields) (x : V3) (R : ℝ) :=
  exp (-(∫ t in Ioi (max (O.f x * C.radius x) R), (O.f x)⁻¹ * X.kappa (t / O.f x) x))

def levelR (C : Cut) (O : Observer) (X : Luminosity.Fields) (s : ℝ) (x : V3) :=
  Function.invFun (fun R => ∫ t in O.f x * C.radius x..R, lapse C O X x t) s

lemma radius_eq :
    (SkyFamily.affine C O Y h d).R = levelR C O X := by
  funext s x
  let B := (SkyFamily.affine C O Y h d).rays x
  change B.radius s = Function.invFun B.coordinate s
  exact B.coordinate_strict.injective ((B.coord_radius s).trans
    (Function.invFun_eq ⟨_,B.coord_radius s⟩).symm)

include Y h d in
lemma tail_integrable (x : V3) (R : ℝ) :
    IntegrableOn (fun t => (O.f x)⁻¹ * X.kappa (t / O.f x) x)
      (Ioi (max (O.f x * C.radius x) R)) := by
  let B := (SkyFamily.affine C O Y h d).rays x
  exact B.κ_tail.1.mono_set (Ioi_subset_Ioi (le_max_left _ _))

def Agrees (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a)
    (d : SkyFamily.Differentiated X) (Z : Test θ) (ψ : V3 → ℝ) :=
  Exterior.Generates Z ψ ∧ ∀ ω s, 0 ≤ s →
    Exterior.screenMetric Z ψ ω s = q C O Y h d Z ω s ∧
    (0 < s → Exterior.Koszul Z ψ ω s (ζ C O Y h d Z ω s))

theorem agrees_iff (ψ : V3 → ℝ) :
    Exterior.Sheet (data C O Y h d ha).toComplete Z ψ ↔
      (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Agrees C O Y h d Z ψ := by
  rw [←Compact.graphPressure_eq C Y h,←initial_zero C O Y h d ha]
  constructor
  · intro hr
    refine ⟨hr.marginal,hr.potential,fun ω s hs => ⟨?_,?_⟩⟩
    · exact (hr.metric ω s hs).trans (q_eq C O Y h d ha Z ω hs)
    intro ht
    rw [←ζ_eq C O Y h d ha]
    exact hr.connection ω s ht
  rintro ⟨hm,hp,he⟩
  refine ⟨hp,?_,hm,?_⟩
  · intro ω s hs
    exact ((he ω s hs).1).trans (q_eq C O Y h d ha Z ω hs).symm
  intro ω s hs
  rw [ζ_eq]
  exact (he ω s hs.le).2 hs

def Vacuum (X : Luminosity.Fields) (C : Cut) :=
  ∀ x : Sph, ∀ r ≥ C.radius (pt x), X.j.atPoint r x = 0 ∧ X.e.atPoint r x = 0 ∧
    ∀ i, (X.J i).atPoint r x = 0

lemma source_vacuum (hv : Vacuum X C) (s : ℝ) (hs : 0 < s) :
    ((data C O Y h d ha).X ω).j s = 0 ∧ (data C O Y h d ha).e (s,RN.sky ω) = 0 ∧
      (data C O Y h d ha).mixed ω s = 0 := by
  let x := sourceAt O ω
  let D := SkyFamily.affine C O Y h d
  let r := D.tilted O s (pt x)
  have hr : C.radius (pt x) ≤ r := by
    apply (le_div_iff₀ (O.fpos _)).mpr
    rw [mul_comm]
    exact (D.rays _).radius_ge hs.le
  obtain ⟨hj,he,hJ⟩ := hv x r hr
  let T := Radiation.fromFields X
  have hj' : T.j (r,pt x) = 0 := hj
  have he' : T.e (r,pt x) = 0 := he
  have hJ' : T.J (r,pt x) = 0 := funext hJ
  change T.j (r,pt x) / D.scale O s (pt x)^2 = 0 ∧ D.incoming O (Y.expansion h) T s (pt x) = 0 ∧
    Momentum.project (axes ω) (O.f (pt x) • O.U (pt x) (D.mixedFlux O T s (pt x))) = 0
  dsimp only [Gauge.incoming,Gauge.mixedFlux,Matter.incoming,Matter.mixed]
  simp only [show D.tilted O s (pt x) = r from rfl,hj',he',hJ',dotProduct_zero,zero_mul,
    mul_zero,zero_div,zero_smul,add_zero,map_zero,smul_zero,true_and]
  ext i
  exact zero_dotProduct _

include ha in
/-- The characterization in terms of the luminosity data, without introducing
optical coframes or transverse stress hypotheses. -/
theorem schwarzschild (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x)) :
    (momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2) ↔
      (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Vacuum X C ∧
        ∃ O : Observer, (action O (momentum Y.m)).2 = 0 ∧
          ∃ (Z : Test uncharged) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧ Agrees C O Y h d Z ψ := by
  constructor
  · intro he
    obtain ⟨O,hO,Z,ψ,hz⟩ := (schwarzschild_rigidity C Y h d ha hp).mp he
    obtain ⟨hm,hv⟩ := Compact.End.rigidity C Y h d ha hp he
    exact ⟨hm,hv,O,hO,Z,ψ,hz.horizon.symm.trans (area C O Y h d ha),
      ((agrees_iff C O Y h d ha Z ψ).mp hz.toSheet).2⟩
  rintro ⟨hm,hv,O,hO,Z,ψ,-,hg⟩
  exact (schwarzschild_rigidity C Y h d ha hp).mpr
    ⟨O,hO,Z,ψ,(agrees_iff C O Y h d ha Z ψ).mpr ⟨hm,hg⟩,
      fun ω => source_vacuum C O Y h d ha ω hv⟩

end Reading

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
