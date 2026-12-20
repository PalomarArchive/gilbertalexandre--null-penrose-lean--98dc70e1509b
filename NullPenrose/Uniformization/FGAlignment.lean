module

public import NullPenrose.Uniformization.FGCurvature
public import NullPenrose.Uniformization.AlignedBoundary

/-!
# Aligned conformal coordinates of the graph cuts

The cubic remainder is constructed from the compact graph metric and
its actual tilt. Non-zonal uniformization gives an orientation-preserving
map with angular error O(z³). The conformal relation is expressed using
the physical pullback and the radius on the aligned sky.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix

/-- Matrix coefficients as a continuous linear endomorphism. -/
def asEnd : (J → J → ℝ) →L[ℝ] End3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of M))
      map_add' := by
        intro M N
        ext v i
        exact congrFun (Matrix.add_mulVec (Matrix.of M) (Matrix.of N) v) i
      map_smul' := by
        intro r M
        ext v i
        exact congrFun (Matrix.smul_mulVec r (Matrix.of M) v) i }

def mapOf (B : Mat) : End3 := asEnd (fun i j => B i j)

lemma mapOf_apply (B : Mat) (u : V3) : mapOf B u = B *ᵥ u := rfl

def wallEnd (B : Tensor) (p : ℝ × Fit.E3) : End3 := mapOf (B (p.1,ofLpL p.2))

lemma smooth_wallEnd {B : Tensor} (hb : SmoothTensor B) (x : Sph) :
    ContDiffAt ℝ 1 (wallEnd B) (0,(x:Fit.E3)) := by
  let F (p : ℝ × Fit.E3) := (p.1, ofLpL p.2)
  have hf : ContDiffAt ℝ 1 F (0,(x:Fit.E3)) := by unfold F; fun_prop
  have h : ContDiffAt ℝ 1 (fun p i j => B (F p) i j) (0,(x:Fit.E3)) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((hb i j x).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp (f := F) (0,(x:Fit.E3)) hf
  exact asEnd.contDiff.contDiffAt.comp _ h

namespace Data
variable {A : Data}

/-- Compact metric on the graph, as a tangent endomorphism. -/
def compact (A : Data) (z : ℝ) (x : Sph) : End3 := mapOf (squash A.Q (cut z x))

lemma compact_radial (A : Data) (z : ℝ) (x : Sph) : A.compact z x (pt x) = 0 := by
  rw [compact,mapOf_apply,squash,← Matrix.mulVec_mulVec,P_self,Matrix.mulVec_zero]

lemma compact_symm (A : Data) (z : ℝ) (x : Sph) (u v : V3) :
    A.compact z x u ⬝ᵥ v = A.compact z x v ⬝ᵥ u := by
  have hs : (squash A.Q (cut z x)).IsSymm := by
    unfold IsSymm squash
    rw [Matrix.transpose_mul,Matrix.transpose_mul,(P_symm _).eq,(A.Q_symm z x).eq,mul_assoc]
  rw [compact,mapOf_apply,mapOf_apply,dotProduct_comm _ v,dotProduct_mulVec,
    ← Matrix.mulVec_transpose,hs.eq]

lemma compact_expansion (hn : A.IsNull) :
    ∃ B : Tensor, SmoothTensor B ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph, ∀ u : V3,
        A.compact z x u = (1 - z ^ 2 / 4) ^ 2 • project (pt x) u +
          z ^ 3 • wallEnd B (z,x) u := by
  choose b hb he using fun i j => (Q_order hn i j).err.factor
  let M (p : X) : Mat := Matrix.of fun i j => b i j p
  have hm : SmoothTensor M := hb
  have h : ∀ᶠ p in collar, A.Q p = minus p.1 ^ 2 • (1 : Mat) + p.1 ^ 3 • M p := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => he i j] with p hp
    ext i j
    change A.Q p i j = minus p.1 ^ 2 * (1:Mat) i j + p.1 ^ 3 * b i j p
    exact (sub_eq_iff_eq_add'.mp (hp i j))
  refine ⟨squash M,smooth_squash hm,?_⟩
  filter_upwards [eventually_collar.mp h] with z hz
  intro x u
  rw [compact,mapOf_apply,squash,hz x,mul_add,Matrix.mul_smul,mul_one,Matrix.mul_smul,
    add_mul,Matrix.smul_mul,Matrix.smul_mul,P_idem,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,P_mulVec]
  rfl

lemma smooth_Htt (A : Data) (x : Sph) :
    ContDiffAt ℝ 1 (fun y : Fit.E3 => A.Htt (ofLpL y)) (x:Fit.E3) := by
  have h : ContDiffAt ℝ 1 (fun y : Fit.E3 => (0,A.t₀,ofLpL y) : Fit.E3 → Cyl) (x:Fit.E3) :=
    by fun_prop
  exact ((A.tt_smooth x).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp (f := fun y : Fit.E3 => (0,A.t₀,ofLpL y)) (x:Fit.E3) h

lemma Htt_lipschitz (A : Data) :
    ∃ B > 0, ∀ x y : Sph, |A.Htt (pt x) - A.Htt (pt y)| ≤ B * dist x y :=
  AdS.boundary_lipschitz A.smooth_Htt

theorem uniformization (hn : A.IsNull) :
    ∃ C > 0, ∃ scale : ℝ → C(Sph, ℝ), ∃ φ : ℝ → Sph ≃ₜ Sph, ∀ᶠ z in 𝓝[>] (0:ℝ),
      (∀ x, 0 < scale z x ∧ |scale z x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) ∧
      (∀ x, dist ((φ z).symm x) x ≤ C * z ^ 3) ∧
      AdS.Conformal (A.compact z) (scale z) (φ z) := by
  obtain ⟨B,hb,he⟩ := compact_expansion hn
  refine AdS.aligned_fg A.compact (wallEnd B) (smooth_wallEnd hb) ?_
  exact he.mono fun z hz => ⟨A.compact_radial z,A.compact_symm z,hz⟩

/-- A conformal chart for the physical metric with radius in the new coordinates. -/
def Uniformizes (A : Data) (z : ℝ) (R : Sph → ℝ) (φ : Sph ≃ₜ Sph) : Prop :=
  ∃ F : V3 → V3, Sky.PositiveDiffeo F ∧ (∀ x, pt (φ x) = F (pt x)) ∧
    ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      A.physical (A.atGraph (cut z x)) (fderiv ℝ A.atGraph (cut z x) (0,u))
        (fderiv ℝ A.atGraph (cut z x) (0,v)) =
        R (φ x) ^ 2 * (fderiv ℝ F (pt x) u ⬝ᵥ fderiv ℝ F (pt x) v)

lemma physical_compact (A : Data) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      A.physical (A.atGraph (cut z x)) (fderiv ℝ A.atGraph (cut z x) (0,u))
        (fderiv ℝ A.atGraph (cut z x) (0,v)) =
        A.L ^ 2 / z ^ 2 * (A.compact z x u ⬝ᵥ v) := by
  filter_upwards [eventually_collar.mp A.graph.differentiable] with z hd
  intro x u v hu hv
  rw [physical,← A.liftGraph_eq_fderiv (hd x) (u := (0,u)) hu,
    ← A.liftGraph_eq_fderiv (hd x) (u := (0,v)) hv,angular_metric,
    compact,mapOf_apply,dotProduct_comm _ v,
    squash_tangent (p := cut z x) hv hu, A.Q_move z x v u,dotProduct_comm _ u]
  rfl

lemma physical_uniformizes (A : Data) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ R φ, AdS.Conformal (A.compact z) R φ →
      A.Uniformizes z (fun x => A.L * R x / z) φ := by
  filter_upwards [A.physical_compact] with z he
  rintro R φ ⟨F,hf,ha,hb⟩
  refine ⟨F,hf,ha,fun x u v hu hv => ?_⟩
  rw [he x u v hu hv,hb x u v hu hv,div_pow,mul_pow]
  ring

end Data

end NullPenrose.Uniformization.FG
end
