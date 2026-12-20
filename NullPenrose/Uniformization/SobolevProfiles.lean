module

public import NullPenrose.Uniformization.SobolevRadial
public import NullPenrose.Uniformization.SobolevSection
public import NullPenrose.Uniformization.BondiEvolution

/-!
# Smooth fields on a luminosity end

Common ambient coefficients give all angular restrictions and radial
derivatives. We evaluate scalars in the first-order Sobolev algebra,
vectors in the sky Hilbert space, and the luminosity aspect in the
angular dual. Radial derivatives in these spaces are proved from the
pointwise derivatives.
-/

@[expose] public section

set_option maxHeartbeats 650000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

abbrev Ex := Sobolev.Index
abbrev ScalarAt := Sobolev.ScalarAt
abbrev TensorAt (p : Ex) := @Sky.M (Sobolev.alpha p) (Sobolev.scale p)
abbrev DualAt (p : Ex) := @Bondi.Dual (Sobolev.alpha p) (Sobolev.scale p)
abbrev EndAt (p : Ex) := @Evolution (Sobolev.alpha p) (Sobolev.scale p)

/-- A scalar profile in the radial and angular variables. -/
structure Coeff where
  val : ℝ × V3 → ℝ
  smooth : ContDiff ℝ ∞ val

namespace Coeff

variable (a : Coeff)

def atRadius (r : ℝ) := Sobolev.slice a.val r

def atPoint (r : ℝ) (x : Sph) := a.val (r,pt x)

def dot : Coeff := ⟨Sobolev.radial a.val, Sobolev.radial_smooth a.smooth⟩

lemma regular (r : ℝ) : ContDiff ℝ ∞ (a.atRadius r) :=
  Sobolev.slice_smooth a.smooth r

lemma point_cont (r : ℝ) : Continuous (a.atPoint r) :=
  (a.regular r).continuous.comp continuous_pt

lemma point_deriv (r : ℝ) (x : Sph) :
    HasDerivAt (fun t => a.atPoint t x) (a.dot.atPoint r x) r :=
  Sobolev.slice_hasDeriv a.smooth r (pt x)

lemma integrable (r : ℝ) : Integrable (a.atPoint r) skyMeasure :=
  integrable_of_cont (a.point_cont r)

def scalar (p : Ex) := Sobolev.evolution p a.smooth

def size (p : Ex) := Sobolev.size p a.smooth

lemma nonneg (p : Ex) (r : ℝ) : 0 ≤ a.size p r := Sobolev.size_nonneg p a.smooth r

lemma scalar_cont (p : Ex) : Continuous (a.scalar p) := Sobolev.evolution_cont p a.smooth

lemma scalar_deriv (p : Ex) (r : ℝ) : HasDerivAt (a.scalar p) (a.dot.scalar p r) r :=
  Sobolev.evolution_deriv p a.smooth r

lemma scalar_value (p : Ex) (r : ℝ) (x : Sph) :
    Sobolev.values (a.scalar p r) x = a.atPoint r x :=
  Sobolev.evolution_value p a.smooth r x

lemma scalar_norm (p : Ex) (r : ℝ) :
    ‖a.scalar p r‖ ≤ (1 + 2 * Sobolev.morreyCost p) * a.size p r :=
  Sobolev.evolution_norm p a.smooth r

/-- A coefficient viewed as a continuous function of the sky. -/
def continuousMap (r : ℝ) : SF := ⟨a.atPoint r, a.point_cont r⟩

lemma continuousMap_cont : Continuous a.continuousMap := Sobolev.slice_cont a.smooth

lemma continuousMap_deriv (r : ℝ) : HasDerivAt a.continuousMap (a.dot.continuousMap r) r :=
  Sobolev.deriv_of_tests (fun x => ContinuousMap.evalCLM ℝ x)
    (fun _ _ h => ContinuousMap.ext h) a.dot.continuousMap_cont (fun x t => a.point_deriv t x) r

end Coeff

abbrev Tensor := Idx → Idx → Coeff

abbrev Form := Idx → Coeff

namespace Tensor

variable (g : Tensor)

def atRadius (r : ℝ) : Two := fun i j => (g i j).atRadius r

def dot : Tensor := fun i j => (g i j).dot

def sky (p : Ex) (r : ℝ) : TensorAt p :=
  fun ij => (g ij.1 ij.2).scalar p r

lemma sky_extends (p : Ex) (r : ℝ) :
    @Extends (Sobolev.alpha p) (Sobolev.scale p) 2 (g.sky p r) (g.atRadius r) := by
  let s := Sobolev.scale p
  exact ⟨fun i j => ((g i j).regular r).of_le (by simp),
    fun i j x => ((g i j).scalar_value p r x).symm⟩

lemma sky_deriv (p : Ex) (r : ℝ) : HasDerivAt (g.sky p) (g.dot.sky p r) r := by
  let s := Sobolev.scale p
  exact hasDerivAt_pi.mpr fun ij => (g ij.1 ij.2).scalar_deriv p r

lemma sky_cont (p : Ex) : Continuous (g.sky p) :=
  continuous_iff_continuousAt.mpr fun r => (g.sky_deriv p r).continuousAt

def size (p : Ex) (r : ℝ) : ℝ := ∑ i, ∑ j, (g i j).size p r

lemma size_nonneg (p : Ex) (r : ℝ) : 0 ≤ g.size p r :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (g i j).nonneg p r

lemma scalar_le (p : Ex) (r : ℝ) (i j : Idx) :
    (g i j).size p r ≤ g.size p r := by
  have h (i : Idx) : 0 ≤ ∑ j, (g i j).size p r :=
    Finset.sum_nonneg fun j _ => (g i j).nonneg p r
  exact (Finset.single_le_sum (s := Finset.univ)
    (f := fun k => (g i k).size p r) (fun k _ => (g i k).nonneg p r)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ i))

lemma sky_norm (p : Ex) (r : ℝ) :
    ‖g.sky p r‖ ≤ (1 + 2 * Sobolev.morreyCost p) * g.size p r := by
  have hc := (Sobolev.graphCost_pos p).le
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (g.size_nonneg p r))).mpr ?_
  rintro ⟨i,j⟩
  exact ((g i j).scalar_norm p r).trans (mul_le_mul_of_nonneg_left (g.scalar_le p r i j) hc)

end Tensor

namespace Form

variable (w : Form)

def atRadius (r : ℝ) : One := fun i => (w i).atRadius r

def dot : Form := fun i => (w i).dot

lemma regular (r : ℝ) (i : Idx) : ContDiff ℝ 1 (w.atRadius r i) :=
  ((w i).regular r).of_le (by simp)

lemma cont (r : ℝ) (i : Idx) : Continuous (w.atRadius r i) := (w.regular r i).continuous

def sectionMap (r : ℝ) : Fld := ⟨vector (w.atRadius r), vector_cont (w.cont r)⟩

lemma sectionMap_cont : Continuous w.sectionMap := by
  have h : Continuous (fun z : ℝ × Sph => vector (w.atRadius z.1) z.2) :=
    CK.lift.continuous.comp (continuous_pi fun i =>
      (w i).smooth.continuous.comp (continuous_fst.prodMk (continuous_pt.comp continuous_snd)))
  exact (ContinuousMap.curry (⟨_,h⟩ : C(ℝ × Sph, Fit.E3))).continuous

lemma sectionMap_deriv (r : ℝ) : HasDerivAt w.sectionMap (w.dot.sectionMap r) r := by
  refine Sobolev.deriv_of_tests (fun x => ContinuousMap.evalCLM ℝ x)
    (fun _ _ h => ContinuousMap.ext h) w.dot.sectionMap_cont (fun x t => ?_) r
  exact CK.lift.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr (fun i => (w i).point_deriv t x))

def sky (r : ℝ) : OneForm := asForm (w.cont r)

lemma sky_cont : Continuous w.sky :=
  (ContinuousMap.toLp 2 skyMeasure ℝ).continuous.comp w.sectionMap_cont

lemma sky_deriv (r : ℝ) : HasDerivAt w.sky (w.dot.sky r) r :=
  (ContinuousMap.toLp 2 skyMeasure ℝ : Fld →L[ℝ] OneForm).hasFDerivAt.comp_hasDerivAt r (w.sectionMap_deriv r)

lemma sky_ae (r : ℝ) :
    (w.sky r : Sph → Fit.E3) =ᵐ[skyMeasure] vector (w.atRadius r) :=
  asForm_ae (w.cont r)

end Form

section Density

variable {α : Exponent} [S : FunctionScale α]

/-- The inclusion of continuous functions into the dual by integration. -/
def intoDual : SF →L[ℝ] Dual :=
  LinearMap.mkContinuous
    ({ toFun f := density (integrable_of_cont f.continuous)
       map_add' f g := density_add (integrable_of_cont f.continuous)
         (integrable_of_cont g.continuous)
       map_smul' c f := density_const_mul (integrable_of_cont f.continuous) c
     } : SF →ₗ[ℝ] Dual)
    1 (fun f => by
      rw [one_mul]
      exact (density_norm (integrable_of_cont f.continuous)).trans
        ((integral_mono (integrable_of_cont f.continuous).norm (integrable_const ‖f‖)
          f.norm_coe_le_norm).trans_eq (by simp)))

theorem intoDual_deriv (a : Coeff) (r : ℝ) :
    HasDerivAt (fun t => density (a.integrable t)) (density (a.dot.integrable r)) r :=
  intoDual.hasFDerivAt.comp_hasDerivAt r (a.continuousMap_deriv r)

end Density

end

end NullPenrose.Uniformization.Bondi.Luminosity