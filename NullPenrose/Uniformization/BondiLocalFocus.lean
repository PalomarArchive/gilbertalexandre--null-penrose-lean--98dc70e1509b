module

public import NullPenrose.Uniformization.BondiLocalGauss
public import NullPenrose.Uniformization.BondiLocalFields

/-!
# The cross law from its pointwise chart equation

The local graph constructions give joint continuity of all three
densities up to the initial cut. On a solution of the luminosity
constraints we recover the complete balance by checking the
cross equation just in one orthonormal chart at each point.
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
open NullPenrose.ShearedFit.Horizon.Gaussian

lemma boost_smooth {k : ℕ∞} (O : Observer) : ContDiff ℝ k O.f := by
  have hf : ContDiff ℝ k Fid := smooth_Fid
  have hr : ContDiff ℝ k (Boost.raw O.v O.t) :=
    contDiff_const.add (contDiff_const.mul (contDiff_dot contDiff_const contDiff_id))
  exact (hf.comp (contDiff_const.mul hr)).div_const _

namespace Gauge
variable (D : Gauge) (O : Observer) (S : Expansion) (T : Radiation)

/-- Local equation for the moving affine levels. -/
def Focus := ∀ s, 0 < s → ∀ x : Sph, ∃ u v,
    Surface.Pair (D.screen O S s) (pt x) u v ∧
    HasDerivAt (fun t => D.pressureDensity O S t x)
      (-(D.tilted O s (pt x) ^ 2) * Surface.gauss (D.screen O S s) (pt x) u v +
        divergence (D.vector O S s) (pt x) + D.cost O S T s x) s

variable {D O S T}

lemma screen_smooth (h : RegularFields S T) {s : ℝ}
    (hr : ContDiff ℝ 4 (D.R s)) : ContDiff ℝ 4 (D.screen O S s) := by
  have ht : ContDiff ℝ 4 (D.tilted O s) := hr.div (boost_smooth (k := 4) O) (fun y => (O.fpos y).ne')
  exact (ht.pow 2).smul (projection.add (h.metric.comp (ht.prodMk contDiff_id)))

def variation (D : Gauge) (O : Observer) (S : Expansion) (T : Radiation)
    (s : ℝ) (y : V3) :=
  (O.f y ^ 2)⁻¹ - D.tilted O s y ^ 2 *
    ((1 - Rest.divergence (Surface.flux (D.screen O S s)) y) /
      Surface.density (D.screen O S s) y) +
    Rest.divergence (D.vector O S s) y +
    ((D.vector O S s y ⬝ᵥ D.connection O S s y) +
      D.tilted O s y ^ 2 * D.incoming O S T s y)

lemma rate_section (h : RegularFields S T) {s : ℝ} (hs : 0 ≤ s)
    (hp : Surface.Positive (D.screen O S s)) (x : Sph) :
    SectionAt 0 (D.variation O S T) (s,pt x) := by
  have hf : SectionAt 0 (fun _ y => (O.f y ^ 2)⁻¹) (s,pt x) :=
    SectionAt.spatial (((boost_smooth (k := 2) O).pow 2).inv
      (fun y => (sq_pos_of_pos (O.fpos y)).ne') |>.of_le (by norm_num))
  have hg := SectionAt.gauss hs hp (D.screen_section O hs (pt x) h)
  have hr := (D.tilted_section O hs (pt x)).sq.of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
  exact ((hf.sub (hr.mul hg)).add (D.vector_section O hs (pt x) h).divergence).add
    (D.cost_section O hs (pt x) h)

theorem cross (h : RegularFields S T) (ha : ∀ s, 0 ≤ s → D.Normalized O S s)
    (hd : ∀ s, 0 ≤ s → D.Dominant O S T s)
    (hr : ∀ s, 0 ≤ s → ContDiff ℝ 4 (D.R s))
    (he : D.Focus O S T) : D.Cross O S T := by
  refine ⟨ha,hd,fun s hs => screen_smooth h (hr _ hs.le),
    fun s hs => D.vector_smooth O hs.le h,?_,?_,?_,he⟩
  · exact SectionAt.regular (H := fun s y =>
      D.tilted O s y ^ 2 * Bundle.pressure O S D.rays s y)
      (fun _ hs x => D.density_section O hs (pt x) h)
  · exact SectionAt.regular (H := fun s y =>
      (D.vector O S s y ⬝ᵥ D.connection O S s y) +
        D.tilted O s y ^ 2 * D.incoming O S T s y)
      (fun _ hs x => D.cost_section O hs (pt x) h)
  exact SectionAt.regular (H := D.variation O S T) (fun s hs x =>
    rate_section h hs (D.screen_positive O S hs (ha s hs) (screen_smooth h (hr s hs))) x)

end Gauge

open Luminosity Ambient
namespace SkyFamily

lemma smooth_kappa (X : Fields) : ContDiff ℝ 1 (Function.uncurry X.kappa) := by
  let H := fun r => X.g.atRadius r - sphere
  have hS (i j : Idx) : ContDiff ℝ 1 (fun z : Base3 => sphere i j z.2) := by
    unfold sphere
    fun_prop
  have hH (i j : Idx) : ContDiff ℝ 1 (fun z : Base3 => H z.1 i j z.2) :=
    ((X.g i j).smooth.of_le (by simp)).sub (hS i j)
  have hi (i j : Idx) : ContDiff ℝ 1 (fun z : Base3 => inverse (H z.1) i j z.2) :=
    contDiff_const.add (((ContDiff.sum fun k _ => hH k k).mul (hS i j)).sub (hH i j))
  have ht (i j : Idx) : ContDiff ℝ 1 (fun z : Base3 =>
      Ambient.raise (H z.1) (X.g.dot.atRadius z.1) i j z.2 / 2) :=
    (ContDiff.sum fun k _ => (hi k i).mul ((X.g.dot j k).smooth.of_le (by simp))).div_const _
  exact (contDiff_fst.div_const _).mul
    ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => (ht i j).mul (ht j i)).add
      (contDiff_const.mul (X.j.smooth.of_le (by simp))))

variable {X : Fields} {p : Ex} {a : ℝ}
variable (Y : Smooth.Orders X) (h : X.Solves p a)

theorem regular : RegularFields (Y.expansion h) (Radiation.fromFields X) :=
  ⟨(Smooth.deviation_smooth _).of_le (by simp),
    contDiff_pi.mpr fun i => (X.w i).smooth.of_le (by simp),smooth_kappa X,
    X.pressure.smooth.continuous, X.j.smooth.continuous, X.e.smooth.continuous,
    continuous_pi fun i => (X.J i).smooth.continuous⟩

variable {D : Gauge} {O : Observer}

theorem cross (hd : Covers D O a) (hr : ∀ s, 0 ≤ s → ContDiff ℝ 4 (D.R s))
    (he : D.Focus O (Y.expansion h) (Radiation.fromFields X)) :
    D.Cross O (Y.expansion h) (Radiation.fromFields X) :=
  Gauge.cross (regular Y h) (fun _ hs => normalized Y h hd hs)
    (fun _ hs => dominant Y h hd hs) hr he

end SkyFamily

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
