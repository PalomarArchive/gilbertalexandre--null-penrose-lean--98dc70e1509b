module

public import NullPenrose.Restart.GaugeLinearity

/-!
# Smooth inversion and connection coefficients in coordinates
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
namespace Gauge
open scoped ContDiff


variable {g F : Coord → Mat} {p : Coord}

abbrev SmoothAt (g : Coord → Mat) (p : Coord) :=
  ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) p

open scoped Matrix.Norms.Operator in
lemma inv_smooth (hg : SmoothAt g p) (hu : IsUnit (g p)) : SmoothAt (inv g) p := by
  let f : (Index → Coord) →ₗ[ℝ] Mat := {
    toFun := fun a => Matrix.of a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let e (a b : Index) : Mat →ₗ[ℝ] ℝ := {
    toFun := fun A => A a b
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hd : ContDiffAt ℝ ∞ (fun z i j => g z i j) p :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hg i)
  have hm : ContDiffAt ℝ ∞ g p := f.toContinuousLinearMap.contDiff.contDiffAt.comp p hd
  have hi : ContDiffAt ℝ ∞ Ring.inverse (g p) :=
    contDiffAt_ringInverse ℝ hu.unit
  intro i j
  simp only [inv,Matrix.nonsing_inv_eq_ringInverse]
  exact (e i j).toContinuousLinearMap.contDiff.contDiffAt.comp p (hi.comp p hm)

lemma pd_smooth {f : Coord → ℝ} (hf : ContDiffAt ℝ ∞ f p) (a : Index) :
    ContDiffAt ℝ ∞ (pd a f) p := contDiffAt_pd hf (by simp) _

lemma gamma_smooth (hg : SmoothAt g p) (hi : SmoothAt (inv g) p) (k i j : Index) :
    ContDiffAt ℝ ∞ (Γ g k i j) p := by
  rw [Γ,christoffel_eq]
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ => (hi k l).mul
    (((pd_smooth (hg l j) i).add (pd_smooth (hg l i) j)).sub (pd_smooth (hg i j) l)))

lemma drift_smooth (hg : SmoothAt g p) (hi : SmoothAt (inv g) p) (k : Index) :
    ContDiffAt ℝ ∞ (fun q => drift g q k) p := by
  unfold drift
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    (hi a b).mul (gamma_smooth hg hi k a b)

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
