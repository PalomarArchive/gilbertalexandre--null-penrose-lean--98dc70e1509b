module

public import NullPenrose.Characteristic.CutFrame

/-!
# Comparing the two terminal embeddings

The affine clock and the original parameter meet on the same
two-surface. Differentiating the parametrizations gives the tangent
map. The normal follows by its pointwise characterization.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

open Collar (graphPoint cutDir cutCurve cutVelocity)

local notation "C" => S.normalized
local notation "P" => S.input.map

def base (x : V3) := graphPoint (C).S.T x
def target (x : V3) := atH (S.base x)
def dir (x v : V3) := cutDir (C).S.T x v

lemma base_mem {x : V3} (hx : x ∈ S2) : S.base x ∈ tube (C).S.T :=
  ⟨hx,((C).S.hT _ hx).le,le_rfl⟩

lemma target_at {x : V3} (hx : x ∈ S2) : (P).At (S.target x) :=
  S.input.map_at (z := S.base x) hx

lemma target_eq (x : V3) : (P).f (S.target x) = S.cut x := by
  rw [target,S.input.map_center,Input.center,Input.oldBase]
  have he : S.input.τ (S.base x) = S.T x :=
    S.screenData.clock.lapse.old_time _ _
  rw [he]
  rfl

lemma target_deriv {x v : V3} (hv : v ⬝ᵥ x = 0) :
    HasDerivAt (fun t => S.target (gc x v t)) (S.dir x v) 0 := by
  have h := ((C).S.time.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x v) (gc_zero x v).symm
  rw [dir,cutDir,tgrad_dot_tan hv]
  exact h.prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_gc_zero x v))

lemma cut_deriv {x v : V3} (hv : v ⬝ᵥ x = 0) :
    HasDerivAt (fun t => S.cut (gc x v t)) (S.V x v) 0 := by
  have h := (S.T_C6.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x v) (gc_zero x v).symm
  have hφ := (S.smooth.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x v) (gc_zero x v).symm
  rw [V,k,tgrad_dot_tan hv]
  exact h.prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hφ)

lemma push_dir {x v : V3} (hv : v ⬝ᵥ x = 0) :
    (P).D (S.target x) (S.dir x v) = S.V x v := by
  have h := ((P).smooth.differentiable (by norm_num) (S.target x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (S.target_deriv hv) (by rw [gc_zero])
  exact h.unique ((S.cut_deriv hv).congr_of_eventuallyEq
    (Eventually.of_forall fun t => S.target_eq _))

lemma push_ell {x : V3} (hx : x ∈ S2) :
    (P).D (S.target x) ell = S.outgoing x := by
  rw [target,S.input.derivative_eq,S.input.L_ell,outgoing,S.lapse_clock hx]
  rfl

lemma graph_metric {x : V3} {a b : Event} (ha : Tan x a) (hb : Tan x b) :
    G.M.g (S.cut x) ((P).D (S.target x) a) ((P).D (S.target x) b) =
      (C).M.g (S.target x) a b := by
  rw [← S.target_eq]
  exact ((P).metric G.M (y := S.target x) ha hb).symm

variable (h : S.normalized.S.NullConvergence)

local notation "D" => S.normalized.data h

lemma graph_normal_tan {x : V3} (hx : x ∈ S2) : Tan x ((D).graphNormal x) :=
  (D).lower_tan (y := S.target x) hx _

lemma push_normal {x : V3} (hx : x ∈ S2) :
    (P).D (S.target x) ((D).graphNormal x) = S.normal x := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  have ht := S.graph_normal_tan h hx
  have he : Tan (S.cut x).2.2 ((P).D (S.target x) ((D).graphNormal x)) := by
    rw [← S.target_eq]
    exact (S.target_at hx).tangent ht
  have hw {w : V3} (hw : w ⬝ᵥ x = 0) :
      G.M.g (S.cut x) ((P).D (S.target x) ((D).graphNormal x)) (S.unitVector x w) = 0 := by
    rw [unitVector,map_smul,← S.push_dir hw,S.graph_metric ht (show Tan x (S.dir x w) from hw),
      target,(C).metric_eq h (S.base_mem hx)]
    exact smul_eq_zero_of_right _ ((D).normal_orthogonal hx hw)
  refine normal_unique (S.cutFrame_valid F) he ?_ ?_ (hw F.hux) (hw F.hvx)
  · rw [S.graph_metric ht ht,target,(C).metric_eq h (S.base_mem hx)]
    exact (D).normal_null hx
  · change G.M.g (S.cut x) _ (S.outgoing x) = _
    rw [← S.push_ell hx,S.graph_metric ht (ell_tan _),target,(C).metric_eq h (S.base_mem hx)]
    exact (D).normal_pair hx

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
