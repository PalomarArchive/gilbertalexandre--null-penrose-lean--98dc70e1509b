module

public import NullPenrose.Characteristic.SpinSheet
public import NullPenrose.Characteristic.CollarCut

/-!
# The measured moving graph of a sheared cone

The normalized normal is first computed in the tetrad and then
transported back to the spacetime tangent space. The transverse
connection on the cut is a direct contraction of the Levi-Civita
connection.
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

open Collar (graphPoint cutDir cutCurve cutVelocity)

namespace Data

variable (D : Data)

def graph (x : V3) : Base := graphPoint D.T x
def slope (x : V3) := tgrad D.T x
def radius := D.polar.fittedOptics.R

lemma graph_C2 : ContDiff ℝ 2 D.graph := D.time.prodMk contDiff_id
lemma slope_C1 : ContDiff ℝ 1 D.slope := contDiff_tgrad D.time
lemma slope_tan {x : V3} (hx : x ∈ S2) : D.slope x ⬝ᵥ x = 0 := tgrad_tan D.T x hx
lemma radius_C2 : ContDiff ℝ 2 D.radius :=
  (D.volume_C2.sqrt (fun z => (D.volume_pos z).ne')).comp D.graph_C2

lemma radius_pos (x : V3) : 0 < D.radius x := D.polar.fittedOptics.R_pos x
lemma radius_eq {x : V3} (hx : x ∈ S2) : D.radius x = D.R x := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [radius, D.polar.fittedOptics.R_eq]
  change D.T _ + (D.R _ - D.T _) = _
  ring

lemma graph_point {x : V3} (hx : x ∈ S2) : D.Tube (D.graph x) :=
  ⟨hx,(D.hT _ hx).le,le_rfl⟩

lemma graph_frame {x : V3} (hx : x ∈ S2) {a : V3} (ha : a ⬝ᵥ x = 0) :
    D.frameE (D.graph x) a = D.R x • a := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have F := axes_frame (θ,φ)
  have hb : block (axes (θ,φ)) (D.frameE (D.graph (nVec θ φ))) =
      D.R (nVec θ φ) • (1 : M2) :=
    (D.frame_block (θ,φ) _).trans (D.gauge (θ,φ))
  have hh := block_apply F (D.frameE (D.graph (nVec θ φ))) ha
  rw [hb, Matrix.smul_mulVec, Matrix.one_mulVec, ← project_smul] at hh
  have ht : D.R (nVec θ φ) • a ⬝ᵥ nVec θ φ = 0 := by rw [smul_dotProduct,ha,smul_zero]
  exact Horizon.tangent_ext F ((D.frameE_plane (z := D.graph _) hx).tangent _)
    ht (congrFun hh 0) (congrFun hh 1)

lemma graph_lift {x : V3} (hx : x ∈ S2) {a : V3} (ha : a ⬝ᵥ x = 0) :
    D.lift (atH (D.graph x)) (cutDir D.T x a) = (D.slope x ⬝ᵥ a, 0, D.R x • a) := by
  rw [D.lift_origin, cutDir]
  simp only [D.graph_frame hx ha, slope]

lemma induced {x : V3} (hx : x ∈ S2) {a b : V3} (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) :
    D.metric (atH (D.graph x)) (cutDir D.T x a) (cutDir D.T x b) =
      D.R x ^ 2 * (a ⬝ᵥ b) := by
  rw [metric, D.graph_lift hx ha, D.graph_lift hx hb]
  simp [Collar.Fields.flat, smul_dotProduct, dotProduct_smul]
  ring

def N (x : V3) : Spin :=
  ((D.slope x ⬝ᵥ D.slope x) / (2 * D.R x ^ 2), 1, (1 / D.R x) • D.slope x)

def graphNormal (x : V3) : Event := D.lower (atH (D.graph x)) (D.N x)

lemma normal_lift {x : V3} (hx : x ∈ S2) :
    D.lift (atH (D.graph x)) (D.graphNormal x) = D.N x := by
  apply D.lift_lower hx (D.mem_domain (D.graph_point hx))
  change (1 / D.R x) • D.slope x ⬝ᵥ x = 0
  rw [smul_dotProduct, D.slope_tan hx, smul_zero]

lemma normal_null {x : V3} (hx : x ∈ S2) :
    D.metric (atH (D.graph x)) (D.graphNormal x) (D.graphNormal x) = 0 := by
  rw [metric, D.normal_lift hx]
  simp only [Collar.Fields.flat, N, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp [(D.hR _ hx).ne']
  ring

lemma normal_pair {x : V3} (hx : x ∈ S2) :
    D.metric (atH (D.graph x)) (D.graphNormal x) ell = -1 := by
  rw [metric, D.normal_lift hx, D.lift_origin]
  simp [Collar.Fields.flat, N, ell]

lemma normal_orthogonal {x : V3} (hx : x ∈ S2) {a : V3} (ha : a ⬝ᵥ x = 0) :
    D.metric (atH (D.graph x)) (D.graphNormal x) (cutDir D.T x a) = 0 := by
  rw [metric, D.normal_lift hx, D.graph_lift hx ha]
  simp only [Collar.Fields.flat, N, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp [(D.hR _ hx).ne']
  ring

def graphW (x : V3) : V3 :=
  D.twist (D.graph x) - (1 / D.radius x) • dual (D.V (D.graph x)) (D.slope x)

def Z (x : V3) := D.graphW x + (1 / D.radius x) • tgrad D.R x

lemma graphW_C1 : ContDiff ℝ 1 D.graphW :=
  ((D.twist_C2.comp D.graph_C2).of_le (by norm_num)).sub
    ((contDiff_const.div (D.radius_C2.of_le (by norm_num))
      (fun x => (D.radius_pos x).ne')).smul
      ((smooth_dual (D.V_C1.comp (D.graph_C2.of_le (by norm_num)))).clm_apply D.slope_C1))

lemma Z_C1 : ContDiff ℝ 1 D.Z :=
  D.graphW_C1.add ((contDiff_const.div (D.radius_C2.of_le (by norm_num))
    (fun x => (D.radius_pos x).ne')).smul (contDiff_tgrad D.size))

lemma graphW_tan {x : V3} (hx : x ∈ S2) : D.graphW x ⬝ᵥ x = 0 := by
  have h : PlaneMap x (D.V (D.graph x)) := D.V_plane (z := D.graph x) hx
  have hu : D.twist (D.graph x) ⬝ᵥ x = 0 := D.twist_tan (z := D.graph x) hx
  rw [graphW, sub_dotProduct, hu, smul_dotProduct, (plane_dual h).tangent, smul_zero, sub_zero]

lemma Z_tan {x : V3} (hx : x ∈ S2) : D.Z x ⬝ᵥ x = 0 := by
  rw [Z, add_dotProduct, D.graphW_tan hx, smul_dotProduct, tgrad_tan D.R x hx,
    smul_zero, add_zero]

theorem graphW_eq {x : V3} (hx : x ∈ S2) (a : V3) :
    D.graphW x ⬝ᵥ a =
    -flat (D.connection (D.graph x) (cutDir D.T x a) ell)
      (D.lift (atH (D.graph x)) (D.graphNormal x)) := by
  rw [D.normal_lift hx, graphW, D.radius_eq hx, sub_dotProduct, smul_dotProduct, dual_dot]
  simp [connection, liftJet, spin, h, F, proj, horizontal, D.lift_origin, ell,
    Collar.Fields.flat, cutDir, N, tproj, dotProduct_smul]
  ring

end Data

end Horizon

end

end NullPenrose.ShearedFit
