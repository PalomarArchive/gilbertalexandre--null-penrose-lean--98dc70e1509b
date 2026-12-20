module

public import NullPenrose.ShearedComplete.AngularMetric

public import NullPenrose.Uniformization.BondiCoframePrice

/-!
# Angular derivatives of the actual coframe

The cylindrical representative is smooth through the first cut.
Taking its tangential adjugate recovers the physical coframe. We
commute radial and angular derivatives on that representative and
deduce continuity of the momentum combination at the initial level.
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

open ShearedFit.Angular

namespace Rays

variable {O : Observer} {D : Gauge} {S : Expansion} {T : Radiation} (h : Rays O D S T)
variable (ω : RN.Angle) {s : ℝ}

def C (z : Base3) := h.smoothData.B.C h.smoothData.u z.1 z.2
def E (z : Base3) := Tensor.adjugate z.2 (h.C z)
def V := ShearedFit.radial h.E
def d (s : ℝ) := angularJet h.E ω s
def dv (s : ℝ) := angularJet h.V ω s

lemma C_smooth : ContDiff ℝ 2 h.C :=
  ((contDiff_fst.add (h.smoothData.delay.comp contDiff_snd)).smul contDiff_const).add h.smoothData.B.hD

lemma C_split (x : V3) (hx : x ∈ S2) (s : ℝ) : Split x (h.C (s,x)) := by
  change Split x ((s + delay O D x) • ContinuousLinearMap.id ℝ V3 +
    Tensor.adjugate x (error O D S.A (s,x)))
  constructor
  · intro v hv
    simp [adj_normal hx,smul_dotProduct,dotProduct_comm x v,hv]
  · intro v hv
    simp [add_dotProduct,adj_tangent hx,smul_dotProduct,hv]

lemma E_smooth : ContDiff ℝ 2 h.E := smooth_adjugate contDiff_snd h.C_smooth
lemma E_C1 : ContDiff ℝ 1 h.E := h.E_smooth.of_le (by norm_num)
lemma V_smooth : ContDiff ℝ 1 h.V := radial_C1 h.E_smooth

lemma E_block (hs : 0 ≤ s) : skyBlock h.E ω s = (h.ray ω).M s := by
  change block (axes ω) (Tensor.adjugate (RN.sky ω) (h.C (s,RN.sky ω))) = _
  refine (block_adjugate (axes_frame ω) _).trans ?_
  exact (congrArg adj (h.ray_represents ω hs).matrix).trans (adj_adj _)

lemma V_block (hs : 0 < s) : skyBlock h.V ω s = (h.ray ω).Dm s := by
  rw [h.ray_velocity]
  ext i j
  apply (skyBlock_deriv h.E_C1 ω s i j).unique
  apply (matrix_derivative O D ω h.order s i j).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht
  exact congrArg (fun M : M2 => M i j)
    ((h.E_block ω (le_of_lt ht)).trans (h.ray_matrix ω t))

lemma angular_identity (s : ℝ) : h.smoothData.columns ω s = L (h.d ω s) := by
  have hc := h.C_smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have he := congr_cap (T := fun _ => s+1) (ω := ω) h.E_C1 (cofactor_smooth hc)
    continuous_const (s := s) (fun p _ => by
      rw [cofactor_block]
      exact block_adjugate (axes_frame p) _) (lt_add_one s)
  change L (Momentum.jet (axes ω) (RN.sky ω) (fun x => h.C (s,x))) = L (angularJet h.E ω s)
  rw [he]
  congr 1
  funext i
  rw [cofactor_jet hc,jet_raw hc ω s (h.C_split _ (nVec_dot_self _ _) s)]
  rfl

lemma commute (s : ℝ) (i : Fin 2) :
    HasMatrixDerivAt (fun t => h.d ω t i) (h.dv ω s i) s :=
  radial_angular h.E_smooth ω s i

lemma columns_continuous : Continuous (h.smoothData.columns ω) := by
  rw [show h.smoothData.columns ω = fun s => L (h.d ω s) from funext (h.angular_identity ω)]
  apply continuous_pi
  intro i
  fin_cases i
  · exact (angular_cont h.E_C1 ω 0 1 1).sub (angular_cont h.E_C1 ω 1 1 0)
  · exact (angular_cont h.E_C1 ω 1 0 0).sub (angular_cont h.E_C1 ω 0 0 1)

lemma gamma_continuous (hr : RegularFields S T) :
    ContinuousOn (h.smoothData.γ ω) (Ici 0) := by
  apply (h.columns_continuous ω).continuousOn.sub
  have hw := continuousOn_pi.mp (h.connection_continuous hr ω)
  have hm (i j : Fin 2) : ContinuousOn (fun s => (h.ray ω).M s i j) (Ici 0) := by
    simp_rw [h.ray_matrix]
    exact (matrix_continuous O D ω h.order i j).continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact ((hm 1 1).mul (hw 0)).sub ((hm 1 0).mul (hw 1))
  · exact ((hm 0 0).mul (hw 1)).sub ((hm 0 1).mul (hw 0))

lemma gram_at (hs : 0 ≤ s) :
    (skyBlock h.E ω s)ᵀ * skyBlock h.E ω s = Transport.metric O D S.A ω s := by
  rw [h.E_block ω hs,h.ray_gram ω hs]

lemma positive_at (hs : 0 ≤ s) : 0 < (skyBlock h.E ω s).det := by
  rw [h.E_block ω hs,h.ray_matrix]
  exact h.positive ω hs

lemma parallel_at (hs : 0 < s) :
    let B := skyBlock h.V ω s * inverse (skyBlock h.E ω s)
    Bᵀ = B := by
  dsimp only
  rw [h.E_block ω hs.le,h.V_block ω hs,h.ray_matrix,h.ray_velocity]
  exact affine_parallel O D ω h.order hs.le (h.metric s hs.le _)

lemma A_eq (hs : 0 < s) :
    (h.ray ω).A s = skyBlock h.V ω s * inverse (skyBlock h.E ω s) := by
  rw [h.V_block ω hs,h.E_block ω hs.le,inverse,Matrix.mul_smul]
  rfl

lemma derivative_M (hs : 0 < s) : HasMatrixDerivAt (h.ray ω).M
    ((h.ray ω).A s * (h.ray ω).M s) s := by
  have hn := (h.positive_at ω hs.le).ne'
  rw [h.A_eq ω hs,h.E_block ω hs.le,h.V_block ω hs]
  rw [h.E_block ω hs.le] at hn
  rw [Matrix.mul_assoc,inverse_left _ hn,Matrix.mul_one]
  rw [h.ray_velocity,show (h.ray ω).M = matrix O D S.A ω from funext (h.ray_matrix ω)]
  exact matrix_derivative O D ω h.order s

end Rays

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
