module

public import NullPenrose.Characteristic.MaxwellCoulomb

/-!
# The terminal gauge of a Coulomb sheet

The graph correction cancels the angular derivative of the terminal
radius. The scaled connection then vanishes in all skies.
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

open EM

namespace Chart.Coulomb

variable {C : Chart} {W : TwoForm} {ν : ℝ} (h : C.Coulomb W ν)
include h

lemma radius {x : V3} (hx : x ∈ S2) : C.S.R x = C.S.T x + C.S.aC := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have ht := C.S.hT _ hx
  have he := (C.S.graph (θ,φ)).symm.trans (h (θ,φ) _ ⟨ht.le,le_rfl⟩).1
  have hs := congrArg (fun M : M2 => M 0 0) he
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at hs
  exact (sq_eq_sq₀ (C.S.hR _ hx).le (add_pos ht C.S.aC_pos).le).mp hs

lemma connection (θ φ : ℝ) : C.S.rawZ C.M.torsion (nVec θ φ) = 0 := by
  let x := nVec θ φ
  let ω := (θ,φ)
  have F := axes_frame ω
  have hx : x ∈ S2 := F.hxx
  have ht := C.S.hT _ hx
  have hh := C.S.time.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hc : ContDiff ℝ 1 (fun _ : V3 => C.S.aC) := contDiff_const
  have hd := tgrad_congr_S2 (C.S.size.of_le (by norm_num)) (hh.add hc)
    (fun a b => h.radius (nVec_dot_self a b)) θ φ
  rw [congrFun (tgrad_add hh hc) _,tgrad_const,Pi.zero_apply,add_zero] at hd
  have hh := (C.S.graph_shape ω).symm.trans (h ω _ ⟨ht.le,le_rfl⟩).2.1
  rw [skyBlock] at hh
  have hw := (h ω _ ⟨ht.le,le_rfl⟩).2.2.1
  refine NullPenrose.ShearedFit.tangent_ext F (C.S.rawZ_tan _ hx) (zero_dotProduct _) ?_
  dsimp only [ScreenMetric.rawZ]
  rw [hw,hd,project_add,project_sub,project_smul,project_smul,project_tangent F,
    block_apply F _ (tgrad_tan _ _ hx),block_dual,← Matrix.smul_mulVec,
    ← Matrix.transpose_smul,hh,Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.smul_mulVec,Matrix.one_mulVec,h.radius hx]
  abel

end Chart.Coulomb

namespace Affine

open Mobius

namespace Segment

variable (A : Segment) (S : Sky A.geometry) {W : TwoForm} {ν : ℝ}
  (hm : W.ResidualEnergy A.geometry ν)
  {B : Sky A.geometry} (hc : B.normalized.Coulomb (W.pull B.input.map) ν)
include hm hc

lemma coulomb_connection {x : V3} (hx : x ∈ S2) : S.Z x = 0 := by
  have hb {y : V3} (hy : y ∈ S2) : B.Z y = 0 := by
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hy
    have H := A.admissible hm.energy B
    rw [B.Z_eq H.dominant.convergence,H.Z_eq,hc.connection]
  have he := (Transition.compatible B S).pulls.square hx
  exact dotProduct_self_eq_zero.mp (he.trans (by rw [hb ((Transition.compatible B S).maps hx),
    zero_dotProduct,mul_zero]))

lemma coulomb_charged (U : TwoForm) (τ : ℝ) : S.chargedAt W U τ ν = S.charged W U ν := by
  funext θ φ
  dsimp only [Sky.chargedAt,Sky.charged,Sky.aspect,Sky.flux]
  rw [A.coulomb_connection S hm hc (nVec_dot_self θ φ),zero_dotProduct,mul_zero,mul_zero]

end Segment

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
