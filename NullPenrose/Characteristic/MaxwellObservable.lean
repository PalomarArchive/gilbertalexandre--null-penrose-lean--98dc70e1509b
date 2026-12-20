module

public import NullPenrose.Characteristic.MaxwellFinite

/-!
# The normal Maxwell stress on the observed cut

The Coulomb part of the stress is controlled by the physical
Einstein contraction on the same cut. This estimate transfers to
large cuts without choosing affine extensions outside the sheet.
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

open EM

def matter (ν θ φ : ℝ) :=
  let x := nVec θ φ
  (S.cutFrame x (eθ θ φ) (eφ θ φ)).einstein G.M ν (S.cut x)
    (S.outgoing x) (S.normal x)

lemma normalField_C1 (W : TwoForm) : ContDiff ℝ 1 (S.normalField W) :=
  (((W.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (S.cut_C6.of_le (by norm_num))).clm_apply
     ((S.lapse_C5.of_le (by norm_num)).smul contDiff_const)).clm_apply S.normal_C1

def component (W : TwoForm) (θ φ : ℝ) := S.normalField W (nVec θ φ)

lemma component_cont (W : TwoForm) : C2 (S.component W) :=
  (S.normalField_C1 W).continuous.comp continuous_nVec

theorem component_bound {W U : TwoForm} {ν : ℝ} (hs : SourceFree W U G.M G.T)
    (hm : W.ResidualEnergy G ν) (θ φ : ℝ) :
    S.component W θ φ ^ 2 + S.component U θ φ ^ 2 ≤ S.matter ν θ φ := by
  let x := nVec θ φ
  let T := S.cutFrame x (eθ θ φ) (eφ θ φ)
  let z := (G.T (S.φ x),S.φ x)
  have hx := S.sky (nVec_dot_self θ φ)
  have hz : z ∈ tube G.T := ⟨hx,(G.frame.pos _ hx).le,le_rfl⟩
  have ht : T.Valid G.M (atH z) := S.cutFrame_valid (frameS θ φ)
  obtain ⟨σ,hh⟩ := (hs.hodge z hz).complement ht
  have he := hm.remaining z hz T ht (S.lapse x) (S.lapse_pos x) rfl T.n
    ⟨ht.hn,ht.ln.trans_le (by norm_num),ht.nn.le,ht.nn.le⟩
  have hd : W.F (atH z) T.u T.v ^ 2 = U.F (atH z) T.l T.n ^ 2 := by
    rw [hh.ln,mul_pow,hh.unit,one_mul]
  unfold TwoForm.residual at he
  rw [W.ln ht,hd] at he
  exact sub_nonneg.mp he

variable {ν : ℝ} (H : S.normalized.Admissible ν)

def sheet : Physical := H.optical.physical

lemma sheet_radius {x : V3} (hx : x ∈ S2) : (S.sheet H).fitted.R x = S.R x :=
  (S.normalized.data H.dominant.convergence).radius_eq hx

lemma sheet_area : (S.sheet H).aC = G.aC := by
  rw [sheet,H.optical.area,← S.area]
  exact S.normalized.S.collar_area H.dominant.convergence S.normalized.M.torsion
    (S.normalized.P H.dominant.convergence) S.normalized.torsion_C2
    (S.normalized.P_C2 H.dominant.convergence)

lemma sheet_pressure (θ φ : ℝ) :
    (S.sheet H).fitted.pg ν θ φ = S.expansion S.normal θ φ := by
  rw [sheet,H.optical.pg_eq,S.transverse_expansion,S.pressure_geometric H.dominant.convergence]

lemma sheet_Z {x : V3} (hx : x ∈ S2) : (S.sheet H).fitted.Z x = S.Z x := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [sheet,H.optical.Z_eq,S.Z_eq H.dominant.convergence]

lemma sheet_aspect : (S.sheet H).fitted.measured ν = S.aspect (1/3) ν := by
  rw [sheet,H.optical.measured_eq,S.aspect_eq,S.optical_eq H.dominant.convergence]

include H in
lemma charged_cont (W U : TwoForm) : C2 (S.charged W U ν) := by
  have ha : C2 (S.aspect (1/3) ν) := (S.aspect_eq _).symm ▸
    (S.measured_eq H).symm ▸ H.measured_cont
  exact ha.add (((S.R_C5.continuous.comp continuous_nVec).pow 3).mul
    (((S.component_cont W).pow 2).add ((S.component_cont U).pow 2)))

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
