module

public import NullPenrose.ShearedComplete.AngularProduct
public import NullPenrose.ShearedComplete.AngularRadial
public import NullPenrose.ShearedComplete.CodazziContraction

/-!
# The two angular jets of a parallel coframe

The shape-tensor derivative can be computed from q and q′ or from the
angular derivatives of the coframe and its velocity. The two give the same
answer on every open ray, and the prescribed one-sided jets are the limits.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)

namespace Angular

lemma jet_smul {M : Base → Endo} (h : ContDiff ℝ 1 M) (c : ℝ)
    (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet (fun z => c • M z) ω s i = c • angularJet M ω s i := by
  let x := nVec ω.1 ω.2
  let v := axes ω i
  have hc : ContDiff ℝ 1 (fun z => c • M z) := (contDiff_const (c := c)).smul h
  have hd := derivative (contDiff_slice (smooth hc) s) x v
  have he := (derivative (contDiff_slice (smooth h) s) x v).const_smul c
  have hh := hd.unique (he.congr_of_eventuallyEq (Eventually.of_forall (fun t => by
    change tangentPart _ (c • _) = c • tangentPart _ _
    ext w
    simp [tangentPart_apply,tproj,smul_dotProduct,smul_sub,smul_smul]
    ring)))
  change block (axes ω) (fderiv ℝ (fun y => restrict (fun z => c • M z) (s,y)) x v) = _
  rw [hh,block_smul]
  rfl

end Angular

namespace FiniteCoframe

open Angular

variable (S : FiniteCoframe)

lemma C_split (x : V3) (hx : x ∈ S2) (s : ℝ) : Split x (S.polar.C (s,x)) := by
  change Split x (innerMap S.u S.T S.D s x)
  rw [S.inner_eq]
  constructor
  · intro v hv
    simp [adj_normal hx,smul_dotProduct,dotProduct_comm x v,hv]
  · intro v hv
    simp [add_dotProduct,sub_dotProduct,adj_tangent hx,smul_dotProduct,hv]

lemma C_block (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock S.polar.C ω s = adj (skyBlock S.Q ω s) := by
  change block (axes ω) (innerMap S.u S.T S.D s (nVec ω.1 ω.2)) = _
  have F := axes_frame ω
  rw [S.inner_eq,block_add,block_sub,block_smul,block_identity F,block_adjugate F,
    block_adjugate F,show block (axes ω) (S.Q (S.T (nVec ω.1 ω.2),nVec ω.1 ω.2)) = _
      from S.gauge ω, adj_scalar, sub_self,add_zero]
  rfl

theorem polar_jet (ω : ℝ × ℝ) (s : ℝ) : S.polar.d ω s = angularJet S.Q ω s := by
  have hq : ContDiff ℝ 1 S.Q := S.smooth.of_le (by norm_num)
  have hc : ContDiff ℝ 1 S.polar.C := S.polar.C_C2.of_le (by norm_num)
  have he := congr_cap (T := fun _ => s+1) (ω := ω) hc (cofactor_smooth hq)
    continuous_const (fun p _ => (S.C_block p s).trans (cofactor_block S.Q p s).symm)
    (lt_add_one s)
  funext i
  have hh := congrFun he i
  rw [jet_raw hc ω s (S.C_split _ (nVec_dot_self _ _) s),cofactor_jet hq] at hh
  exact (congrArg adj hh).trans (adj_adj _)

lemma polar_jet_deriv (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    HasMatrixDerivAt (fun t => S.polar.d ω t i) (angularJet (radial S.Q) ω s i) s :=
  (radial_angular (S.smooth.of_le (by norm_num)) ω s i).congr
    (fun t => congrFun (S.polar_jet ω t).symm i)

end FiniteCoframe

namespace ScreenMetric

open Angular

variable (S : ScreenMetric) (ω : ℝ × ℝ) {s : ℝ}

lemma metric_jet (hs : s ∈ Ico 0 (S.T (nVec ω.1 ω.2))) :
    angularJet S.q ω s = fun i => metricRate (skyBlock S.Q ω s) (angularJet S.Q ω s i) := by
  have hq : ContDiff ℝ 1 S.Q := S.Q_C3.of_le (by norm_num)
  have he := congr_cap (ω := ω) (S.smooth.of_le (by norm_num))
    (product_smooth (transpose_smooth hq) hq) S.time.continuous
    (s := s) (fun p hp => by
      rw [product_block,transpose_block,S.Q_metric p ⟨hs.1,hp.le⟩]) hs.2
  rw [he]
  funext i
  rw [product_jet (transpose_smooth hq) hq,transpose_jet hq,transpose_block]
  rfl

lemma angular_velocity (hs : s ∈ Ico 0 (S.T (nVec ω.1 ω.2))) :
    angularJet (radial S.q) ω s = Parallel.velocityJet
      (skyBlock S.Q ω s) (skyBlock (radial S.Q) ω s)
      (angularJet S.Q ω s) (angularJet (radial S.Q) ω s) := by
  have hq : ContDiff ℝ 1 S.Q := S.Q_C3.of_le (by norm_num)
  have hv : ContDiff ℝ 1 (radial S.Q) := (radial_smooth (k := 2) S.Q_C3).of_le (by norm_num)
  have hg : ContDiff ℝ 1 (radial S.q) := (radial_smooth (k := 3) S.smooth).of_le (by norm_num)
  have hc := product_smooth (transpose_smooth hq) hv
  have hd : ContDiff ℝ 1 (fun z => (2:ℝ) • product (transpose S.Q) (radial S.Q) z) :=
    (contDiff_const (c := (2:ℝ))).smul hc
  have he := congr_cap (ω := ω) hg hd S.time.continuous (s := s) (fun p hp => by
    have hm : s ∈ Icc 0 (S.T (nVec p.1 p.2)) := ⟨hs.1,hp.le⟩
    rw [S.derivative p hm, metricRate,
      Parallel.gram_velocity (S.Q_positive p hm).ne' (S.parallel p hm),← two_smul ℝ]
    change _ = block (axes p) ((2:ℝ) • product (transpose S.Q) (radial S.Q) (s,nVec p.1 p.2))
    rw [block_smul]
    exact congrArg ((2:ℝ) • ·) ((product_block _ _ p s).trans
      (congrArg (· * skyBlock (radial S.Q) p s) (transpose_block _ _ _))).symm) hs.2
  rw [he]
  funext i
  rw [jet_smul hc, product_jet (transpose_smooth hq) hv, transpose_jet hq, transpose_block]
  rfl

lemma connection_eq (hs : s ∈ Ico 0 (S.T (nVec ω.1 ω.2))) :
    S.Γ ω s = Parallel.connection (skyBlock S.Q ω s) (angularJet S.Q ω s) := by
  rw [Γ,S.metric_jet ω hs,← S.Q_metric ω (Ico_subset_Icc_self hs)]
  exact Parallel.connection_eq (S.Q_positive ω (Ico_subset_Icc_self hs)).ne' _

lemma shape_jet (hs : s ∈ Ico 0 (S.T (nVec ω.1 ω.2))) :
    S.dB ω s = Parallel.coordinateJet (skyBlock S.Q ω s)
      (skyBlock (radial S.Q) ω s) (angularJet S.Q ω s) (angularJet (radial S.Q) ω s) := by
  have hc := Ico_subset_Icc_self hs
  rw [dB, ← S.Q_metric ω hc,S.derivative ω hc,S.metric_jet ω hs,S.angular_velocity ω hs]
  exact Parallel.mixed_shape_derivative (S.Q_positive ω hc).ne' _ _ (S.parallel ω hc)

theorem codazzi_eq (hs : s ∈ Ico 0 (S.T (nVec ω.1 ω.2))) :
    let M := skyBlock S.Q ω s
    let V := skyBlock (radial S.Q) ω s
    let D := angularJet S.Q ω s
    let H := angularJet (radial S.Q) ω s
    let A := V * inverse M
    let dA := Parallel.opticalJet M V D H
    S.beta ω s = NullConstraints.betaC M (D 0) (D 1) A (dA 0) (dA 1) := by
  have hc := Ico_subset_Icc_self hs
  dsimp only
  rw [beta, S.connection_eq ω hs, S.shape_jet ω hs, S.B_eq ω hc]
  exact Parallel.codazzi_eq (S.Q_positive ω hc).ne' (S.parallel ω hc) _ _

end ScreenMetric


end

end NullPenrose.ShearedFit
