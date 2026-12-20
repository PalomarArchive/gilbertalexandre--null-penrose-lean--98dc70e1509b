module

public import NullPenrose.Characteristic.SachsDual

/-!
# Reading the residual stress from spacetime curvature

The two tangential projections are evaluated at the metric dyad, including
the luminosity normalization. Their squared sum is the angular co-metric
square divided by the luminosity radius squared.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

open SachsGraph

variable {M : Sachs.Metric} {W U : EM.TwoForm} {r a : ℝ} {x : Sph} {u v : V3}
  {X : Luminosity.Fields} (H : M.Restriction X a) (hr : a < r)
  (F : Dyad x (SachsGraph.metric X r (pt x)) u v) (ho : crossProduct u v = pt x)
  (hd : W.Complement U (dyadFrame M r x u v) (Sachs.point r x) (-1))

local notation "T" => dyadFrame M r x u v
local notation "y" => Sachs.point r x
local notation "z" => (r,pt x)
local notation "p₀" => density U (r,pt x)
local notation "b₀" => density W (r,pt x)
local notation "B" => reciprocal (Smooth.deviation X (r,pt x))
local notation "K" => momentum (p₀) (b₀) (U.radiation z) (W.radiation z)
local notation "I" => Matter.covector X x r - (K)

include H hr

lemma current_horizontal (v : V3) :
    -M.g (y) (M.current r x) (horizontal (r⁻¹ • v)) = Matter.covector X x r ⬝ᵥ v / r := by
  have he : M.ricciLA r x = Matter.covector X x r := funext fun i => (H.mixed r hr x i).symm
  rw [show horizontal (r⁻¹ • v) = Sachs.angular _ from rfl,H.current_pair hr x,
    neg_neg,he,dotProduct_smul,smul_eq_mul,div_eq_inv_mul]

include hd ho in
lemma row_n :
    row M W r x (T) (T).n = X.e.atPoint r x - ((p₀)^2 + (b₀)^2) := by
  rw [row,stress_ln H.regular hr,coulomb ho hd]
  have he : W.F (y) (T).u (T).v = (b₀) := flux_axis W r ho
  have hn : M.g (y) (M.current r x) (T).n = -M.einsteinLN r x :=
    (H.regular.current_null_pair hr x).2
  rw [he,hn,neg_neg,H.incoming r hr x]

include F hd ho in
lemma row_u : row M W r x (T) (T).u = (I) ⬝ᵥ u / r := by
  have hp := H.regular.start.trans hr
  rw [row,stress_lu H.regular hr,coulomb ho hd]
  have he : W.F (y) (T).u (T).v = (b₀) := flux_axis W r ho
  rw [he]
  dsimp only [dyadFrame]
  rw [current_horizontal H hr,component W r x F.hu,component W r x F.hv]
  simp only [momentum,sub_dotProduct,smul_dotProduct,smul_eq_mul,(angular_duality hp F hd).1]
  ring

include F hd ho in
lemma row_v : row M W r x (T) (T).v = (I) ⬝ᵥ v / r := by
  have hp := H.regular.start.trans hr
  rw [row,stress_lv H.regular hr,coulomb ho hd]
  have he : W.F (y) (T).u (T).v = (b₀) := flux_axis W r ho
  rw [he]
  dsimp only [dyadFrame]
  rw [current_horizontal H hr,component W r x F.hu,component W r x F.hv]
  simp only [momentum,sub_dotProduct,smul_dotProduct,smul_eq_mul,(angular_duality hp F hd).2]
  ring

include F hd in
lemma row_l (hB : Riemannian x (Smooth.deviation X (r,pt x))) :
    row M W r x (T) (T).l =
      2 * (X.j.atPoint r x - focus (B) r (U.radiation z)) := by
  have hp := H.regular.start.trans hr
  have hl : M.g (y) (M.current r x) (T).l = -M.ricciLL r x :=
    (H.regular.current_null_pair hr x).1
  rw [row,stress_ll H.regular hr,hl,neg_neg,← H.outgoing r hr x,focus,
    norm_dyad F hB rfl (U.radiation z) (tproj_tangent (pt_dot_self _) _)]
  dsimp only [dyadFrame]
  rw [component W r x F.hu,component W r x F.hv,(angular_duality hp F hd).1,
    (angular_duality hp F hd).2]
  field_simp
  ring

include F hd ho in
theorem energy.remaining {p : Ex} (h : X.Solves p a)
    (hB : Riemannian x (Smooth.deviation X (r,pt x)))
    (he : energy M W r x (T)) :
    Matter.Cone (B) r (X.j.atPoint r x - focus (B) r (U.radiation z))
      (X.e.atPoint r x - ((p₀)^2 + (b₀)^2)) (I) := by
  have hv (V : EM.TwoForm) : V.radiation z ⬝ᵥ pt x = 0 :=
    tproj_tangent (pt_dot_self _) _
  have ht : (I) ⬝ᵥ pt x = 0 := by
    simp only [momentum,sub_dotProduct,smul_dotProduct,(SkyFamily.matter h x hr).2,
      hv,smul_zero,sub_zero]
  have hp := H.regular.start.trans hr
  have hh := he.cone
  dsimp only at hh
  rw [row_l H hr F hd hB,row_n H hr ho hd,row_u H hr F ho hd,row_v H hr F ho hd] at hh
  refine ⟨nonneg_of_mul_nonneg_right hh.1 (by norm_num),hh.2.1,?_⟩
  rw [norm_dyad F hB rfl _ ht]
  have hm := hh.2.2
  field_simp at hm
  linarith only [hm]

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
