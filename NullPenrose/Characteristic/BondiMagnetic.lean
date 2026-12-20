module

public import NullPenrose.Characteristic.BondiLift

/-!
# The normal density and radiation of a pulled-back two-form

Both terms in the graph flux come from evaluating one pulled-back two-form.
The exterior equation will consequently differentiate the same density.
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

variable (O : Observer) (D : Gauge) (hc : ContDiff ℝ 4 D.chart)
variable (W : EM.TwoForm) (ω : RN.Angle) {s : ℝ}

lemma angular_axis (hs : 0 ≤ s) (i : Fin 2) :
    (chart O D hc).D (atH (s,RN.sky ω)) (horizontal (axes ω i)) =
      factor O (sourceAt O ω) • graphTangent O D s (pt (sourceAt O ω)) (frameAt O ω i) := by
  have he : fderiv ℝ O.x (RN.sky ω) (axes ω i) =
      factor O (sourceAt O ω) • frameAt O ω i := by
    change _ = O.f (pt (sourceAt O ω)) • _
    rw [sourceAt_eq O ω]
    exact NullPenrose.Uniformization.FG.Rest.Reboost.dx_axis O ω i
  rw [angular O D hc hs,he,graphTangent,graphTangent,map_smul,smul_eq_mul,
    smul_add,smul_smul,horizontal_smul]
  rfl

lemma trace {x u v : V3} (F : Frame u v x) (s : ℝ) :
    let z := (D.tilted O s x,x)
    W.F (atH z) (graphTangent O D s x u) (graphTangent O D s x v) =
      W.density z + fderiv ℝ (D.tilted O s) x (W.current z) := by
  let z := (D.tilted O s x,x)
  have hu : W.current z ⬝ᵥ u = W.radiation z ⬝ᵥ v := by
    change crossProduct (W.radiation z) x ⬝ᵥ _ = _
    rw [← cross_anticomm,neg_dotProduct,Horizon.turn_left F]
    ring
  have hv : W.current z ⬝ᵥ v = -(W.radiation z ⬝ᵥ u) := by
    change crossProduct (W.radiation z) x ⬝ᵥ _ = _
    rw [← cross_anticomm,neg_dotProduct,Horizon.turn_right F]
  have ht : W.current z ⬝ᵥ x = 0 := by
    change crossProduct (W.radiation z) x ⬝ᵥ _ = _
    rw [← cross_anticomm,neg_dotProduct,Horizon.turn_tan,neg_zero]
  dsimp only
  rw [F.decomp (W.current z),ht,hu,hv,zero_smul,add_zero,map_add,map_smul,map_smul,
    W.radiation_dot (z := z) F.hux,W.radiation_dot (z := z) F.hvx]
  simp only [graphTangent,map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul,W.self,W.skew _ (horizontal u) ell,W.angular,F.hx]
  dsimp only [EM.TwoForm.density,z]
  ring

lemma pulled_density (hs : 0 ≤ s) :
    (W.pull (chart O D hc)).density (s,RN.sky ω) =
      distance O D ω s ^ 2 * flux O D W (s,RN.sky ω) := by
  have hf := factor_positive O (sourceAt O ω)
  rw [show RN.sky ω = nVec ω.1 ω.2 from rfl,EM.TwoForm.density_eq]
  change (W.pull (chart O D hc)).F (atH (s,RN.sky ω))
    (horizontal (axes ω 0)) (horizontal (axes ω 1)) = _
  rw [W.pull_eq,angular_axis O D hc ω hs,angular_axis O D hc ω hs,on_sheet O D hc hs,
    map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  rw [← sourceAt_pt O ω,trace O D W (frameAt_frame O ω)]
  change _ = distance O D ω s ^ 2 * ((W.density (position O D ω s) +
    fderiv ℝ (D.tilted O s) (pt (sourceAt O ω)) (W.current (position O D ω s))) / radius O D ω s ^ 2)
  rw [radius_eq]
  have hd := distance_pos O D ω hs
  field_simp
  rfl

lemma wave_axis (hs : 0 < s) (i : Fin 2) :
    (W.pull (chart O D hc)).radiation (s,RN.sky ω) ⬝ᵥ axes ω i =
      wave O D W.radiation (s,RN.sky ω) ⬝ᵥ axes ω i := by
  rw [(W.pull (chart O D hc)).radiation_dot (z := (s,RN.sky ω)) (Screen.tangent (axes_frame ω) i),
    W.pull_eq,angular_axis O D hc ω hs.le,generator O D hc hs,on_sheet O D hc hs.le,
    wave_eq O D _ _ hs.le]
  dsimp only
  rw [← sourceAt_pt O ω]
  conv_rhs =>
    rw [axes_sent O ω i,smul_dotProduct,O.orthogonal (pt_dot_self _),smul_dotProduct,
      W.radiation_dot (z := (D.tilted O s (pt (sourceAt O ω)),pt (sourceAt O ω)))
        (Screen.tangent (frameAt_frame O ω) i)]
  simp only [graphTangent,map_smul,smul_apply,map_add,
    smul_eq_mul,W.self]
  rw [factor]
  ring

lemma pulled_wave (hs : 0 < s) :
    (W.pull (chart O D hc)).radiation (s,RN.sky ω) = wave O D W.radiation (s,RN.sky ω) := by
  let x := pt (sourceAt O ω)
  have hx := pt_dot_self (sourceAt O ω)
  have hn : wave O D W.radiation (s,RN.sky ω) ⬝ᵥ RN.sky ω = 0 := by
    rw [wave_eq O D _ _ hs.le]
    dsimp only
    rw [← sourceAt_pt O ω]
    conv_lhs =>
      rhs
      rw [← sent O ω,← O.normal hx]
    rw [smul_dotProduct,O.orthogonal hx,smul_dotProduct,EM.TwoForm.radiation,
      tproj_tangent hx,smul_zero,smul_zero]
  have ht : (W.pull (chart O D hc)).radiation (s,RN.sky ω) ⬝ᵥ RN.sky ω = 0 :=
    tproj_tangent (nVec_dot_self _ _) _
  apply ((axes_frame ω).decomp _).trans
  symm
  apply ((axes_frame ω).decomp _).trans
  rw [wave_axis O D hc W ω hs 0,wave_axis O D hc W ω hs 1]
  change _ + (wave O D W.radiation (s,RN.sky ω) ⬝ᵥ RN.sky ω) • _ =
    _ + ((W.pull (chart O D hc)).radiation (s,RN.sky ω) ⬝ᵥ RN.sky ω) • _
  rw [hn,ht]

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
