module

public import NullPenrose.Uniformization.SachsCylinderLuminosity

/-!
# Positivity and causal contractions

The source-free two-form contributes a nonnegative Maxwell stress to
the outgoing Einstein row. Positivity on future causal vectors implies
the dual row is nonspacelike.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder

variable {D : Cylinder} {t : ℝ} {x : V3} {u v : Event}

lemma charged_dominant {W U : EM.TwoForm} (h : D.Charged W U) : D.Dominant := by
  intro t ht x hx
  have hs := D.split t ht x hx
  obtain ⟨u,v,hu⟩ := (D.spacelike t ht x hx).pair hx
  obtain ⟨T,hT,hp⟩ := h.energy t ht x hx
  have hv := hu.valid hs
  refine ⟨_,_,hv,fun b hb => ?_⟩
  have hf : Future (Tetrad.standard (horizontal u) (horizontal v)) D.M (atH (t,x)) b :=
    ⟨hb.1,(hs.hl b).trans_le (neg_nonpos.mpr hb.2.2.1),
      (hs.hn b).trans_le (neg_nonpos.mpr hb.2.1),hb.2.2.2⟩
  have he := hp b hb
  rw [W.residual_frame hv hT] at he
  rw [← Tetrad.einstein_standard]
  exact (W.causal hv hf).trans (sub_nonneg.mp he)

lemma future_standard (hs : D.M.Split (atH (t,x))) {b : Event}
    (hb : Future (Tetrad.standard u v) D.M (atH (t,x)) b) : D.causal t x b := by
  refine ⟨hb.1,?_,?_,hb.2.2.2⟩
  · exact neg_nonpos.mp ((hs.hn b).symm.trans_le hb.2.2.1)
  · exact neg_nonpos.mp ((hs.hl b).symm.trans_le hb.2.1)

lemma causal_contraction {M : Gaussian.Raw} {y : Event} {T : Tetrad}
    (ht : T.Valid M y) {f : Event → ℝ} (hf : IsLinearMap ℝ f)
    (h : ∀ b, Future T M y b → 0 ≤ f b) : T.contract f f ≤ 0 := by
  have hh := ((ht.cone_iff hf).mp h).2.2
  rw [Tetrad.contract]
  linarith only [hh]

namespace Foliation

variable {a r : ℝ} {X : Fields} {L : D.Foliation a}

namespace Physical

variable (H : L.Physical X) (hr : a < r)
include H hr

lemma causal_out (x : Sph) : D.causal (L.time r (pt x)) (pt x) (L.frame .out (r,pt x)) := by
  refine ⟨H.joint.tangent hr x .out,?_,?_,(H.out_null hr x).le⟩
  · rw [H.joint.out hr]
    simpa [ell] using (L.increasing _ hr _ (pt_mem_S2 x)).le
  rw [H.joint.out hr]
  simp [ell]

lemma causal_in (x : Sph) :
    D.causal (L.time r (pt x)) (pt x) (L.frame .inward (r,pt x)) := by
  let n := L.frame .inward (r,pt x)
  have ht : Tan (pt x) n := H.joint.tangent hr x .inward
  have hp : 0 < n.2.1 :=
    pos_of_mul_pos_right ((H.N_time hr x).symm ▸ one_pos) (L.increasing _ hr _ (pt_mem_S2 x)).le
  have he : D.M.g (L.chart (r,pt x)) n n = 0 := in_null hr L x
  refine ⟨ht,?_,hp.le,he.le⟩
  rw [pair_split (L.split hr x)] at he
  have hq : 0 ≤ D.M.Q (L.chart (r,pt x)) n n := by
    by_cases h : n.2.2 = 0
    · simp [Gaussian.Raw.Q,h,show horizontal 0 = 0 from rfl]
    exact (L.spacelike hr x _ ht h).le
  change 0 ≤ n.1
  exact nonneg_of_mul_nonneg_left (by linarith only [he,hq]) hp

end Physical

end Foliation

end Cylinder

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
