module

public import NullPenrose.Characteristic.SachsFrame

/-!
# Source-free spacetime fields and the residual causal condition

The Hodge star is the volume contraction in an oriented null tetrad. Its sign
agrees with positive angular area and our electric density convention. The
energy hypothesis tests the residual Einstein row against actual future
causal vectors of the spacetime metric.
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

lemma frame_volume {G : Raw} {T : Tetrad} {z : Event} (h : T.Valid G z) :
    T.vol G z T.l T.n T.u T.v = 1 := by
  have he : T.rows G z T.l T.n T.u T.v = 1 := by
    ext i j
    rw [T.rows_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Tetrad.legs,Tetrad.coords,h.ll,h.ln,h.lu,h.lv,h.nl,h.nn,h.nu,h.nv,
        h.ul,h.un,h.uu,h.uv,h.vl,h.vn,h.vu,h.vv]
  rw [Tetrad.vol,he,Matrix.det_one]

lemma hodge_eq {G : Raw} {T : Tetrad} {z : Event} {W U : EM.TwoForm} (h : T.Valid G z)
    (he : ∀ a b, Tan z.2.2 a → Tan z.2.2 b → U.F z a b = -W.dual T G z a b) :
    W.Complement U T z (-1) := by
  have hd {a b : Event} (ha : Tan z.2.2 a) (hb : Tan z.2.2 b) :=
    (he _ _ ha hb).trans (congrArg Neg.neg (W.minors a b h h))
  refine ⟨by norm_num,?_,?_,?_,?_,?_,?_⟩
  · rw [hd h.hl h.hn]
    simp [T.dup13,T.dup23,frame_volume h]
  · rw [hd h.hu h.hv]
    simp only [T.dup13,T.dup14,T.dup24,zero_mul]
    rw [T.swap13,T.swap24,frame_volume h]
    ring
  · rw [hd h.hl h.hu]
    simp only [T.dup13,T.dup23,T.dup24,zero_mul]
    rw [T.swap23,frame_volume h]
    ring
  · rw [hd h.hl h.hv]
    simp only [T.dup13,T.dup24,zero_mul]
    rw [T.swap23,T.swap34,frame_volume h]
    ring
  · rw [hd h.hn h.hu]
    simp only [T.dup13,T.dup14,T.dup23,T.dup24,zero_mul]
    rw [T.swap13,T.swap23,frame_volume h]
    ring
  · rw [hd h.hn h.hv]
    simp only [T.dup13,T.dup14,T.dup24,zero_mul]
    rw [T.swap13,T.swap23,T.swap34,frame_volume h]
    ring

def future (M : Sachs.Metric) (y b : Event) : Prop :=
  Sachs.Metric.tangent y b ∧ M.g y ell b ≤ 0 ∧ M.g y (M.n y) b ≤ 0 ∧ M.g y b b ≤ 0

variable {M : Sachs.Metric} {W U : EM.TwoForm} {a r : ℝ} {X : Luminosity.Fields}
  {x : Sph} {u v : V3}

lemma future_test {y : Event} {m : M.Valid y} {T : Tetrad} (h : T.Valid (freeze m) y)
    (hl : T.l = ell) (hn : T.n = M.n y) {α β i j : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : i^2+j^2 ≤ 2*α*β) :
    future M y (α • T.l + β • T.n + i • T.u + j • T.v) := by
  let b := α • T.l + β • T.n + i • T.u + j • T.v
  have ht : Tan y.2.2 b := by
    have hl' := h.hl
    have hn' := h.hn
    have hu' := h.hu
    have hv' := h.hv
    unfold Tan at *
    simp only [b,Prod.snd_add,Prod.smul_snd,add_dotProduct,smul_dotProduct,
      hl',hn',hu',hv',smul_zero,add_zero]
  refine ⟨(dotProduct_comm _ _).trans ht,?_,?_,?_⟩
  · rw [← hl,← freeze_eq m h.hl ht]
    simp only [b,map_add,map_smul,smul_eq_mul,h.ll,h.ln,h.lu,h.lv]
    linarith
  · rw [← hn,← freeze_eq m h.hn ht]
    simp only [b,map_add,map_smul,smul_eq_mul,h.nl,h.nn,h.nu,h.nv]
    linarith
  · rw [← freeze_eq m ht ht]
    simp only [b,map_add,map_smul,smul_eq_mul,add_apply,smul_apply,
      h.ll,h.ln,h.lu,h.lv,h.nl,h.nn,h.nu,h.nv,h.ul,h.un,h.uu,h.uv,h.vl,h.vn,h.vu,h.vv]
    linarith only [hc]

/-- Closed spacetime forms, their Hodge relation, and the Einstein current
after subtracting the electromagnetic stress. -/
structure Physical (H : M.Restriction X a) (W U : EM.TwoForm) : Prop where
  field : ∀ r, a < r → ∀ x : Sph, W.ClosedAt (Sachs.point r x)
  companion : ∀ r, a < r → ∀ x : Sph, U.ClosedAt (Sachs.point r x)
  hodge : ∀ r (hr : a < r) (x : Sph) (u v : V3),
    Dyad x (SachsGraph.metric X r (pt x)) u v → crossProduct u v = pt x →
      ∀ c d, Tan (pt x) c → Tan (pt x) d →
        U.F (Sachs.point r x) c d =
          -W.dual (dyadFrame M r x u v) (freeze (H.regular.cut hr x)) (Sachs.point r x) c d
  causal : ∀ r (_hr : a < r) (x : Sph) (u v : V3),
    Dyad x (SachsGraph.metric X r (pt x)) u v → crossProduct u v = pt x →
      ∀ b, future M (Sachs.point r x) b →
        contracted M W (dyadFrame M r x u v) (Sachs.point r x) b ≤
          -M.g (Sachs.point r x) (M.current r x) b
  radiative : ScaledOrder 1 2 U.radiation
  dual_radiative : ScaledOrder 1 2 W.radiation

variable {p : Ex} (Y : Smooth.Orders X) (h : X.Solves p a)
  {H : M.Restriction X a} (hp : Physical H W U)

include Y h hp

theorem Physical.components : Electromagnetic M W U X a := by
  refine ⟨hp.field,hp.companion,?_,hp.radiative,hp.dual_radiative⟩
  intro r hr x
  obtain ⟨u,v,F,ho⟩ := oriented_dyad (SkyFamily.geometry Y h x hr)
  have hf := valid H hr F
  refine ⟨u,v,F,ho,hodge_eq hf (hp.hodge r hr x u v F ho),?_⟩
  intro α β i j ha hb hc
  exact sub_nonneg.mpr (hp.causal r hr x u v F ho _ (future_test hf rfl rfl ha hb hc))

theorem Physical.source : Source (Y.expansion h) (Radiation.fromFields X) W U a :=
  (hp.components Y h).source Y h H

theorem Physical.verified (C : Cut)
    (d : SkyFamily.Differentiated X) (ha : ∀ x : Sph, a < C.radius (pt x)) :
    ∃ F : Observer → RN.Radiation,
      ∀ O, Verified (data C O Y h d ha).toComplete (F O) (total C W U) :=
  (hp.source Y h).all_observers C Y h d ha

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
