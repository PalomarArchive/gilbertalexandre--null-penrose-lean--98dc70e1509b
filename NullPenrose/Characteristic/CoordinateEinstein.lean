module

public import NullPenrose.Characteristic.CoordinatePullback

/-!
# Covariance of the Einstein tensor

Transport a full null tetrad through the differential of the coordinate
map and compare the two four-dimensional traces.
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

namespace Change

variable (P : Change) (M : Raw)

def frame (y u v : Event) := (Tetrad.standard u v).map (P.D y)

namespace At

variable {P : Change} {y : Event} (H : P.At y)
include H

lemma valid {u v : Event} (h : (Tetrad.standard u v).Valid (P.pullback M) y) :
    (P.frame y u v).Valid M (P.f y) := by
  have hh : H.chart.y.2.2 ∈ S2 := H.chart.sphere.self_of_nhds
  rw [H.center] at hh
  have hl : Tan y.2.2 ell := h.hl
  have hn : Tan y.2.2 other := h.hn
  have hu : Tan y.2.2 u := h.hu
  have hv : Tan y.2.2 v := h.hv
  exact ⟨hh,H.tangent hl,H.tangent hn,H.tangent hu,H.tangent hv,
    (P.metric M hl hl).symm.trans h.ll,(P.metric M hl hn).symm.trans h.ln,
    (P.metric M hl hu).symm.trans h.lu,(P.metric M hl hv).symm.trans h.lv,
    (P.metric M hn hn).symm.trans h.nn,(P.metric M hn hu).symm.trans h.nu,
    (P.metric M hn hv).symm.trans h.nv,(P.metric M hu hu).symm.trans h.uu,
    (P.metric M hu hv).symm.trans h.uv,(P.metric M hv hv).symm.trans h.vv⟩

lemma chart_frame {u v : Event} (hu : Tan y.2.2 u) (hv : Tan y.2.2 v) :
    H.chart.tetrad u v = P.frame y u v := by
  simp only [Param.tetrad,frame,Tetrad.map,Tetrad.standard,H.linear hu,H.linear hv,
    H.linear (ell_tan _),H.linear (other_tan _)]

lemma lower_eq {a b c : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) :
    Coordinates.lower (H.chart.metric M) a b c =
      Coordinates.lower ((P.pullback M).pull y) a b c :=
  (H.lower M ha hb hc).trans ((P.pullback M).lower_eq H.hx a b c).symm

lemma R_eq {u v a b c e : Event} (hu : Tan y.2.2 u) (hv : Tan y.2.2 v)
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) (he : Tan y.2.2 e) :
    Coordinates.R (H.chart.metric M) u v a b c e =
      Coordinates.R ((P.pullback M).pull y) u v a b c e := by
  have h₁ (d : Event) (hd : Tan y.2.2 d) :=
    H.lower_eq M ha hc hd
  have h₂ (d : Event) (hd : Tan y.2.2 d) :=
    H.lower_eq M hb he hd
  have h₃ (d : Event) (hd : Tan y.2.2 d) :=
    H.lower_eq M hb hc hd
  have h₄ (d : Event) (hd : Tan y.2.2 d) :=
    H.lower_eq M ha he hd
  simp only [Coordinates.R,Coordinates.principal,Coordinates.screen,Coordinates.normals,
    H.second M ha hc hb he,H.second M hb he ha hc,H.second M ha he hb hc,H.second M hb hc ha he,
    h₁ _ hu,h₁ _ hv,h₁ _ (ell_tan _),h₁ _ (other_tan _),
    h₂ _ hu,h₂ _ hv,h₂ _ (ell_tan _),h₂ _ (other_tan _),
    h₃ _ hu,h₃ _ hv,h₃ _ (ell_tan _),h₃ _ (other_tan _),
    h₄ _ hu,h₄ _ hv,h₄ _ (ell_tan _),h₄ _ (other_tan _)]

lemma tensor {u v : Event} (ht : (Tetrad.standard u v).Valid (P.pullback M) y)
    (hs : M.Split (P.f y)) {a b c e : Event}
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) (he : Tan y.2.2 e) :
    Coordinates.R ((P.pullback M).pull y) u v a b c e =
      (P.frame y u v).R M (P.f y) (P.D y a) (P.D y b) (P.D y c) (P.D y e) := by
  have hu : Tan y.2.2 u := ht.hu
  have hv : Tan y.2.2 v := ht.hv
  have hv' : (H.chart.tetrad u v).Valid M H.chart.y := by
    rw [H.chart_frame hu hv,H.center]
    exact H.valid M ht
  have hs' : M.Split H.chart.y := H.center.symm ▸ hs
  rw [← H.R_eq M hu hv ha hb hc he, H.chart.riemann M hv' hs',
    H.chart_frame hu hv,H.center,H.linear ha,H.linear hb,H.linear hc,H.linear he]

end At

end Change

namespace Chart

variable (C : Chart) {z : Base} (hz : z ∈ tube C.S.T)
    {u v : V3} (F : Frame u v z.2)

include hz F

lemma valid :
    (Tetrad.standard (C.B z u) (C.B z v)).Valid C.M (atH z) := by
  have hl := C.null_product hz
  exact ⟨hz.1,ell_tan _,other_tan _,C.B_tan hz.1 u,C.B_tan hz.1 v,
    (hl ell).1.trans (neg_zero), (hl other).1,
    (hl (C.B z u)).1.trans neg_zero,(hl (C.B z v)).1.trans neg_zero,
    (hl other).2.trans neg_zero,(hl (C.B z u)).2.trans neg_zero,(hl (C.B z v)).2.trans neg_zero,
    (C.orthogonal hz F.hux F.hux).trans F.hu,(C.orthogonal hz F.hux F.hvx).trans F.huv,
    (C.orthogonal hz F.hvx F.hvx).trans F.hv⟩

variable {M : Raw} {P : Change} (hp : P.At (atH z))
    (hg : C.M = P.pullback M) (hs : M.Split (P.f (atH z)))

include hp hg hs

local notation "pointY" => atH z
local notation "T" => P.frame (atH z) (C.B z u) (C.B z v)

lemma riemann_map {a b c e : Event}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hc : Tan z.2 c) (he : Tan z.2 e) :
    C.M.R (pointY) (C.B z u) (C.B z v) a b c e =
      (T).R M (P.f (pointY)) (P.D (pointY) a) (P.D (pointY) b) (P.D (pointY) c) (P.D (pointY) e) := by
  have ht := C.valid hz F
  rw [hg] at ht
  rw [← C.coordinates hz _ _ ha hb hc he,hg]
  exact hp.tensor M ht hs ha hb hc he

lemma ricci_map {a b : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) :
    C.M.ricci (pointY) (C.B z u) (C.B z v) a b =
      (T).ricci M (P.f (pointY)) (P.D (pointY) a) (P.D (pointY) b) := by
  have h := C.B_tan (z := z) hz.1
  rw [Raw.ricci,C.riemann_map hz F hp hg hs (h u) ha hb (h u),
    C.riemann_map hz F hp hg hs (h v) ha hb (h v),
    C.riemann_map hz F hp hg hs (ell_tan _) ha hb (other_tan _),
    C.riemann_map hz F hp hg hs (other_tan _) ha hb (ell_tan _)]
  rfl

lemma scalar_map :
    C.M.scalar (pointY) (C.B z u) (C.B z v) = (T).scalar M (P.f (pointY)) := by
  have h := C.B_tan (z := z) hz.1
  rw [Raw.scalar,C.ricci_map hz F hp hg hs (h u) (h u),
    C.ricci_map hz F hp hg hs (h v) (h v),
    C.ricci_map hz F hp hg hs (ell_tan _) (other_tan _),
    C.ricci_map hz F hp hg hs (other_tan _) (ell_tan _)]
  rfl

theorem einstein_map (ν : ℝ) {a b : Event} (ha : Tan z.2 a) (hb : Tan z.2 b) :
    C.M.einstein ν (pointY) (C.B z u) (C.B z v) a b =
      (T).einstein M ν (P.f (pointY)) (P.D (pointY) a) (P.D (pointY) b) := by
  rw [Raw.einstein,C.ricci_map hz F hp hg hs ha hb,C.scalar_map hz F hp hg hs,
    hg,P.metric M (y := atH z) ha hb]
  rfl

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
