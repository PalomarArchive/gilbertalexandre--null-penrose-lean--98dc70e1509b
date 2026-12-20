module

public import NullPenrose.Characteristic.GramBasis

/-!
# Openness of signed orthonormalizability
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

namespace Gram

structure FrameAt (M : Raw) (y a b c d : Event) : Prop where
  aa : M.g y a a < 0
  bb : 0 < M.g y b b
  cc : 0 < M.g y c c
  dd : 0 < M.g y d d
  ab : M.g y a b = 0
  ac : M.g y a c = 0
  ad : M.g y a d = 0
  bc : M.g y b c = 0
  bd : M.g y b d = 0
  cd : M.g y c d = 0

structure Unit (M : Raw) (y a b c d : Event) : Prop where
  aa : M.g y a a = -1
  bb : M.g y b b = 1
  cc : M.g y c c = 1
  dd : M.g y d d = 1
  ab : M.g y a b = 0
  ac : M.g y a c = 0
  ad : M.g y a d = 0
  bc : M.g y b c = 0
  bd : M.g y b d = 0
  cd : M.g y c d = 0

variable {M : Raw} {y a b c d : Event}

lemma FrameAt.extend (h : FrameAt M y a b c d) :
    ∀ᶠ z in 𝓝 y, ∃ w x u v : Event, Unit M z w x u v := by
  let A := scale M (-1) (fun _ => a)
  have ha : Good M y A (-1) :=
    normalized continuousAt_const (by norm_num) (by simpa using h.aa)
  have ha' : along a A y := along_scale _ _ _ rfl
  let B := reject M (-1) A (fun _ => b)
  have hb : B y = b := ha'.reject _ h.ab
  let X := scale M 1 B
  have hx : Good M y X 1 :=
    normalized (ha.reject_cont continuousAt_const) (by norm_num) (by rw [hb,one_mul]; exact h.bb)
  have hx' : along b X y := along_scale _ _ B hb
  have hax : Orth M y A X :=
    (ha.reject_orth (by norm_num) (fun _ => b)).scale _
  let C := reject M 1 X (reject M (-1) A (fun _ => c))
  have hc : C y = c := by
    rw [show C y = reject M (-1) A (fun _ => c) y from hx'.reject _
      (by rw [ha'.reject _ h.ac]; exact h.bc)]
    exact ha'.reject _ h.ac
  let U := scale M 1 C
  have hu : Good M y U 1 :=
    normalized (hx.reject_cont (ha.reject_cont continuousAt_const))
      (by norm_num) (by rw [hc,one_mul]; exact h.cc)
  have hu' : along c U y := along_scale _ _ C hc
  have hau : Orth M y A U :=
    (hax.reject (ha.reject_orth (by norm_num) (fun _ => c)) _).scale _
  have hxu : Orth M y X U := (hx.reject_orth (by norm_num) _).scale _
  let D := reject M (-1) A (fun _ => d)
  have hd : D y = d := ha'.reject _ h.ad
  let E := reject M 1 X D
  have he : E y = d :=
    (hx'.reject _ (show M.g y b (D y) = 0 by rw [hd,h.bd])).trans hd
  let F := reject M 1 U E
  have hf : F y = d :=
    (hu'.reject _ (show M.g y c (E y) = 0 by rw [he,h.cd])).trans he
  let V := scale M 1 F
  have hv : Good M y V 1 :=
    normalized (hu.reject_cont (hx.reject_cont (ha.reject_cont continuousAt_const)))
      (by norm_num) (by rw [hf,one_mul]; exact h.dd)
  have hav : Orth M y A V :=
    (hau.reject (hax.reject (ha.reject_orth (by norm_num) _) _) _).scale _
  have hxv : Orth M y X V :=
    (hxu.reject (hx.reject_orth (by norm_num) _) _).scale _
  have huv : Orth M y U V := (hu.reject_orth (by norm_num) _).scale _
  filter_upwards [ha.2,hx.2,hu.2,hv.2,hax,hau,hav,hxu,hxv,huv]
    with z haa hxx huu hvv hax' hau' hav' hxu' hxv' huv'
  exact ⟨A z,X z,U z,V z,haa,hxx,huu,hvv,hax',hau',hav',hxu',hxv',huv'⟩

end Gram

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
