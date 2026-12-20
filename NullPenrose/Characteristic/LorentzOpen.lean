module

public import NullPenrose.Characteristic.GramOpen

/-!
# Open Lorentzian locus of a smooth ambient form

On the sphere the radial direction is the kernel. A timelike vector
and three spacelike vectors in orthonormal position give a null tetrad
by projection, and conversely a null tetrad supplies the signed frame.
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

namespace Raw

variable (M : Raw)

lemma project_left {y : Event} (hy : y.2.2 ∈ S2) (a b : Event) :
    M.g y (proj y.2.2 a) b = M.g y a b := by
  have hp : proj y.2.2 a = a - (a.2.2 ⬝ᵥ y.2.2) • horizontal y.2.2 := by
    rcases a with ⟨t,r,w⟩
    simp [proj,horizontal,tproj]
  rw [hp,map_sub,map_smul,sub_apply,smul_apply,M.normal y hy,smul_zero,sub_zero]

lemma project_right {y : Event} (hy : y.2.2 ∈ S2) (a b : Event) :
    M.g y a (proj y.2.2 b) = M.g y a b := by
  rw [M.symm,M.project_left hy,M.symm]

def LorentzAt (y : Event) : Prop := ∃ T : Tetrad, T.Valid M y

def domain : Set Event := interior {y | y.2.2 ∈ S2 → M.LorentzAt y}

lemma open_domain : IsOpen M.domain := isOpen_interior

lemma lorentz {y : Event} (hy : y ∈ M.domain) (hx : y.2.2 ∈ S2) : M.LorentzAt y :=
  (show y.2.2 ∈ S2 → M.LorentzAt y from interior_subset hy) hx

end Raw

variable {M : Raw} {y a b c d : Event} {T : Tetrad}

lemma Gram.Unit.lorentz (h : Gram.Unit M y a b c d) (hx : y.2.2 ∈ S2) :
    M.LorentzAt y := by
  have hn : M.g y b a = 0 := (M.symm ..).trans h.ab
  let V : Tetrad := ⟨proj y.2.2 (a+b),proj y.2.2 ((1/2:ℝ) • (a-b)),proj y.2.2 c,proj y.2.2 d⟩
  refine ⟨V,hx,Collar.proj_tan hx _,Collar.proj_tan hx _,Collar.proj_tan hx _,
    Collar.proj_tan hx _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [V,M.project_left hx,M.project_right hx,map_smul,map_add,map_sub,add_apply,
      sub_apply,smul_apply,smul_eq_mul,h.aa,h.bb,h.cc,h.dd,h.ab,h.ac,h.ad,h.bc,h.bd,h.cd,hn] <;>
    norm_num

lemma Tetrad.Valid.frameAt (h : T.Valid M y) :
    Gram.FrameAt M y (T.l + T.n) (T.l - T.n) T.u T.v := by
  constructor <;> simp only [map_add,map_sub,add_apply,sub_apply,h.ll,h.ln,h.nl,h.nn,
    h.lu,h.lv,h.nu,h.nv,h.uu,h.uv,h.vv] <;> norm_num

lemma Tetrad.Valid.mem_domain (h : T.Valid M y) : y ∈ M.domain := by
  rw [Raw.domain,mem_interior_iff_mem_nhds]
  filter_upwards [h.frameAt.extend] with z hz
  obtain ⟨w,x,u,v,H⟩ := hz
  exact H.lorentz

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
