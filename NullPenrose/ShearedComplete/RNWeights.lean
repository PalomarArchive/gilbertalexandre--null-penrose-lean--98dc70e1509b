module

public import NullPenrose.ShearedComplete.RNBounds
public import NullPenrose.ShearedComplete.RNTermBound

/-!
# The isotropic, anisotropic and electromagnetic moment terms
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
open Polar FiniteInequality


namespace RN

variable {θ : Voltage} {a y s : ℝ}

def isotropic (θ : Voltage) (a y s : ℝ) := kY θ a y s / (2 * Lker θ a y)
def anisotropic (θ : Voltage) (a y s : ℝ) := hY θ a y s / (2 * Lker θ a y)
def chargeWeight (θ : Voltage) (a y s : ℝ) := wY θ a y s / (2 * Lker θ a y)

namespace Sub

variable (h : Sub θ a y)
include h

lemma normalize {F : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (fun z : Triple => F z.1 z.2.1 z.2.2) (a,y,s)) :
    ContDiffAt ℝ 2 (fun z : Triple => F z.1 z.2.1 z.2.2 / (2 * Lker θ z.1 z.2.1)) (a,y,s) := by
  have hL := h.smooth_L.comp (a,y,s)
    (show ContDiffAt ℝ 2 (fun z : Triple => (z.1,z.2.1)) (a,y,s) by fun_prop)
  exact hf.div (contDiffAt_const.mul hL) (mul_ne_zero two_ne_zero h.L_pos.ne')

lemma k_initial (ht : θ.val = 1) : kY θ a y 0 = 0 := by
  rw [kY,h.R_zero,k,mass2,charge,ht]
  field_simp [h.ha.ne']
  ring

lemma w_initial : wY θ a y 0 = 0 := by simp [wY,h.l_zero]

lemma w_flat : HasDerivAt (chargeWeight θ a y) 0 0 := by
  have hr := (h.diff_R (s := 0) le_rfl).differentiableAt
  have hd : DifferentiableAt ℝ (gY θ a y) 0 := by
    have hv := (h.smooth_gY le_rfl).comp (0:ℝ)
      (show ContDiffAt ℝ 2 (fun t : ℝ => (a,y,t)) 0 by fun_prop)
    exact hv.differentiableAt (by norm_num)
  refine ((((hd.hasDerivAt.const_mul (2*charge θ a)).mul h.l_diff_zero).div
    (hr.hasDerivAt.pow 3) (pow_ne_zero _ (h.pos le_rfl).ne')).div_const
      (2 * Lker θ a y)).congr_deriv ?_
  simp [h.l_zero]

end Sub

namespace Term

variable {τ : ℝ} (hcut : τ = 0 ∨ θ.val = 1) (P : Profile)

def shift (τ : ℝ) (P : Profile) (x : V3) := P.T x - τ

def first (hcut : τ = 0 ∨ θ.val = 1) (P : Profile) : Term θ where
  T := shift τ P
  A p s := P.A p (τ+s)
  W := isotropic θ
  n := 0
  hT := P.hT.sub contDiff_const
  hA := P.hA.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))
  hW h hs := h.normalize (F := kY θ) (h.smooth_kY hs)
  degree d p s := by rw [P.A_deg, pow_zero,one_mul]
  cross p h he := by
    have ht : P.T p.1 = τ := sub_eq_zero.mp he
    have hv := hcut.resolve_left (by rw [← ht]; exact (P.pos _).ne')
    exact ⟨by simp [isotropic,h.k_initial hv],Or.inl (by rw [add_zero,← ht,P.A_endpoint])⟩
  bounded l hl := by
    have hm := length_pos (θ := θ) (one_div_pos.mpr (peak_pos θ))
    refine ⟨2 / (l * length θ 0),by positivity,?_⟩
    intro a y s ha h hs
    rw [pow_zero,mul_one]
    exact h.normalized_k hl ha hs

def second (θ : Voltage) (τ : ℝ) (P : Profile) : Term θ where
  T := shift τ P
  A p s := P.B p (τ+s)
  W := anisotropic θ
  n := 2
  hT := P.hT.sub contDiff_const
  hA := P.hB.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))
  hW h hs := h.normalize (F := hY θ) (h.smooth_hY hs)
  degree d p s := P.B_deg d p (τ+s)
  cross p h he := by
    have ht : P.T p.1 = τ := sub_eq_zero.mp he
    exact ⟨by simp [anisotropic,hY,h.l_zero],Or.inl (by rw [add_zero,← ht,P.B_endpoint])⟩
  bounded l hl :=
    ⟨112/l,by positivity,fun ha h hs => h.normalized_h hl ha hs⟩

end Term

namespace Current

variable (A : Current) (τ : ℝ)

def pairing (B : Arg → V3) (p : Arg) (s : ℝ) : ℝ :=
  A.star (τ+s,p.1) ⬝ᵥ B p

def insert (θ : Voltage) (P : Profile) (B : Arg → V3)
    (hB : ContDiff ℝ 2 B) (hd : ∀ d p, B (dilate d p) = d • B p) : Term θ where
  T := Term.shift τ P
  A := A.pairing τ B
  W := chargeWeight θ
  n := 1
  hT := P.hT.sub contDiff_const
  hA := contDiff_dot (A.smooth.comp ((contDiff_const.add contDiff_snd).prodMk
    (contDiff_fst.comp contDiff_fst))) (hB.comp contDiff_fst)
  hW h hs := h.normalize (F := wY θ) (h.smooth_wY hs)
  degree d p s := by rw [pairing,hd,dotProduct_smul,pow_one]; rfl
  cross _ h _ := ⟨by simp [chargeWeight,h.w_initial],Or.inr h.w_flat⟩
  bounded _ _ := ⟨4,by norm_num, fun _ h hs => by rw [pow_one]; exact h.normalized_w hs⟩

def reInsert (θ : Voltage) (S : Physical) : Term θ :=
  A.insert τ θ S.toShape.re (fun p => p.1 ⨯₃ p.2)
    crossBL.isBoundedBilinearMap.contDiff (by intro d p; simp [dilate])

def imInsert (θ : Voltage) (S : Physical) : Term θ :=
  A.insert τ θ S.toShape.im Prod.snd contDiff_snd (by intros; rfl)

end Current

end RN


end

end NullPenrose.ShearedFit
