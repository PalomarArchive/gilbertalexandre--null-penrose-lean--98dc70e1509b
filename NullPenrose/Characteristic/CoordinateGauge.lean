module

public import NullPenrose.Characteristic.CoordinateAcceleration

/-!
# The Gaussian and affine jet conditions

In a null coordinate frame of the given metric the inaffinity equals
half the transverse derivative of the outgoing null component. If both
coordinate lines have zero acceleration, the full transverse gauge
condition follows, including the ambient radial slot.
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

def inaffinity (M : Raw) (z : Base) := M.d (atH z) other ell ell / 2

structure HorizonFrame (M : Raw) (T : V3 → ℝ) : Prop where
  cut : Continuous T
  pos : ∀ x ∈ S2, 0 < T x
  basis : ∀ z ∈ tube T, M.Split (atH z)

namespace HorizonFrame

variable {M : Raw} {T : V3 → ℝ} (H : M.HorizonFrame T)
    {z : Base} (hz : z ∈ tube T)
include H hz

lemma horizontal_const {a b : Event} {r : ℝ}
    (he : ∀ z ∈ tube T, M.g (atH z) a b = r)
    {c : Event} (hc : Tan z.2 c) (hc₀ : c.2.1 = 0) : M.d (atH z) c a b = 0 := by
  have h₁ := (M.component_C2 a b).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hd := tube_diff (h₁.comp atH_smooth) (contDiff_const (c := r))
    H.cut H.pos (fun _ h => he _ h) hz (a := foot c) hc
  rw [horizon_diff h₁, atH_foot hc₀, fderiv_const_apply] at hd
  exact (M.d_eq ..).trans hd

lemma outgoing {c : Event} (hc : Tan z.2 c) (hc₀ : c.2.1 = 0) (a : Event) :
    M.d (atH z) c ell a = 0 :=
  H.horizontal_const hz (fun z h => (H.basis z h).hl a) hc hc₀

lemma incoming {c : Event} (hc : Tan z.2 c) (hc₀ : c.2.1 = 0) (a : Event) :
    M.d (atH z) c other a = 0 :=
  H.horizontal_const hz (fun z h => (H.basis z h).hn a) hc hc₀

lemma pair {a : Event} (ha : Tan z.2 a) :
    M.d (atH z) a ell ell = a.2.1 * M.d (atH z) other ell ell := by
  have hd := H.outgoing hz (c := atH (foot a)) ha rfl ell
  have he : a = atH (foot a) + a.2.1 • other := by simp [atH,foot,other]
  conv_lhs => rw [he]
  rw [d,map_add,map_smul,add_apply,add_apply,smul_apply,smul_apply,smul_eq_mul]
  exact (congrArg (· + _) hd).trans (zero_add _)

lemma symbol {a : Event} (ha : Tan z.2 a) :
    M.K (atH z) ell ell a = M.inaffinity z * M.g (atH z) ell a := by
  rw [K,H.outgoing hz (ell_tan _) rfl,H.pair hz ha,inaffinity,(H.basis _ hz).hl]
  ring

lemma affine (h : M.K (atH z) ell ell other = 0) : M.d (atH z) other ell ell = 0 := by
  have hd := H.symbol hz (other_tan _)
  rw [inaffinity,(H.basis _ hz).hl, show other.2.1 = 1 from rfl] at hd
  linarith only [hd,h]

lemma adapted (h : ∀ b, Tan z.2 b → M.K (atH z) other other b = 0) (b : Event) :
    M.d (atH z) other other b = 0 := by
  have hh : M.d (atH z) other other other = 0 := by
    have he := h other (other_tan _)
    rw [K] at he
    linarith only [he]
  have he {c : Event} (hc : Tan z.2 c) (hc₀ : c.2.1 = 0) :
      M.d (atH z) other other c = 0 := by
    have hp := h c hc
    rw [K,H.incoming hz hc hc₀] at hp
    linarith only [hp]
  have hn : M.d (atH z) other other (horizontal z.2) = 0 := by
    rw [M.d_symm]
    change M.d (atH z) other (horizontal (atH z).2.2) other = 0
    rw [M.d_normal (y := atH z) hz.1 (other_tan _)]
    change -M.g (atH z) 0 other = 0
    simp
  have hb : b = atH (foot (proj z.2 b)) + b.2.1 • other +
      (b.2.2 ⬝ᵥ z.2) • horizontal z.2 := by
    simp [atH,foot,proj,tproj,other,horizontal]
  rw [hb,d,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change M.d (atH z) other other (atH (foot (proj z.2 b))) + _ * M.d _ _ _ _ +
    _ * M.d _ _ _ _ = _
  rw [he (c := atH (foot (proj z.2 b))) (Collar.proj_tan hz.1 b) rfl,hh,hn,mul_zero,
    mul_zero,zero_add,zero_add]

end HorizonFrame

end Raw

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
