module

public import NullPenrose.Characteristic.LorentzEnergy

/-!
# Directional energy of the residual matter

The source condition tests the remaining stress on the full causal
cone at each point. Maxwell stress itself satisfies the directional
energy condition, so the uncharged normalization applies.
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

namespace EM

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace TwoForm

variable (W : TwoForm) {M : Raw} {T : Tetrad} {y : Event}

theorem causal (h : T.Valid M y) {a : Event} (ha : Future T M y a) :
    0 ≤ W.stress M T y T.l a := by
  apply h.cone_suffices (W.stress_linear M T y T.l) _ _ _ ha
  · rw [W.ll h]
    positivity
  · rw [W.ln h]
    positivity
  · rw [W.ll h,W.ln h,W.lu h,W.lv h]
    exact le_of_eq (by ring)

def residual (M : Raw) (T : Tetrad) (ν : ℝ) (y a b : Event) :=
  T.einstein M ν y a b - W.stress M T y a b

lemma residual_linear (M : Raw) (T : Tetrad) (ν : ℝ) (y a : Event) :
    IsLinearMap ℝ (W.residual M T ν y a) := by
  constructor
  · intro u v
    simp only [residual,(T.einstein_last M y ν a).map_add,(W.stress_linear M T y a).map_add]
    ring
  · intro r v
    simp only [residual,(T.einstein_last M y ν a).map_smul,(W.stress_linear M T y a).map_smul,
      smul_eq_mul]
    ring

lemma residual_frame {U : Tetrad} (h : T.Valid M y) (k : U.Valid M y) (ν : ℝ) :
    W.residual M U ν y = W.residual M T ν y := by
  funext a b
  rw [residual,residual,h.einstein_eq k,W.stress_eq h k]

def Remaining (M : Raw) (r : V3 → ℝ) (ν : ℝ) : Prop :=
  ∀ z ∈ tube r, ∀ T : Tetrad, T.Valid M (atH z) → ∀ c : ℝ, 0 < c → T.l = c • ell →
    ∀ a, Future T M (atH z) a → 0 ≤ W.residual M T ν (atH z) T.l a

def ResidualEnergy (G : Geometry) (ν : ℝ) : Prop :=
  ∀ z ∈ tube G.T, ∃ T : Tetrad, T.Valid G.M (atH z) ∧
    ∀ a, G.Causal z a → 0 ≤ W.residual G.M T ν (atH z) ell a

variable {W} {G : Geometry} {ν : ℝ}

theorem ResidualEnergy.remaining (h : W.ResidualEnergy G ν) : W.Remaining G.M G.T ν := by
  intro z hz T ht c hc hl a ha
  obtain ⟨U,hu,hp⟩ := h z hz
  rw [W.residual_frame hu ht,hl,residual]
  have he : U.einstein G.M ν (atH z) (c • ell) a = c • U.einstein G.M ν (atH z) ell a :=
    (U.einstein_first G.M (atH z) ν a).map_smul c ell
  have hm : W.stress G.M U (atH z) (c • ell) a = c • W.stress G.M U (atH z) ell a :=
    (W.stress_linear' G.M U (atH z) a).map_smul c ell
  rw [he,hm,← smul_sub,smul_eq_mul]
  exact mul_nonneg hc.le (hp a (G.causal hz ht hc hl ha))

theorem Remaining.dominant {r : V3 → ℝ} (h : W.Remaining M r ν) : Dominant M r ν := by
  intro z hz T ht c hc hl a ha
  exact (W.causal ht ha).trans (sub_nonneg.mp (h z hz T ht c hc hl a ha))

theorem ResidualEnergy.energy (h : W.ResidualEnergy G ν) : G.EnergyCondition ν := by
  intro z hz
  obtain ⟨u,v,hv⟩ := G.standard hz
  refine ⟨_,_,hv,fun a ha => ?_⟩
  have hf : Future (Tetrad.standard (horizontal u) (horizontal v)) G.M (atH z) a :=
    ⟨ha.1,((G.frame.basis z hz).hl a).trans_le (neg_nonpos.mpr ha.2.2.1),
      ((G.frame.basis z hz).hn a).trans_le (neg_nonpos.mpr ha.2.1),ha.2.2.2⟩
  rw [← Tetrad.einstein_standard]
  exact h.remaining.dominant z hz _ hv 1 one_pos (one_smul ℝ ell).symm a hf

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
