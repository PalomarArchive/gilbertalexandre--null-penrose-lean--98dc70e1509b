module

public import NullPenrose.Characteristic.CoordinateInvariant

/-!
# The future cone in the old null coordinates

For a causal vector the mixed component with the generator determines
the future half cone away from the generator itself. On the generator
the transverse null direction fixes the remaining sign.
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

namespace Affine

lemma pair_split {M : Raw} {y : Event} (h : M.Split y) (a b : Event) :
    M.g y a b = -(a.1 * b.2.1 + a.2.1 * b.1) + M.Q y a b := by
  conv_lhs => rw [decomp a]
  rw [map_add,map_add,map_smul,map_smul,add_apply,add_apply,smul_apply,smul_apply,
    h.hl,h.hn,h.angular]
  simp only [smul_eq_mul]
  ring

namespace Geometry

variable (G : Geometry)

def Causal (z : Base) (a : Event) : Prop :=
  Tan z.2 a ∧ 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ G.M.g (atH z) a a ≤ 0

lemma q_nonneg {z : Base} (hz : z ∈ tube G.T) {a : Event} (ha : Tan z.2 a) :
    0 ≤ G.M.Q (atH z) a a := by
  by_cases h : a.2.2 = 0
  · simp [Raw.Q,h,show horizontal 0 = 0 from rfl]
  · exact (G.spacelike z hz _ ha h).le

lemma causal {z : Base} (hz : z ∈ tube G.T) {T : Tetrad}
    (h : T.Valid G.M (atH z)) {c : ℝ} (hc : 0 < c) (he : T.l = c • ell)
    {a : Event} (ha : Future T G.M (atH z) a) : G.Causal z a := by
  have hs := G.frame.basis z hz
  have hl := ha.2.1
  rw [he,map_smul,smul_apply,hs.hl,smul_eq_mul,mul_neg,neg_nonpos] at hl
  have hn := h.ln
  rw [he,map_smul,smul_apply,hs.hl,smul_eq_mul,mul_neg,neg_inj] at hn
  have ht : 0 < T.n.2.1 := pos_of_mul_pos_right (hn.symm ▸ one_pos) hc.le
  have hp := nonneg_of_mul_nonneg_right hl hc
  refine ⟨ha.1,?_,hp,ha.2.2.2⟩
  have hg := ha.2.2.2
  rw [pair_split hs] at hg
  rcases hp.eq_or_lt with ha₀ | ha₀
  · rw [← ha₀,zero_mul,mul_zero,add_zero,neg_zero,zero_add] at hg
    have hv : a.2.2 = 0 := by
      by_contra hne
      exact (G.spacelike z hz _ ha.1 hne).not_ge hg
    have hb : a = a.1 • ell := by
      conv_lhs => rw [decomp a,← ha₀,hv]
      simp [show horizontal 0 = 0 from rfl]
    have hm := ha.2.2.1
    rw [G.M.symm _ T.n,hb,map_smul,smul_apply,hs.hl,smul_eq_mul,mul_neg,neg_nonpos] at hm
    exact nonneg_of_mul_nonneg_left hm ht
  · exact nonneg_of_mul_nonneg_left (by linarith only [hg,G.q_nonneg hz ha.1]) ha₀

/-- It suffices to compute the Einstein tensor in one orthonormal screen
frame at each point, using only the given time orientation. -/
def EnergyCondition (ν : ℝ) : Prop :=
  ∀ z ∈ tube G.T, ∃ u v : Event, (Tetrad.standard u v).Valid G.M (atH z) ∧
    ∀ a, G.Causal z a → 0 ≤ G.M.einstein ν (atH z) u v ell a

theorem dominant {ν : ℝ} (he : G.EnergyCondition ν) : Dominant G.M G.T ν := by
  intro z hz T ht c hc hl a ha
  obtain ⟨u,v,hs,hp⟩ := he z hz
  rw [hs.einstein_eq ht,hl]
  have hf := (Tetrad.standard u v).einstein_first G.M (atH z) ν a
  have hm : (Tetrad.standard u v).einstein G.M ν (atH z) (c • ell) a =
      c • (Tetrad.standard u v).einstein G.M ν (atH z) ell a := hf.map_smul c ell
  rw [hm,smul_eq_mul,Tetrad.einstein_standard]
  exact mul_nonneg hc.le (hp a (G.causal hz ht hc hl ha))

end Geometry

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
