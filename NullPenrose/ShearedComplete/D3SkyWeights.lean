module

public import NullPenrose.ShearedComplete.D3SkyAmplitude

/-!
# Contraction estimates for the complete coframe

For a pair of unit directions the normalized radial weights have total
mass one. Neither their concentration near critical impact nor their tails
cost a data-dependent factor.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

open D2.Extension Unconditional NullPenrose.Characteristic.Momentum

variable {S : SkyInput} {B C a d s : ℝ} {p q : Arg} {P : Probe}

def contract (S : SkyInput) (P : Probe) (a d : ℝ) (p : Arg) (s : ℝ) :=
  P.weight a (dilate d p) s (S.deviation s p.1)

lemma contract_eq (hp : IsUnit p) :
    S.contract P a d p s =
      kY uncharged a (d^2) s * P.I p (S.deviation s p.1) +
      d^2 * hY uncharged a (d^2) s * P.J p (S.deviation s p.1) := by
  rw [contract,Probe.weight_apply,hp.impact_eq,P.iD,P.jD]
  ring

lemma mass_bound (ha : Sub uncharged a (d^2)) (hs : 0 ≤ s)
    {x y D : ℝ} (hx : |x| ≤ D) (hy : |y| ≤ D) :
    |kY uncharged a (d^2) s * x + d^2 * hY uncharged a (d^2) s * y| ≤
      massKernel a (d^2) s * D := by
  have hk := ha.kY_nonneg hs
  have hh := mul_nonneg (sq_nonneg d) (ha.hY_nonneg hs)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hh,massKernel,add_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx hk)
    (mul_le_mul_of_nonneg_left hy hh)).trans (by
      rw [← add_mul]
      exact le_add_of_nonneg_left (mul_nonneg hk ((abs_nonneg _).trans hx)))

lemma Amplitude.contract_bound (H : Amplitude S B) (H' : ProbeBound P C)
    (ha : Sub uncharged a (d^2)) (hp : IsUnit p) (hs : 0 ≤ s) :
    |S.contract P a d p s| ≤ massKernel a (d^2) s * (C * B) := by
  rw [contract_eq hp]
  exact mass_bound ha hs (H.eval_bound hs hp H'.first) (H.eval_bound hs hp H'.second)

lemma Amplitude.contract_diff (H : Amplitude S B) (H' : ProbeBound P C)
    (ha : Sub uncharged a (d^2)) (hp : IsUnit p) (hq : IsUnit q) (hs : 0 ≤ s) :
    |S.contract P a d q s - S.contract P a d p s| ≤
      massKernel a (d^2) s * (C * B * ‖q-p‖) := by
  rw [contract_eq hp,contract_eq hq,add_sub_add_comm,← mul_sub,← mul_sub]
  exact mass_bound ha hs (H.diff_bound hs hp hq H'.first H'.pos.le)
    (H.diff_bound hs hp hq H'.second H'.pos.le)

def Isotropic (P : Probe) (r : ℝ) :=
  ∀ a d s p, IsUnit p →
    P.weight a (dilate d p) s (ContinuousLinearMap.id ℝ V3) = massKernel a (d^2) s * r

lemma trace_isotropic : Isotropic Probe.trace 1 := by
  intro a d s p hp
  have h : p.1 ⬝ᵥ p.1 = 1 := hp.1
  have he : Probe.trace.I p (ContinuousLinearMap.id ℝ V3) = 2 := by
    change Screen.tr p.1 (ContinuousLinearMap.id ℝ V3) = _
    simp [Screen.tr,h]
    norm_num
  have hj : Probe.trace.J p (ContinuousLinearMap.id ℝ V3) = 1 := hp.2
  rw [Probe.weight_apply,Probe.iD,Probe.jD,hp.impact_eq,he,hj,massKernel,KY]
  ring

lemma twist_isotropic : Isotropic Probe.twist 0 := by
  intro a d s p hp
  have he : Probe.twist.I p (ContinuousLinearMap.id ℝ V3) = 0 := by
    change -(curlVec (ContinuousLinearMap.id ℝ V3) ⬝ᵥ p.1) = _
    simp [curlVec,dotProduct,Fin.sum_univ_three]
  have hj : Probe.twist.J p (ContinuousLinearMap.id ℝ V3) = 0 := by
    change -(p.2 ⬝ᵥ (p.1 ⨯₃ p.2)) = _
    rw [dot_cross_self,neg_zero]
  rw [Probe.weight_apply,Probe.iD,Probe.jD,he,hj]
  ring

theorem contract_integral (S : SkyInput) {r : ℝ} (h : Isotropic P r)
    (ha : Sub uncharged a (d^2)) (hp : IsUnit p) :
    IntegrableOn (S.contract P a d p) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), S.contract P a d p s) =
        2 * Lker uncharged a (d^2) *
          (r * (S.u p.1 - mean S.u) + P.total S.atlas a (dilate d p)) := by
  have hq : Sub uncharged a (impact (dilate d p)) := by rwa [hp.impact_eq]
  obtain ⟨hf,hf'⟩ := P.total_int S.atlas hq hp.1
  rw [hp.impact_eq] at hf'
  obtain ⟨hm,he⟩ := ha.massKernel_int
  have eq : S.contract P a d p =
      fun s => P.weight a (dilate d p) s (S.atlas.perturbation s (dilate d p).1) +
        massKernel a (d^2) s * (r * (S.u p.1 - mean S.u)) := by
    funext s
    rw [contract,deviation,map_add,map_smul,smul_eq_mul,h _ _ s p hp]
    congr 1
    ring
  rw [eq]
  have hi := hm.integrable.mul_const (r * (S.u p.1 - mean S.u))
  refine ⟨hf.integrable.fun_add hi,?_⟩
  rw [integral_add hf hi,hf',integral_mul_const,he]
  ring

theorem kernel_estimate {g : ℝ → ℝ} {D V : ℝ} (ha : Sub uncharged a (d^2))
    (he : (∫ s in Ioi (0:ℝ), g s) = 2 * Lker uncharged a (d^2) * V)
    (h : ∀ s, 0 ≤ s → |g s| ≤ massKernel a (d^2) s * D) :
    |V| ≤ D := by
  obtain ⟨hm,hi⟩ := ha.massKernel_int
  have hh := norm_integral_le_of_norm_le (f := g) (hm.integrable.mul_const D)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      rw [Real.norm_eq_abs]
      exact h s (mem_Ioi.mp hs).le)
  have hp := mul_pos two_pos ha.L_pos
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos hp,integral_mul_const,hi] at hh
  exact le_of_mul_le_mul_left hh hp

theorem Amplitude.controlled (H : Amplitude S B) (H' : ProbeBound P C)
    {r : ℝ} (hi : Isotropic P r) {f : ℝ → Arg → ℝ}
    (he : ∀ a p, p.1 ∈ S2 →
      f a p = r * (S.u p.1 - mean S.u) + P.total S.atlas a p) :
    ControlledProbe f (C * B) := by
  have hv (a d : ℝ) (ha : Sub uncharged a (d^2)) (p : Arg) (hp : IsUnit p) :
      IntegrableOn (S.contract P a d p) (Ioi 0) ∧
        (∫ s in Ioi (0:ℝ), S.contract P a d p s) =
          2 * Lker uncharged a (d^2) * f a (dilate d p) := by
    rw [he a (dilate d p) hp.1]
    exact contract_integral S hi ha hp
  constructor
  · intro a d ha p hp
    exact kernel_estimate ha (hv a d ha p hp).2
      (fun _ hs => H.contract_bound H' ha hp hs)
  intro a d ha p q hp hq
  obtain ⟨ha₁,he₁⟩ := hv a d ha p hp
  obtain ⟨ha₂,he₂⟩ := hv a d ha q hq
  apply kernel_estimate (g := fun s => S.contract P a d q s - S.contract P a d p s) ha
  · rw [integral_sub ha₂ ha₁,he₂,he₁,mul_sub]
  exact fun _ hs => H.contract_diff H' ha hp hq hs

lemma ProbeBound.mono {D : ℝ} (h : ProbeBound P C) (he : C ≤ D) :
    ProbeBound P D :=
  ⟨h.pos.trans_le he,h.first.mono he,h.second.mono he⟩

/-- One absolute comparison constant controls the normalized kernels in
both channels for every admissible datum and every subcritical impact. -/
theorem intrinsic_control : ∃ C, 0 < C ∧ ∀ S : SkyInput, ∀ B, Amplitude S B →
    ∃ K : Centered S, K.M = C * B := by
  obtain ⟨R,hR,h⟩ := resize
  obtain ⟨X,hx⟩ := probe_bound Probe.trace
  obtain ⟨Y,hy⟩ := probe_bound Probe.twist
  let C := max X Y
  have hc := hx.mono (le_max_left X Y)
  have hd := hy.mono (le_max_right X Y)
  refine ⟨C * R,mul_pos hc.pos (one_pos.trans_le hR),?_⟩
  intro S B H
  obtain ⟨K⟩ := exists_centered S
  have hC := mul_pos hc.pos H.pos
  obtain ⟨F,hF⟩ := h K.F hC.le
    (H.controlled hc trace_isotropic fun a p hp => by rw [K.trace a p hp,one_mul])
  obtain ⟨G,hG⟩ := h K.G hC.le
    (H.controlled hd twist_isotropic fun a p hp => by rw [K.curl a p hp,zero_mul,zero_add])
  exact ⟨⟨_,mul_nonneg hC.le (zero_le_one.trans hR),F,G,
    fun a p hp => (hF a p hp).trans (K.trace a p hp),
    fun a p hp => (hG a p hp).trans (K.curl a p hp)⟩,mul_right_comm _ _ _⟩

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
