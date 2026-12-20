module

public import NullPenrose.ShearedComplete.D3Comparison

/-!
# Vanishing comparison Jacobi operator, including the jump measure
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


namespace Beam

variable (N : Beam) {s : ℝ}

/-- The derivative has a continuous representative across the interfaces and
solves the comparison Jacobi equation elsewhere. Values assigned to the
derivative at individual cuts do not affect this condition. -/
def MatchedJacobi : Prop :=
  (∃ B : ℝ → M2, (∀ i j, ContinuousOn (fun t => B t i j) (Ici 0)) ∧
    ∀ s, 0 < s → s ∉ N.X.cuts → N.Dm s = B s) ∧
  ∀ s, 0 < s → s ∉ N.X.cuts → ∀ i j,
    HasDerivAt (fun t => N.Dm t i j)
      (-(forcing (N.M s) (N.Λ s) (N.C s) (N.t s) i j)) s

lemma Φ_component (hs : 0 < s) (hn : s ∉ N.X.cuts) (i j : Fin 2)
    {v : ℝ} (hd : HasDerivAt (fun t => N.Dm t i j) v s) :
    HasDerivAt (fun t => N.Φ t i j)
      (N.G s * (v + forcing (N.M s) (N.Λ s) (N.C s) (N.t s) i j)) s := by
  obtain ⟨a,b,ha,hb,-⟩ := N.X.second_off hs hn
  have he := hd.unique (NonzeroImpactRay.hasDerivAt_ofPM ha hb i j)
  rw [he]
  exact N.Φ_diff hs hn ha hb i j


lemma matched_of_zeroFlux (hz : N.ZeroFlux) : N.MatchedJacobi := by
  constructor
  · refine ⟨fun t => (1/N.G t) • (N.G₁ t • N.M t - N.Cm t),?_,?_⟩
    · intro i j
      exact (continuousOn_const.div N.G_cont (fun _ ht => (N.G_pos ht).ne')).mul
        ((N.G₁_cont.mul (N.M_cont i j)).sub (N.Cm_cont i j))
    · intro s hs hn
      ext i j
      have he := congrArg (fun A : M2 => A i j) (hz s hs hn)
      simp only [Φ,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
        Matrix.zero_apply,smul_eq_mul] at he ⊢
      field_simp [(N.G_pos hs.le).ne']
      linarith
  · intro s hs hn i j
    obtain ⟨a,b,ha,hb,-⟩ := N.X.second_off hs hn
    have hd : HasDerivAt (fun t => N.Dm t i j) (ofPM a b i j) s :=
      NonzeroImpactRay.hasDerivAt_ofPM ha hb i j
    have hΦ : HasDerivAt (fun t => N.Φ t i j) 0 s := by
      refine (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [N.domain_open.mem_nhds (show s ∈ N.Domain from ⟨hs,hn⟩)] with t ht
      rw [hz t ht.1 ht.2]
      rfl
    have he := (N.Φ_component hs hn i j hd).unique hΦ
    exact hd.congr_deriv (eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp he).resolve_left (N.G_pos hs.le).ne'))


lemma constant_of_matched (he : N.MatchedJacobi) (i j : Fin 2) :
    ∃ c : ℝ, ∀ t, 0 < t → t ∉ N.X.cuts → N.Φ t i j = c := by
  obtain ⟨⟨B,hB,hb⟩,hd⟩ := he
  let f (t : ℝ) := N.G t * B t i j - N.G₁ t * N.M t i j + N.Cm t i j
  have hc : ContinuousOn f (Ici 0) :=
    ((N.G_cont.mul (hB i j)).sub (N.G₁_cont.mul (N.M_cont i j))).add (N.Cm_cont i j)
  have hf (t : ℝ) (ht : 0 < t) (hn : t ∉ N.X.cuts) : f t = N.Φ t i j := by
    simp only [f,← hb t ht hn,Φ,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
  refine ⟨f 0,fun t ht hn => ?_⟩
  rw [← hf t ht hn]
  apply finite_constant N.X.finite ht.le (hc.mono Icc_subset_Ici_self)
  intro r hr hx
  have hp := N.Φ_component hr.1 hx i j (hd r hr.1 hx i j)
  rw [neg_add_cancel,mul_zero] at hp
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [N.domain_open.mem_nhds (show r ∈ N.Domain from ⟨hr.1,hx⟩)]
    with u hu using hf u hu.1 hu.2


lemma B_of_constant (i j : Fin 2) (c : ℝ)
    (he : ∀ s, 0 < s → s ∉ N.X.cuts → N.Φ s i j = c)
    (hs : 0 ≤ s) : N.B s i j = N.l s * c := by
  have hc := ((N.B_cont i j).sub (N.l_cont.mul (continuousOn_const (c := c))))
  have hh : N.B s i j - N.l s * c = N.B 0 i j - N.l 0 * c := by
    apply finite_constant N.X.finite hs (hc.mono Icc_subset_Ici_self)
    intro t ht hn
    refine ((N.B_diff ht.1 hn i j).sub ((N.l_diff ht.1.le).mul_const c)).congr_deriv ?_
    rw [Matrix.smul_apply,smul_eq_mul,he t ht.1 hn,sub_self]
  rw [N.B_zero,Matrix.zero_apply,N.l_zero,zero_mul,sub_self] at hh
  exact sub_eq_zero.mp hh

lemma zeroFlux_of_matched (he : N.MatchedJacobi) : N.ZeroFlux := by
  intro t ht hn
  ext i j
  obtain ⟨c,hc⟩ := N.constant_of_matched he i j
  have hl : Tendsto N.l atTop (𝓝 N.L) := N.h.tendsto_l
  have hh : Tendsto (fun s => N.B s i j) atTop (𝓝 (N.L*c)) := by
    refine (hl.mul_const c).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact (N.B_of_constant i j c hc hs).symm
  rw [hc t ht hn]
  exact (mul_eq_zero.mp (tendsto_nhds_unique hh (N.B_tends i j))).resolve_left N.L_pos.ne'


theorem zeroFlux_iff : N.ZeroFlux ↔ N.MatchedJacobi :=
  ⟨N.matched_of_zeroFlux,N.zeroFlux_of_matched⟩

lemma v_of_zeroFlux (hζ : N.ζ = 0) (hz : N.ZeroFlux) (hs : 0 ≤ s) : N.v s = 0 := by
  have hb : N.B s = 0 := by
    ext i j
    rw [N.B_of_constant i j 0 (fun t ht hn => by rw [hz t ht hn];rfl) hs,mul_zero]
    rfl
  simp [v,h₀,hζ,hb,plus]
  exact Or.inl rfl

lemma losses_of_zeroFlux (hζ : N.ζ = 0) (hz : N.ZeroFlux) (hs : 0 < s)
    (hn : s ∉ N.X.cuts) :
    N.dir s = 0 ∧ N.optical s = 0 := by
  have hp : N.PC s = 0 := by simp [PC,hz s hs hn,hζ,plus]; rfl
  have hh : N.Z s = 0 := by simp [Z,hz s hs hn,minus]; rfl
  simp [dir,optical,π₀,m₁,v₁,dh,hp,hh,N.v_of_zeroFlux hζ hz hs.le]

end Beam

end RN


end

end NullPenrose.ShearedFit
