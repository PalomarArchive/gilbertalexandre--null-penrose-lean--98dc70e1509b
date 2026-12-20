module

public import NullPenrose.ShearedComplete.RNFlatprice
public import NullPenrose.ShearedComplete.Rigidity

/-!
# Strict optical rigidity for the charged comparison on a single generator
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


open NullPenrose.ShearedComplete (eq_zero_of_plus_minus)

namespace Beam

variable (N : Beam) {s : ℝ}

def Domain : Set ℝ := Ioi 0 ∩ N.X.cutsᶜ

lemma domain_open : IsOpen N.Domain := isOpen_Ioi.inter N.X.finite.isClosed.isOpen_compl

lemma domain_ae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), s ∈ N.Domain := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_off_finite N.X.finite] with s hs hn using ⟨hs,hn⟩

lemma domain_zero {f : ℝ → ℂ} (hc : ContinuousOn f N.Domain)
    (hz : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), f s = 0)
    (hs : 0 < s) (hn : s ∉ N.X.cuts) : f s = 0 := by
  have he : f =ᵐ[MeasureTheory.volume.restrict N.Domain] (fun _ => 0) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hz
  exact Measure.eqOn_open_of_ae_eq he N.domain_open hc continuousOn_const ⟨hs,hn⟩

lemma v_vanish (ho : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), N.optical s = 0)
    (hs : 0 < s) (hn : s ∉ N.X.cuts) : N.v s = 0 := by
  refine N.domain_zero (N.v_cont.mono (fun _ h => h.1.le)) ?_ hs hn
  filter_upwards [ho,ae_restrict_mem measurableSet_Ioi] with t ht h
  have hπ : Complex.normSq (N.π₀ t) ≤ 0 :=
    nonpos_of_mul_nonpos_right ((N.optical_lower h).trans_eq ht)
      (mul_pos (N.Θ_pos h) (N.ρ_pos h.le))
  have he := Complex.normSq_eq_zero.mp (hπ.antisymm (Complex.normSq_nonneg _))
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (N.G_pos h.le).ne')

lemma PC_vanish (ho : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), N.optical s = 0)
    (hs : 0 < s) (hn : s ∉ N.X.cuts) : N.PC s = 0 := by
  have hh : HasDerivAt N.h₀ 0 s := by
    refine (hasDerivAt_const s (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [N.domain_open.mem_nhds (show s ∈ N.Domain from ⟨hs,hn⟩)] with t ht
    rw [← N.v_eq ht.1.le,N.v_vanish ho ht.1 ht.2,mul_zero]
  exact (mul_eq_zero.mp ((N.h₀_diff hs hn).unique hh)).resolve_left
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (N.weight_pos hs).ne'))


lemma Z_vanish (ho : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), N.optical s = 0)
    (hd : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), N.dir s = 0)
    (hs : 0 < s) (hn : s ∉ N.X.cuts) : N.Z s = 0 := by
  have hc : ContinuousOn N.Z N.Domain := by
    intro t ht
    obtain ⟨_,_,_,hz,_⟩ := N.slots ht.1 ht.2
    exact hz.continuousAt.continuousWithinAt
  refine N.domain_zero hc ?_ hs hn
  filter_upwards [hd,N.domain_ae] with t ht h
  have he := Complex.normSq_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left
    (N.inverseWeight_pos h.1).ne')
  rw [m₁,v₁,dh,N.PC_vanish ho h.1 h.2,N.v_vanish ho h.1 h.2,mul_zero,mul_zero,
    mul_zero,sub_self,zero_div,mul_zero,zero_add,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (N.weight_pos h.1).ne')

def ZeroFlux : Prop := ∀ s, 0 < s → s ∉ N.X.cuts → N.Φ s = 0

lemma zeroFlux (hζ : N.ζ = 0)
    (ho : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), N.optical s = 0)
    (hd : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0), N.dir s = 0) :
    N.ZeroFlux := by
  intro s hs hn
  have hp := N.PC_vanish ho hs hn
  rw [PC,hζ,zero_div,sub_zero] at hp
  exact eq_zero_of_plus_minus hp (N.Z_vanish ho hd hs hn)

/-- Only the finite observation has an exactly affine end. A general
complete ray can have a nonzero impact field in the equality case. -/
def Appended : Prop := ∃ Y : ShearRay, N.X = D3Ray.appended Y

lemma M_tail (ha : N.Appended) (hs : N.T ≤ s) :
    N.M s = (s+N.u) • (1:M2) := by
  obtain ⟨Y,he⟩ := ha
  rw [M,u,he]
  rw [T,he] at hs
  change E Y s = (s+Y.u) • (1:M2)
  rw [E,Y.hαtail s hs,Y.hβtail s hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma intercept_iso (ha : N.Appended) : N.X.intercept = N.u • (1:M2) := by
  obtain ⟨Y,he⟩ := ha
  rw [u,he]
  change ofPM (Y.u : ℂ) 0 = Y.u • (1:M2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma outside (ha : N.Appended) (hs : N.T < s) : s ∉ N.X.cuts := by
  obtain ⟨Y,he⟩ := ha
  rw [T,he] at hs
  rw [he]
  exact hs.ne'

lemma zero_tide (ha : N.Appended) (hz : N.ZeroFlux) (hs : N.T < s) : N.Λ s = 0 := by
  have ht := N.T_pos.trans hs
  have hd : HasDerivAt N.X.α₁ 0 s ∧ HasDerivAt N.X.β₁ 0 s := by
    obtain ⟨Y,he⟩ := ha
    rw [T,he] at hs
    rw [he]
    exact ⟨Y.hasDerivAt_α₁_tail hs,Y.hasDerivAt_β₁_tail hs⟩
  have hΦ := N.Φ_diff ht (N.outside ha hs) hd.1 hd.2 0 0
  have hh : HasDerivAt (fun t => N.Φ t 0 0) 0 s := by
    refine (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t h
    rw [hz _ (N.T_pos.trans h) (N.outside ha h)]
    rfl
  have he := hΦ.unique hh
  change N.G s * (ofPM 0 0 0 0 + -N.Λ s * N.M s 0 0) = 0 at he
  have hg := (N.G_pos ht.le).ne'
  have hu := (add_pos ht N.X.u_pos : 0 < s+N.u).ne'
  simp [ofPM,N.M_tail ha hs.le,hg,hu] at he
  exact he


lemma zero_impact (ha : N.Appended) (hz : N.ZeroFlux) : N.d = 0 := by
  have hm : 0 < 3 * mass2 N.θ N.a := mul_pos (by norm_num) (mass_pos _ N.h.ha)
  obtain ⟨s,hr,hs⟩ := ((N.h.tendsto_R.eventually (eventually_gt_atTop
    (8*charge N.θ N.a^2/(3*mass2 N.θ N.a)))).and (eventually_gt_atTop N.T)).exists
  have hh := (div_lt_iff₀ hm).mp hr
  have ht : 0 < tidal N.θ N.a (R N.θ N.a N.y s) := by
    unfold tidal
    have hp := N.h.pos (N.T_pos.trans hs).le
    unfold y
    field_simp
    linarith
  have hy : N.y = 0 := (mul_eq_zero.mp (N.zero_tide ha hz hs)).resolve_right ht.ne'
  exact sq_eq_zero_iff.mp hy

lemma zero_at_far (hz : N.ZeroFlux) : N.Φfar = 0 := by
  ext i j
  refine tendsto_nhds_unique (N.Φ_tends i j) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop N.T,N.X.past] with s hs hn
  rw [hz s (N.T_pos.trans hs) hn]

lemma c_zero_impact (hd : N.d = 0) : N.c = N.a := by
  simp [Beam.c,y,hd,RN.c,delay]

lemma constant_C (hd : N.d = 0) (s : ℝ) : N.Cm s = N.Cfar := by
  have hh : ∀ i, N.srcB i = fun _ => 0 := by
    intro i
    funext t
    simp [srcB,Λ,lamY,y,hd,Ξ,insertRow,C,C₀]
  ext i j
  fin_cases i <;> simp [Cm,Cfar,Cx,Cy,Cylim,Tm,IB,TB,hh,div_eq_mul_inv,mul_comm]

lemma G₁_zero_impact (hd : N.d = 0) (s : ℝ) : N.G₁ s = 1 := by
  simp [G₁,g'Y,y,hd]


lemma segment_eq {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) :
    f b = f a := by
  rcases h.eq_or_lt with rfl|ht
  · rfl
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht hc hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr ht).ne')

lemma G_zero_impact (hd : N.d = 0) (hs : 0 ≤ s) : N.G s = s + N.a := by
  have he : N.G s - s = N.G 0 - 0 :=
    segment_eq (f := fun t => N.G t-t) hs ((N.G_cont.mono Icc_subset_Ici_self).sub
      continuousOn_id) (fun t ht => ((N.G_diff ht.1.le).sub (hasDerivAt_id' t)).congr_deriv
        (by rw [N.G₁_zero_impact hd,sub_self]))
  rw [show N.G 0 = N.a from N.h.g_initial] at he
  linarith

lemma linear_eq (ha : N.Appended) (hz : N.ZeroFlux) (hs : 0 < s) (hn : s ∉ N.X.cuts) (i j : Fin 2) :
    N.G s * N.Dm s i j - N.M s i j = (N.a-N.u) * (1:M2) i j := by
  have hd := N.zero_impact ha hz
  have he := congrArg (fun x : M2 => x i j) (hz s hs hn)
  have hf := congrArg (fun x : M2 => x i j) (N.zero_at_far hz)
  simp only [Φ,Φfar,N.intercept_iso ha,N.constant_C hd,N.G₁_zero_impact hd,N.c_zero_impact hd,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul,
    one_mul] at he hf
  linarith

lemma affine (ha : N.Appended) (hz : N.ZeroFlux) (hs : 0 ≤ s) : N.M s = (s+N.u) • (1:M2) := by
  rcases le_total N.T s with h|h
  · exact N.M_tail ha h
  have hd := N.zero_impact ha hz
  ext i j
  let m := (1:M2) i j
  let f (t : ℝ) := (N.M t i j - (t+N.u)*m) / N.G t
  have hc : ContinuousOn f (Ici 0) :=
    ((N.M_cont i j).sub ((continuousOn_id.add continuousOn_const).mul
      continuousOn_const)).div N.G_cont (fun _ ht => (N.G_pos ht).ne')
  have hh : f N.T = f s := by
    refine segment_eq h (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))) ?_
    intro t ht
    have ht₀ := hs.trans_lt ht.1
    have hg := N.G_pos ht₀.le
    refine (((N.M_diff ht₀ (N.X.before ht.2) i j).sub (((hasDerivAt_id' t).add_const N.u).mul_const m)).div
      (N.G_diff ht₀.le) hg.ne').congr_deriv ?_
    rw [N.G₁_zero_impact hd,div_eq_zero_iff]
    left
    simp only [Pi.sub_apply]
    have h₁ := N.linear_eq ha hz ht₀ (N.X.before ht.2) i j
    have h₂ := N.G_zero_impact hd ht₀.le
    unfold m
    linear_combination h₁ - (1:M2) i j * h₂
  have ht : f N.T = 0 := by simp [f,N.M_tail ha le_rfl,m]
  have he := (div_eq_zero_iff.mp (hh.symm.trans ht)).resolve_right (N.G_pos hs).ne'
  exact sub_eq_zero.mp he


lemma affine_radius (ha : N.Appended) (hz : N.ZeroFlux) (hs : 0 ≤ s) : N.X.r s = s + N.u := by
  have hp : 0 < N.u := N.X.u_pos
  have hr : N.X.r s ^ 2 = (s+N.u)^2 := by
    rw [N.X.r_sq hs,show N.X.ρ s = N.ρ s from rfl,← N.M_det,N.affine ha hz hs]
    simp
  exact (sq_eq_sq₀ (N.X.r_pos hs).le (add_nonneg hs hp.le)).mp hr

lemma intercept_of_flat_H (ha : N.Appended) (hz : N.ZeroFlux) (hζ : N.ζ = 0) (hh : N.H = 0) :
    N.u = N.a := by
  have ht : Tendsto N.PC atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop N.T] with t h
    rw [PC,hz _ (N.T_pos.trans h) (N.outside ha h),hζ,zero_div,sub_zero]
    apply Complex.ext <;> simp [Matrix2x2.plus]
  have he := congrArg Complex.re (tendsto_nhds_unique N.PC_tends ht)
  simp [PCfar,N.c_zero_impact (N.zero_impact ha hz),hh,Matrix2x2.plus] at he
  linarith

lemma target_zero (hd : N.d = 0) (s : ℝ) : N.target s = 0 := by
  have hu : N.Uvec s = 0 := by
    rw [N.Uvec_eq,Y,hd,zero_smul,P_eq,mulVec_zero,smul_zero]
  simp [target,Vvec,hu,Xvec,hd]

end Beam


lemma Carrier.W_zero {N : Beam} (G : Carrier N) (ha : N.Appended) (hz : N.ZeroFlux)
    {s : ℝ} (hs : 0 < s) (hsq : G.square s = 0) : G.W s = 0 := by
  have hp : 0 < s+N.u := (N.affine_radius ha hz hs.le) ▸ N.X.r_pos hs.le
  rw [Carrier.square,N.target_zero (N.zero_impact ha hz),smul_zero,sub_zero,
    N.affine ha hz hs.le,Optics.P_scale] at hsq
  have he := (div_eq_zero_iff.mp hsq).resolve_right (N.ρ_pos hs.le).ne'
  simp [sq,P] at he
  have h₀ : (s+N.u)*G.W s 0 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((s+N.u)*G.W s 1)])
  have h₁ : (s+N.u)*G.W s 1 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((s+N.u)*G.W s 0)])
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp h₀).resolve_left hp.ne'
  · exact (mul_eq_zero.mp h₁).resolve_left hp.ne'

namespace Test

variable {θ : Voltage} (Z : Test θ) (S : Physical) (A : Current)
  {τ : ℝ} (hτ : 0 ≤ τ) (ω : Angle) {s : ℝ}

lemma beam_appended : (Z.beam S A hτ ω).Appended :=
  ⟨Turn.ray (Z.angle ω) (motion S τ hτ ω).X,rfl⟩

lemma gap_slots {Q : ℝ} (hl : A.Laws S τ Z Q) (hg : Z.gap S A hτ ω = 0) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioi 0),
      (Z.beam S A hτ ω).optical s = 0 ∧ (Z.beam S A hτ ω).dir s = 0 ∧
      (Z.carrier S A hτ ω).square s = 0 ∧ Z.excess S A hτ ω s = 0 := by
  have hm : 0 ≤ᵐ[MeasureTheory.volume.restrict (Ioi 0)] Z.remainder S A hτ ω := by
    filter_upwards [(Z.beam S A hτ ω).domain_ae] with t ht
    exact Z.remainder_nonneg S A hτ ω hl ht.1 ht.2
  have hi := (Z.radial S A hτ ω hl).1
  have he : (∫ s in Ioi (0:ℝ), Z.remainder S A hτ ω s) = 0 := by
    unfold gap at hg
    exact le_antisymm (by linarith only [hg,(Z.beam S A hτ ω).loss_nonneg])
      (integral_nonneg_of_ae hm)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hm hi).mp he,
    (Z.beam S A hτ ω).domain_ae] with t ht hh
  have ho := (Z.beam S A hτ ω).optical_nonneg hh.1
  have hd := (Z.beam S A hτ ω).dir_nonneg hh.1
  have hw := (Z.carrier S A hτ ω).square_nonneg hh.1
  have hc : 0 ≤ Z.excess S A hτ ω t :=
    hl.cone ω _ hh.1 (Z.beam_ne S A hτ ω hh.1 hh.2) _ _
  simp only [remainder,Pi.zero_apply] at ht
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma gap_zero_flux {Q : ℝ} (hl : A.Laws S τ Z Q) (hg : Z.gap S A hτ ω = 0)
    (hz : (Z.beam S A hτ ω).ζ = 0) : (Z.beam S A hτ ω).ZeroFlux := by
  have he := Z.gap_slots S A hτ ω hl hg
  exact (Z.beam S A hτ ω).zeroFlux hz (he.mono (fun _ h => h.1))
    (he.mono (fun _ h => h.2.1))

end Test

end RN


end

end NullPenrose.ShearedFit
