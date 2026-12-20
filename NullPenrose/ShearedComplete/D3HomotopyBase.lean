module

public import NullPenrose.ShearedComplete.D3HomotopyBounds

/-!
# The unique round starting point and its derivative

Evenness in the full continuous impact field is used only at zero
homotopy time.  The scale derivative follows from the exact values on
the line of zero fields.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set
open scoped ContDiff


open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open NullPenrose.SphereGreenOperator NullPenrose.Matrix2x2
open Function

noncomputable section

set_option maxHeartbeats 600000


variable (S : SkyInput) {a : ℝ} {b : Fld}

def center : State := (mean S.u,0)

theorem axis_admissible (ha : 0 < a) : (a,(0:Fld)) ∈ admissible uncharged := by
  intro x
  refine ⟨ha,dot_self_nonneg' _,?_⟩
  have hp : 0 < limit2 uncharged a := div_pos (sq_pos_of_pos ha) (peak_pos _)
  simpa [impact] using hp

theorem center_admissible : center S ∈ admissible uncharged :=
  axis_admissible (mean_positive S)

theorem axis_intercept (ha : 0 < a) : intercept (a,0) = ContinuousMap.const Sph a := by
  ext x
  rw [intercept,(delay uncharged).field.eq _ (axis_admissible ha)]
  simp [Window.arg,impact,c,delay_zero]

theorem axis_inv (ha : 0 < a) :
    invLength (a,0) = ContinuousMap.const Sph (1 / Lker uncharged a 0) := by
  ext x
  rw [invLength,(inverse uncharged).field.eq _ (axis_admissible ha)]
  simp [Window.arg,impact]

theorem axis_balance (ha : 0 < a) (u : ℝ) :
    balance (a,0) (ContinuousMap.const Sph u) = 0 := by
  have hp := (avg_pos (axis_admissible ha)).ne'
  rw [axis_inv ha,avg_const] at hp
  ext x
  rw [balance,offset,axis_inv ha,avg_const,avg_const,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.const_apply,ContinuousMap.const_apply,smul_eq_mul,
    div_mul_cancel₀ _ hp,sub_self]
  rfl

theorem axis_hom (ha : 0 < a) : hom S 0 (a,0) = center S := by
  have hr : realPart S 0 (a,0) = ContinuousMap.const Sph (mean S.u - a) := by
    rw [realPart,interpolant,zero_smul,zero_smul,add_zero,add_zero,axis_intercept ha]
    rfl
  have hi : imagPart S 0 (a,0) = ContinuousMap.const Sph (0:ℝ) := by
    rw [imagPart,zero_smul]
    rfl
  have hs : source S 0 (a,0) = 0 := by
    rw [source,hr,hi,axis_balance ha,axis_balance ha,smul_zero]
    rfl
  rw [hom,axis_intercept ha,avg_const,hs,map_zero,sub_self,zero_add]
  rfl

theorem center_fixed : hom S 0 (center S) = center S := axis_hom S (mean_positive S)

theorem center_unique {z : State} (hz : z ∈ admissible uncharged)
    (hf : hom S 0 z = z) : z = center S := by
  obtain ⟨K⟩ := exists_centered S
  obtain ⟨x,hx,hd,_⟩ := K.maximum le_rfl hz hf
  rw [zero_mul,mul_zero] at hd
  have hb : z.2 = 0 := by
    apply ContinuousMap.ext
    intro y
    have hh := (Real.sqrt_le_sqrt (hx y)).trans hd
    change Real.sqrt (WithLp.ofLp (z.2 y) ⬝ᵥ WithLp.ofLp (z.2 y)) ≤ 0 at hh
    rw [NullPenrose.Theorem12Fit.dot_ofLp,Real.sqrt_sq (norm_nonneg _)] at hh
    exact norm_le_zero_iff.mp hh
  have he : z = (z.1,0) := Prod.ext rfl hb
  exact hf.symm.trans ((congrArg (hom S 0) he).trans (axis_hom S (hz x).ha))

theorem reflect_impact (a : ℝ) (b : Fld) (x : Sph) :
    impact (Window.arg (a,-b) x) = impact (Window.arg (a,b) x) := by
  simp [impact,Window.arg]

theorem even_hom (h : (a,b) ∈ admissible uncharged) :
    hom S 0 (a,-b) = hom S 0 (a,b) := by
  have hr : (a,-b) ∈ admissible uncharged := by
    intro x
    change Sub uncharged a (impact (Window.arg (a,-b) x))
    rw [reflect_impact]
    exact h x
  have hc : intercept (a,-b) = intercept (a,b) := by
    ext x
    rw [intercept,intercept,(delay uncharged).field.eq _ h,(delay uncharged).field.eq _ hr,
      reflect_impact]
  have hi : invLength (a,-b) = invLength (a,b) := by
    ext x
    rw [invLength,invLength,(inverse uncharged).field.eq _ h,(inverse uncharged).field.eq _ hr,
      reflect_impact]
  simp only [hom,source,balance,offset,realPart,imagPart,zero_smul,hc,hi]

theorem hom_derivative : HasFDerivAt (hom S 0) (0 : State →L[ℝ] State) (center S) := by
  have hu := (admissible_open _).mem_nhds (center_admissible S)
  have hd : DifferentiableAt ℝ (hom S 0) (center S) :=
    (((hom_contDiff S).contDiffAt
      (show univ ×ˢ admissible uncharged ∈ 𝓝 ((0:ℝ),center S) from
        prod_mem_nhds univ_mem hu)).comp (center S) (contDiffAt_const.prodMk contDiffAt_id))
          |>.differentiableAt (by norm_num)
  have hzero (v : State) : (0:ℝ) • v = 0 := by module
  have hz (s : ℝ) : s • (0:Fld) = 0 := by module
  let L := fderiv ℝ (hom S 0) (center S)
  have hline (q : State) :
      HasDerivAt (fun s : ℝ => hom S 0 (center S + s • q)) (L q) 0 := by
    have hp : HasDerivAt (fun s : ℝ => center S + s • q) q 0 := by
      simpa only [id_eq,one_smul] using
        (((hasDerivAt_id (0:ℝ)).smul_const q).const_add (center S))
    have hl : HasFDerivAt (hom S 0) L ((fun s : ℝ => center S + s • q) 0) := by
      rw [show (fun s : ℝ => center S + s • q) 0 = center S by simp [hzero]]
      exact hd.hasFDerivAt
    exact hl.comp_hasDerivAt 0 hp
  have hscale (r : ℝ) : L (r,0) = 0 := by
    apply (hline (r,0)).unique
    refine (hasDerivAt_const (0:ℝ) (center S)).congr_of_eventuallyEq ?_
    have hc : Continuous (fun s : ℝ => mean S.u + s * r) := by fun_prop
    have hp : 0 < mean S.u + (0:ℝ)*r := by simpa using mean_positive S
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with s hs
    have he : center S + s • (r,(0:Fld)) = (mean S.u + s*r,0) := by simp [center,hz]
    rw [he]
    exact axis_hom S hs
  have hfield (B : Fld) : L (0,B) = 0 := by
    let q : State := (0,B)
    have he : L q = L (-q) := by
      apply (hline q).unique
      refine (hline (-q)).congr_of_eventuallyEq ?_
      have hp : Tendsto (fun s : ℝ => center S + s • q) (𝓝 0) (𝓝 (center S)) := by
        have he : Tendsto (fun s : ℝ => center S + s • q) (𝓝 0) (𝓝 (center S + (0:ℝ) • q)) :=
          (show Continuous (fun s : ℝ => center S + s • q) by fun_prop).continuousAt.tendsto
        rw [hzero,add_zero] at he
        exact he
      filter_upwards [hp.eventually hu] with s hs
      simp only [q,center,Prod.smul_mk,Prod.neg_mk,neg_zero,smul_neg,smul_zero,Prod.mk_add_mk,
        add_zero,zero_add] at hs ⊢
      exact (even_hom S hs).symm
    rw [map_neg] at he
    have he' : (2:ℝ) • L q = 0 := by
      have hh : (2:ℝ) • L q = L q + L q := by module
      rw [hh,← sub_neg_eq_add,← he,sub_self]
    exact (smul_eq_zero.mp he').resolve_left two_ne_zero
  have hL : L = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨r,B⟩
    have hq : ((r,B) : State) = (r,0) + (0,B) := by simp
    rw [hq,map_add,hscale,hfield,add_zero]
    rfl
  exact hL ▸ (show HasFDerivAt (hom S 0) L (center S) from hd.hasFDerivAt)

theorem center_derivative :
    HasFDerivAt (fun z => z - hom S 0 z) (ContinuousLinearMap.id ℝ State) (center S) := by
  simpa using! (hasFDerivAt_id (𝕜 := ℝ) (center S)).sub (hom_derivative S)

end

end NullPenrose.ShearedFit.RN.BanachFit
