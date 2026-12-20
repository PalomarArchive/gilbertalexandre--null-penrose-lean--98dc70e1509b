module

public import NullPenrose.Uniformization.BondiScaledFunctions
public import NullPenrose.Uniformization.BondiAffineLapse
public import NullPenrose.Uniformization.BondiCompactEnergy

/-!
# Uniform bounds on luminosity spheres

A local angular bound, uniform in radius, controls the supremum norm
over the entire sphere by compactness. The same estimate for the first
ambient derivative controls all three rotation derivatives, hence the
usual rotational Sobolev norm at every admissible exponent.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n k : ℕ} {F : Base3 → Y} {f : ℝ → Y}

/-- Compactify the angular variable while keeping the bound and the
radial threshold as independent coordinates of the product filter. -/
lemma Uniform.sky (h : Uniform n F) :
    ∃ C ≥ 0, ∀ᶠ r in atTop, ∀ x : Sph, ‖r^n • F (r,pt x)‖ ≤ C := by
  have hu : ∀ᶠ z in (atTop : Filter (ℝ × ℝ)) ×ˢ 𝓝ˢ (range pt),
      ‖z.1.2 ^ n • F (z.1.2,z.2)‖ ≤ z.1.1 := by
    apply (isCompact_range continuous_pt).mem_prod_nhdsSet_of_forall
    intro x _
    obtain ⟨U,hU,C,_,R,hR,hb⟩ := h x
    exact eventually_prod_iff.mpr ⟨_,eventually_ge_atTop (C,R),fun y => y ∈ U,hU,by
      rintro ⟨c,r⟩ ⟨hc,hr⟩ y hy
      have hp : 0 < r := lt_of_lt_of_le zero_lt_one (hR.trans hr)
      have hi := hb y hy r hr
      rw [Real.rpow_neg hp.le,Real.rpow_natCast,← div_eq_mul_inv] at hi
      change ‖r^n • F (r,y)‖ ≤ c
      rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
      exact ((le_div_iff₀ (by positivity)).mp hi).trans hc⟩
  obtain ⟨⟨c,r⟩,hv⟩ := eventually_atTop.1 (hu.curry.mono fun _ hh => hh.self_of_nhdsSet)
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  filter_upwards [eventually_ge_atTop r] with t ht
  exact fun x => hv (max c 0,t) ⟨le_max_left _ _,ht⟩ (pt x) (mem_range_self _)

lemma Uniform.map_power (h : Uniform n F) {G : ℝ → C(Sph,Y)}
    (he : ∀ r x, G r x = F (r,pt x)) : Power n G := by
  obtain ⟨C,hC,hb⟩ := h.sky
  refine IsBigO.of_bound C ?_
  filter_upwards [hb] with r hr
  rw [norm_one,mul_one]
  refine (ContinuousMap.norm_le _ hC).mpr fun x => ?_
  simpa only [ContinuousMap.smul_apply,he] using hr x

lemma Power.linear (h : Power n f) (L : Y →L[ℝ] Z) : Power n (fun r => L (f r)) := by
  refine ((L.isBigO_comp _ _).trans h).congr (fun r => ?_) (fun _ => rfl)
  exact map_smul L _ _

lemma Power.norm (h : Power n f) : Power n (fun r => ‖f r‖) := by
  refine (IsBigO.norm_left h).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]

lemma Power.sum {ι : Type*} {g : ι → ℝ → Y} (s : Finset ι)
    (h : ∀ i, Power n (g i)) : Power n (fun r => ∑ i ∈ s, g i r) := by
  refine (IsBigO.sum (s := s) (A := fun i r => r^n • g i r) (fun i _ => h i)).congr
    (fun r => ?_) (fun _ => rfl)
  simp only [Finset.sum_apply, Finset.smul_sum]

lemma Power.tends (h : Power 1 f) : Tendsto f atTop (𝓝 0) := by
  have hi := ((isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero (𝕜 := ℝ))).smul_isBigO h
  refine (isLittleO_one_iff ℝ).mp (hi.congr' ?_ (Eventually.of_forall fun _ => one_smul _ _))
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [pow_one,inv_smul_smul₀ hr.ne']

section
open Sobolev Calderon
variable {L : Base3 → ℝ}

lemma ScaledOrder.rotation (h : ScaledOrder n (k+1) L) (i : Fin 3) :
    ScaledOrder n k (fun z => fderiv ℝ L z (0,Calderon.axis i z.2)) :=
  h.ambient.clm (ScaledOrder.fixed (contDiff_const.prodMk (Calderon.axis i).contDiff))

lemma ScaledOrder.size (h : ScaledOrder n (k+1) L)
    (hs : ContDiff ℝ ∞ L) (p : Ex) : Power n (Sobolev.size p hs) := by
  have hf : Power n (fun r => (Sobolev.Smooth.atRadius hs r).sf) :=
    h.value.map_power fun _ _ => rfl
  have hg : Power n (fun r => Sobolev.gradient p (Sobolev.Smooth.atRadius hs r).c1) := by
    apply isBigO_pi.mpr
    intro i
    have hd : Power n (fun r => Sobolev.angular (Sobolev.Smooth.atRadius hs r).c1 i) :=
      (h.rotation i).value.map_power fun r x => slice_rotation hs r (pt x) i
    exact hd.linear (includeC p)
  refine (IsBigO.add (hf.linear (includeC p)).norm hg.norm).congr
    (fun _ => ?_) (fun _ => rfl)
  rw [Sobolev.size, smul_add]

end

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
