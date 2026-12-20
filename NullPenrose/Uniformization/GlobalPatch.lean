module

public import NullPenrose.Uniformization.GlobalTransition

/-!
# Producing a conformally round cap

Interpolate the given metric with the round metric near the north
pole. Uniformize the auxiliary metric, then choose a preimage of the
south pole as the pole for the second application. In those labels
the original metric is conformally round on an open cap.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open CK.Chart (point point_unit)

def cutoffWeight (x : V3) := Real.smoothTransition (1/2 - 2*x 2)

def patched (q : V3 → End3) (x : V3) : End3 :=
  cutoffWeight x • q x + (1-cutoffWeight x) • ContinuousLinearMap.id ℝ V3

lemma weight_smooth {k : ℕ} : ContDiff ℝ k cutoffWeight :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma patched_smooth {k : ℕ} {q : V3 → End3} (hq : ContDiff ℝ k q) :
    ContDiff ℝ k (patched q) :=
  (weight_smooth.smul hq).add ((contDiff_const.sub weight_smooth).smul contDiff_const)

lemma patched_dot (q : V3 → End3) (x u v : V3) :
    patched q x u ⬝ᵥ v =
      cutoffWeight x * (q x u ⬝ᵥ v) + (1-cutoffWeight x) * (u ⬝ᵥ v) := by
  rw [patched,add_apply,smul_apply,smul_apply,add_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_eq_mul,smul_eq_mul,ContinuousLinearMap.id_apply]


variable {q : V3 → End3}

lemma Riemannian.patch (h : Riemannian q) : Riemannian (patched q) := by
  constructor
  · intro x hx u v hu hv
    rw [patched_dot,patched_dot,h.symm _ hx _ _ hu hv,dotProduct_comm u v]
  intro x hx u hu hn
  rw [patched_dot]
  have hp := h.positive _ hx _ hu hn
  have hv : 0 < u ⬝ᵥ u := lt_of_not_ge (fun he => hn (eq_zero_of_dot_self_le he))
  have hw : 0 ≤ cutoffWeight x := Real.smoothTransition.nonneg _
  have ht : cutoffWeight x ≤ 1 := Real.smoothTransition.le_one _
  rcases lt_or_eq_of_le hw with h₀|h₀
  · exact add_pos_of_pos_of_nonneg (mul_pos h₀ hp)
      (mul_nonneg (sub_nonneg.mpr ht) hv.le)
  rw [← h₀]
  simpa using hv

lemma patched_cap (q : V3 → End3) : RoundCap (patched q) := by
  have hn : 1/4 < pt north 2 := by rw [show pt north = ![0,0,1] from north_coe]; norm_num
  have he : ∀ᶠ x : V3 in 𝓝 (pt north), 1/4 < x 2 :=
    (continuous_apply 2).continuousAt.eventually (lt_mem_nhds hn)
  filter_upwards [he] with x hx
  intro _
  have hw : cutoffWeight x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨1,by norm_num,fun u v _ _ => ?_⟩
  rw [patched_dot,hw]
  ring

lemma patched_south (q : V3 → End3) : patched q =ᶠ[𝓝 (point 0)] q := by
  have hs : point 0 2 < -1/4 := by norm_num [point,Chart.den]
  have he : ∀ᶠ x : V3 in 𝓝 (point 0), x 2 < -1/4 :=
    (continuous_apply 2).continuousAt.eventually (gt_mem_nhds hs)
  filter_upwards [he] with x hx
  have hw : cutoffWeight x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [patched,hw,one_smul,sub_self,zero_smul,add_zero]

lemma anchor {φ : V3 → V3} (hb : BijOn φ S2 S2) :
    ∃ T : SkyRot, φ (T.R (pt north)) = point 0 := by
  obtain ⟨x,hx,he⟩ := hb.surjOn (show point 0 ∈ S2 from point_unit _)
  let y : Sph := ⟨CK.lift x,mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hx)⟩
  obtain ⟨T,hT⟩ := exists_skyRot y
  exact ⟨T,by rw [← pt_map,hT]; exact he⟩

theorem prepare {k : ℕ} (hk : 1 ≤ k) (h : Riemannian q) (hq : ContDiff ℝ (k+3 : ℕ) q) :
    ∃ φ : V3 → V3, ContDiff ℝ (k+2 : ℕ) φ ∧ BijOn φ S2 S2 ∧
      Riemannian (back φ q) ∧ RoundCap (back φ q) := by
  obtain ⟨ψ,hψ,hb,hi⟩ := uniformize_cap hk h.patch (patched_smooth hq) (patched_cap q)
  obtain ⟨T,hT⟩ := anchor hb
  let φ := ψ ∘ T.R
  have hs : ContDiff ℝ (k+2 : ℕ) φ := hψ.comp T.R.contDiff
  have h₁ : 1 ≤ ((k+2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (show 1 ≤ k+2 by omega)
  have hm : BijOn φ S2 S2 := hb.comp (rotation_bij T)
  have he (x : V3) (hx : x ⬝ᵥ x = 1) : IsothermalAt (patched q) φ x :=
    rotated T x (hi _ ((T.hdot x x).trans hx)) (hψ.of_le h₁)
  refine ⟨φ,hs,hm,back_riemannian (hs.of_le h₁) hm.mapsTo he h,?_⟩
  have ht : Tendsto φ (𝓝 (pt north)) (𝓝 (point 0)) := hT ▸ hs.continuous.tendsto _
  filter_upwards [ht.eventually (patched_south q)] with x hx
  intro hu
  rw [back_iff]
  obtain ⟨c,hc,hh⟩ := he x hu
  exact ⟨c,hc,fun u v ha hb => by rw [← hx]; exact hh _ _ ha hb⟩

end

end NullPenrose.Uniformization.Global
