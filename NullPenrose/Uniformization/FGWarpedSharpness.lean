module

public import NullPenrose.Uniformization.FGWarpedJunction


/-!
# Gaussian AdS sharpness and strict examples

All hypotheses of the metric last-cut theorem, including the smooth
isometric overlaps, hold in a spherical family realizing precisely the
allowed range of masses. Strict examples have positive mixed null
stress on a nonempty cross section.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


/-- A coordinate description with horizontal frame vectors is equivalent
to the arbitrary tetrad description on a Gaussian source. -/
lemma Source.conditions {S : Source} {ν : ℝ} (h : S.Hypotheses ν) :
    AffineChart.Conditions S.M ν := by
  intro s hs x hx
  have sp := S.split (s,x) hx hs
  obtain ⟨u,v,hf,hd⟩ := h.dominant (s,x) hx hs
  have ht : S.M.d (atH (s,x)) other ell ell = 0 := by
    have ha := S.affine (s,x) hx hs
    rw [Raw.inaffinity] at ha
    linarith
  have he (w : Event) (h₁ : S.M.g (atH (s,x)) ell w = 0)
      (h₂ : S.M.g (atH (s,x)) other w = 0) : horizontal w.2.2 = w := by
    have h₃ : w.1 = 0 := neg_eq_zero.mp ((sp.hn w).symm.trans h₂)
    have h₄ : w.2.1 = 0 := neg_eq_zero.mp ((sp.hl w).symm.trans h₁)
    conv_rhs => rw [Gaussian.decomp w,h₃,h₄]
    simp
  refine ⟨fun b => ⟨sp.hl b,sp.hn b⟩,ht,fun b hn hb => S.spacelike (s,x) hx hs b hb hn,
    u.2.2,v.2.2,hf.hu,hf.hv,?_⟩
  dsimp only
  rw [he u hf.lu hf.nu,he v hf.lv hf.nv]
  refine ⟨hf.uu,hf.vv,hf.uv,?_,hd⟩
  intro hz
  subst s
  obtain ⟨a,b,h₁,h₂⟩ := h.trapped _ hx
  rw [expansion_eq h₁ hf]
  exact h₂

lemma Source.componentMetric (S : Source) : AffineChart.Metric S S.angular :=
  fun s x u v => S.angular_pair (s,x) v u

namespace Warped
namespace Mass

open Static AffineChart

variable (P : Mass) (U : Solution P.γ P.β)

lemma speed : Speed P.source.angular (fun _ => 1) := by
  intro w
  have he := P.speed_eq (skyPt w)
  rw [Source.initialSpeed] at he
  simp_rw [P.source.componentMetric.radius] at he
  exact he.symm

lemma area_eq : areaRadius P.source.angular = P.a :=
  P.source.componentMetric.area.2.trans P.horizon_eq

lemma density_eq (x : Sph) (s : ℝ) (hs : 0 ≤ s) :
    P.source.density P.nu (x,s) = 2 * deriv P.m (P.a+s) / (P.a+s)^2 := by
  obtain ⟨u,v,h⟩ := P.block.exists_standard (z := (s,pt x)) P.value_pos (pt_dot_self x) hs
  have ht : (Tetrad.standard (horizontal u) (horizontal v)).Valid P.source.M
      (Source.point (x,s)) := by rw [Source.point_eq hs]; exact h
  rw [P.source.density_eq P.nu ht,Source.point_eq hs,Tetrad.einstein_standard]
  change P.block.raw.einstein P.nu _ _ _ _ _ = _
  rw [h.einstein_ln,← P.stress s hs,P.value]
  have hh := add_pos_of_pos_of_nonneg P.horizon hs
  field_simp

lemma positive_density (hm : mν P.nu P.a < P.M) :
    ∃ s > 0, ∀ x : Sph, 0 < P.source.density P.nu (x,s) := by
  have ht : Tendsto P.m atTop (𝓝 P.M) := by
    have hv := tendsto_const_nhds (x := P.Q^2 / 2) |>.div_atTop tendsto_id
    have he := hv.const_sub P.M
    rw [sub_zero] at he
    exact he.congr' (P.exterior.mono fun r hr => by rw [hr,div_div,id_eq])
  obtain ⟨r,hr,h₁⟩ := ((eventually_gt_atTop P.a).and (ht.eventually (lt_mem_nhds hm))).exists
  obtain ⟨u,hu,h₂⟩ := exists_deriv_eq_slope P.m hr P.regular.continuous.continuousOn
    (P.regular.differentiable (by simp)).differentiableOn
  rw [P.initial] at h₂
  have hd : 0 < deriv P.m u := h₂.symm ▸ div_pos (sub_pos.mpr h₁) (sub_pos.mpr hr)
  have hs := sub_pos.mpr hu.1
  refine ⟨u-P.a,hs,fun x => ?_⟩
  rw [P.density_eq x _ hs.le,add_sub_cancel]
  exact div_pos (mul_pos (by norm_num) hd) (sq_pos_of_pos (P.horizon.trans hu.1))

theorem limit {X : ℝ → Cyl → Event}
    (h : Joined (U.data P.length) P.source label 0 (P.stop U) X) :
    Limit (U.data P.length) P.source.M X ∧
      (P.M = mν P.nu P.a ↔ Radial P.source.M P.nu P.a (fun _ => 1)) := by
  obtain ⟨O,ho,ht⟩ := P.rest U
  have hd : inner ℝ (WithLp.toLp 2 O.v : Fit.E3)
      (LastCut.chargeD P.L (LastCut.aspect (U.data P.length))) =
      -‖LastCut.chargeD P.L (LastCut.aspect (U.data P.length))‖ := by
    change inner ℝ _ (LastCut.chargeD (U.data P.length).L _) = -‖LastCut.chargeD (U.data P.length).L _‖
    rw [LastCut.dipole]
    exact ho.axis
  have hv : Real.sinh O.t =
      ‖LastCut.chargeD (U.data P.length).L (LastCut.aspect (U.data P.length))‖ /
        mν P.nu (areaRadius P.source.angular) := by
    rw [LastCut.dipole,P.source.componentMetric.area.2]
    exact ho.rapidity
  have hF : ContDiff ℝ 1 label := contDiff_snd
  obtain ⟨_,_,_,_,_,_,heq,hlim⟩ := AffineChart.boundary (O := O)
    (Source.conditions P.hypotheses) P.source.componentMetric contDiff_const P.speed hd hv
    hF (label_wall ht) h
  rw [LastCut.energy,LastCut.dipole,P.energy_eq,P.dipole_zero,P.area_eq,norm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at heq
  have hν : 0 ≤ mν (U.data P.length).nu P.a := by
    have ha := P.horizon
    have hn := (U.data P.length).nu_pos
    unfold mν
    positivity
  rw [Real.sqrt_sq hν] at heq
  exact ⟨hlim,heq⟩

end Mass

open Static AffineChart

/-- For every admissible exterior mass a smooth Gaussian sheet satisfying
all component and chart conditions exists. Equality realizes the full
half-sheet rigidity. At every strictly larger mass there is a round
cross section with positive Einstein contraction in the layer. -/
theorem prescribed_charge {a L M : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hM : mν (1/L^2) a ≤ M) :
    ∃ (A : Data) (S : Source) (O : Observer) (T : ℝ → V3 → ℝ) (X : ℝ → Cyl → Event),
      A.L = L ∧ A.IsNull ∧ Conditions S.M A.nu ∧
      Metric S S.angular ∧ Speed S.angular (fun _ => 1) ∧ areaRadius S.angular = a ∧
      AtRest A a O ∧ AtWall O Mass.label ∧ Joined A S Mass.label 0 T X ∧
      Limit A S.M X ∧ A.boundaryEnergy = M ∧ A.boundaryDipole = 0 ∧
      (Radial S.M A.nu a (fun _ => 1) ↔ M = mν A.nu a) ∧
      (mν A.nu a < M → ∃ s > 0, ∀ x : Sph, 0 < S.density A.nu (x,s)) := by
  let P := Mass.layer ha hL hM
  obtain ⟨U⟩ := solution P.γ P.β
  obtain ⟨O,ho,ht⟩ := P.rest U
  obtain ⟨X,hj⟩ := P.joined U
  obtain ⟨hl,heq⟩ := P.limit U hj
  rw [P.horizon_eq] at ho
  exact ⟨U.data P.length,P.source,O,P.stop U,X,rfl,U.null P.length,
    Source.conditions P.hypotheses,P.source.componentMetric,P.speed,P.area_eq,
    ho,Mass.label_wall ht,hj,hl,P.energy_eq U,P.dipole_zero U,heq.symm,P.positive_density⟩

end Warped
end GaussianEnd

end NullPenrose.Uniformization.FG
end
