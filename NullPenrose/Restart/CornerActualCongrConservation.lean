module

public import NullPenrose.Restart.CornerActualCongrPair

/-!
# Conservation of the angular pairings along a null family
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Chart.TransverseFamily

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat pair)
open Matrix
open scoped Matrix.Norms.Operator

variable {g : Spacetime → Mat} {Γ V : ℝ × Plane → Spacetime}
    {t : ℝ} {x : Plane}

def variation (Γ : ℝ × Plane → Spacetime) (v p : ℝ × Plane) :=
  fderiv ℝ Γ p v

theorem variation_comm {p : ℝ × Plane} (h : ContDiffAt ℝ ∞ Γ p) (u v : ℝ × Plane) :
    variation (variation Γ u) v p = variation (variation Γ v) u p := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh (w : ℝ × Plane) :=
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p (𝕜 := ℝ))).fderiv
  unfold variation
  rw [hh,hh]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem time_diff (h : ContDiffAt ℝ ∞ Γ (t,x)) :
    HasDerivAt (fun s => Γ (s,x)) (variation Γ (1,0) (t,x)) t :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem mixed_diff (h : ContDiffAt ℝ ∞ Γ (t,x))
    (he : ∀ᶠ q in 𝓝 (t,x), ContDiffAt ℝ ∞ Γ q ∧
      HasDerivAt (fun s => Γ (s,q.2)) (V q) q.1) (w : Plane) :
    HasDerivAt (fun s => fderiv ℝ Γ (s,x) (0,w)) (fderiv ℝ V (t,x) (0,w)) t := by
  have hv : V =ᶠ[𝓝 (t,x)] variation Γ (1,0) := by
    filter_upwards [he] with q hq
    exact hq.2.unique (time_diff hq.1)
  have hm : ContDiffAt ℝ ∞ (variation Γ (0,w)) (t,x) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hd := time_diff hm
  rw [variation_comm h] at hd
  rw [hv.fderiv_eq]
  exact hd

theorem conserved {f : ℝ → ℝ} {a b s : ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) (ht : t ∈ Ioo a b) (hs : s ∈ Ioo a b) :
    f t = f s := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_ ht hs
  intro y hy
  rw [fderivWithin_of_isOpen isOpen_Ioo hy,(hd y hy).hasFDerivAt.fderiv]
  ext
  simp

theorem angular_null
    (hg : Gauge.Regular g (Γ (t,x))) (hΓ : ContDiffAt ℝ ∞ Γ (t,x))
    (hV : ContDiffAt ℝ ∞ V (t,x))
    (hn : ∀ᶠ y in 𝓝 x, pair (g (Γ (t,y))) (V (t,y)) (V (t,y)) = 0) (w : Plane) :
    pair (g (Γ (t,x))) (V (t,x))
      (fderiv ℝ V (t,x) (0,w) +
        transport g (Γ (t,x)) (fderiv ℝ Γ (t,x) (0,w)) (V (t,x))) = 0 := by
  let a (s : ℝ) := (t,x + s • w)
  have ha : a 0 = (t,x) := by simp [a]
  have hd : HasDerivAt a (0,w) 0 := by
    have hw : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
    exact (hasDerivAt_const (0:ℝ) t).prodMk hw
  have hu (F : ℝ × Plane → Spacetime) (hf : ContDiffAt ℝ ∞ F (t,x)) :
      HasDerivAt (F ∘ a) (fderiv ℝ F (t,x) (0,w)) 0 := by
    rw [← ha] at hf ⊢
    exact (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd
  have he := energy_deriv (g := g) (show Gauge.Regular g ((Γ ∘ a) 0) by
    rwa [Function.comp_apply,ha]) (hu Γ hΓ) (hu V hV)
  have hz : HasDerivAt (fun s => pair (g ((Γ ∘ a) s)) ((V ∘ a) s) ((V ∘ a) s)) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
    have hm : Tendsto (fun s => (a s).2) (𝓝 0) (𝓝 x) := by
      simpa [ha] using hd.continuousAt.snd.tendsto
    exact hm.eventually hn
  have hh := he.unique hz
  simp only [Function.comp_apply,ha] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

/-- The smooth affine equation on an open angular neighborhood. -/
structure Affine (g : Spacetime → Mat) (Γ V : ℝ × Plane → Spacetime)
    (U : Set Plane) (ε : ℝ) : Prop where
  positive : 0 < ε
  domain : IsOpen U
  metric : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U, Gauge.Regular g (Γ (t,x))
  position : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U, ContDiffAt ℝ ∞ Γ (t,x)
  speed : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U, ContDiffAt ℝ ∞ V (t,x)
  tangent : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U, HasDerivAt (fun s => Γ (s,x)) (V (t,x)) t
  geodesic : ∀ t ∈ Ioo (-ε) ε, ∀ x ∈ U, HasDerivAt (fun s => V (s,x))
    (-transport g (Γ (t,x)) (V (t,x)) (V (t,x))) t

namespace Affine

variable {U : Set Plane} {ε : ℝ} (h : Affine g Γ V U ε)
include h

theorem energy (ht : t ∈ Ioo (-ε) ε) (hx : x ∈ U) :
    pair (g (Γ (t,x))) (V (t,x)) (V (t,x)) = pair (g (Γ (0,x))) (V (0,x)) (V (0,x)) := by
  refine conserved (f := fun s => pair (g (Γ (s,x))) (V (s,x)) (V (s,x)))
    (fun s hs => ?_) ht ⟨neg_lt_zero.mpr h.positive,h.positive⟩
  have he := energy_deriv (h.metric s hs x hx) (h.tangent s hs x hx)
    (h.geodesic s hs x hx)
  rw [neg_add_cancel] at he
  simpa only [RadialChart.pair,mulVec_zero,dotProduct_zero,mul_zero] using he

theorem angular (ht : t ∈ Ioo (-ε) ε) (hx : x ∈ U)
    (hn : ∀ y ∈ U, pair (g (Γ (0,y))) (V (0,y)) (V (0,y)) = 0) (w : Plane) :
    pair (g (Γ (t,x))) (V (t,x)) (fderiv ℝ Γ (t,x) (0,w)) =
      pair (g (Γ (0,x))) (V (0,x)) (fderiv ℝ Γ (0,x) (0,w)) := by
  refine conserved (f := fun s =>
    pair (g (Γ (s,x))) (V (s,x)) (fderiv ℝ Γ (s,x) (0,w)))
    (fun s hs => ?_) ht ⟨neg_lt_zero.mpr h.positive,h.positive⟩
  have hd := mixed_diff (t := s) (x := x) (Γ := Γ) (V := V) (h.position s hs x hx) (by
    filter_upwards [(isOpen_Ioo.prod h.domain).mem_nhds
      (show (s,x) ∈ Ioo (-ε) ε ×ˢ U from ⟨hs,hx⟩)] with q hq
    exact ⟨h.position _ hq.1 _ hq.2,h.tangent _ hq.1 _ hq.2⟩) w
  have he := geodesic_pair_deriv (g := g) (t := s)
    (γ := fun u => Γ (u,x)) (W := fun u => V (u,x))
    (Z := fun u => fderiv ℝ Γ (u,x) (0,w)) (z := fderiv ℝ V (s,x) (0,w))
    (h.metric s hs x hx) (h.tangent s hs x hx)
    (h.geodesic s hs x hx) hd
  have hz := angular_null (g := g) (Γ := Γ) (V := V) (t := s) (x := x) (h.metric s hs x hx) (h.position s hs x hx)
    (h.speed s hs x hx) (by
      filter_upwards [h.domain.mem_nhds hx] with y hy
      exact (h.energy hs hy).trans (hn y hy)) w
  exact he.congr_deriv hz

end Affine

end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
