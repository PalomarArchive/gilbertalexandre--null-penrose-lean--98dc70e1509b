module

public import NullPenrose.Restart.CornerActualCongrConservation
public import NullPenrose.Restart.CornerActualCongrFlow

/-!
# A smooth transverse congruence of null geodesics near a compact cut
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

variable {g : Spacetime → Mat} {D : Set Spacetime} {X N : Plane → Spacetime}
    {Ω K : Set Plane}

def spray (g : Spacetime → Mat) (q : Spacetime × Spacetime) : Spacetime × Spacetime :=
  (q.2,-transport g q.1 q.2 q.2)

theorem spray_smooth {p v : Spacetime} (hg : Gauge.SmoothAt g p) (hu : IsUnit (g p)) :
    ContDiffAt ℝ ∞ (spray g) (p,v) := by
  refine contDiffAt_snd.prodMk (ContDiffAt.neg (contDiffAt_pi.mpr fun k => ?_))
  simp only [transport_apply]
  have h (j : Index) : ContDiffAt ℝ ∞ (fun q : Spacetime × Spacetime => q.2 j) (p,v) :=
    by fun_prop
  exact ContDiffAt.sum fun i _ => (h i).mul (ContDiffAt.sum fun j _ =>
    ((Gauge.gamma_smooth hg (Gauge.inv_smooth hg hu) k i j).comp (p,v)
      (g := Gauge.Γ g k i j) (f := Prod.fst) contDiffAt_fst).mul (h j))

theorem initial_deriv {Γ : ℝ × Plane → Spacetime} {x : Plane}
    (h : ContDiffAt ℝ ∞ Γ (0,x)) (he : ∀ y, Γ (0,y) = X y) (w : Plane) :
    fderiv ℝ Γ (0,x) (0,w) = fderiv ℝ X x w := by
  have hd : HasFDerivAt (fun y => ((0:ℝ),y))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) x :=
    (hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id x)
  have hi := (h.differentiableAt (by simp)).hasFDerivAt.comp x hd
  rw [show Γ ∘ (fun y => ((0:ℝ),y)) = X from funext he] at hi
  rw [hi.fderiv]
  rfl

/-- Smooth existence for initial points and null directions on an open
angular patch. The affine interval is uniform over the given compact
part of the cut, and no embeddedness hypothesis is required. -/
theorem exists_family (hD : IsOpen D) (hg : ∀ p ∈ D, Gauge.SmoothAt g p)
    (hs : ∀ p ∈ D, (g p)ᵀ = g p) (hu : ∀ p ∈ D, IsUnit (g p))
    (hΩ : IsOpen Ω) (hX : ∀ x ∈ Ω, ContDiffAt ℝ ∞ X x)
    (hN : ∀ x ∈ Ω, ContDiffAt ℝ ∞ N x) (hi : ∀ x ∈ Ω, X x ∈ D)
    (hn : ∀ x ∈ Ω, pair (g (X x)) (N x) (N x) = 0)
    (hk : IsCompact K) (hK : K ⊆ Ω) :
    ∃ Γ V : ℝ × Plane → Spacetime, ∃ ε : ℝ, 0 < ε ∧ Family g D X N K Γ V ε := by
  have hr (p : Spacetime) (hp : p ∈ D) : Gauge.Regular g p :=
    Gauge.regular_at (hg p hp) (by
      filter_upwards [hD.mem_nhds hp] with q hq
      exact hs q hq) (hu p hp)
  obtain ⟨A,U,ε,hU,hku,hΩu,hε,h0,h⟩ :=
    short_flow (f := spray g) (D := D ×ˢ univ) (X := fun x => (X x,N x))
      (hD.prod isOpen_univ) (fun _ hp => spray_smooth (hg _ hp.1) (hu _ hp.1))
      hΩ (fun x hx => (hX x hx).prodMk (hN x hx))
      (fun x hx => ⟨hi x hx,mem_univ _⟩) hk hK
  let Γ := fun q => (A q).1
  let V := fun q => (A q).2
  have hΓ (x : Plane) : Γ (0,x) = X x := congrArg Prod.fst (h0 x)
  have hV (x : Plane) : V (0,x) = N x := congrArg Prod.snd (h0 x)
  have hm (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (x : Plane) (hx : x ∈ U) : Γ (t,x) ∈ D :=
    (h t ht x hx).1.1
  have a : Affine g Γ V U ε := {
    positive := hε
    domain := hU
    metric := fun t ht x hx => hr _ (hm t ht x hx)
    position := fun t ht x hx => (h t ht x hx).2.1.fst
    speed := fun t ht x hx => (h t ht x hx).2.1.snd
    tangent := fun t ht x hx => (ContinuousLinearMap.fst ℝ Spacetime Spacetime).hasFDerivAt
      |>.comp_hasDerivAt t (h t ht x hx).2.2
    geodesic := fun t ht x hx => (ContinuousLinearMap.snd ℝ Spacetime Spacetime).hasFDerivAt
      |>.comp_hasDerivAt t (h t ht x hx).2.2
  }
  have hnull (x : Plane) (hx : x ∈ U) :
      pair (g (Γ (0,x))) (V (0,x)) (V (0,x)) = 0 := by
    rw [hΓ,hV]
    exact hn _ (hΩu hx)
  refine ⟨Γ,V,ε,hε,fun x _ => hΓ x,fun x _ => hV x,
    fun t ht x hx => a.position t ht x (hku hx),
    fun t ht x hx => a.speed t ht x (hku hx),
    fun t ht x hx => hm t ht x (hku hx),
    fun t ht x hx => a.tangent t ht x (hku hx),?_,
    fun t ht x hx => (a.energy ht (hku hx)).trans (hnull x (hku hx)),?_⟩
  · intro t ht x hx
    have he := a.geodesic t ht x (hku hx)
    rwa [transport_eq (a.metric t ht x (hku hx))] at he
  intro t ht x hx w
  have h₀ : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  rw [a.angular ht (hku hx) hnull w,initial_deriv (a.position 0 h₀ x (hku hx)) hΓ,hΓ,hV]

end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
