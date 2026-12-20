module

public import NullPenrose.Restart.CornerStereoAxes
public import NullPenrose.Restart.PulsePotential

/-!
# An axial potential gauge across both null legs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Stereo.Axial

open Real Set Filter Topology Metric
open scoped ContDiff

open Function Matrix
open NullPenrose.ShearedFit.RN Pulse.Development
open RadialChart (Index Mat pd)

variable {i j : Bool} {p : Spacetime} {u v : Index} {a a' : Spacetime → Spacetime}

def integrand (u : Index) (a : Spacetime → Spacetime) (p : Spacetime) (s : ℝ) :=
  a (update p u s) u

def scalar (u : Index) (a : Spacetime → Spacetime) (p : Spacetime) :=
  ∫ s in (0:ℝ)..p u, integrand u a p s

def potential (u : Index) (a : Spacetime → Spacetime) (p : Spacetime) : Spacetime :=
  fun k => a p k - pd k (scalar u a) p

theorem integrand_smooth (u : Index) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (integrand u a).uncurry := by
  have hs : ContDiff ℝ ∞ (fun z : Spacetime × ℝ => update z.1 u z.2) := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i = u
    · simp only [h,update_self]
      exact contDiff_snd
    simp only [update_of_ne h]
    exact (contDiff_apply ℝ (fun _ : Slot => ℝ) i).comp contDiff_fst
  exact (contDiff_pi.mp ha u).comp hs

theorem scalar_smooth (u : Index) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (scalar u a) :=
  (Pulse.primitive_smooth (integrand_smooth u ha) 0).comp
    (contDiff_id.prodMk (contDiff_pi.mp contDiff_id u))

theorem smooth (u : Index) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (potential u a) :=
  contDiff_pi.mpr fun k => (contDiff_pi.mp ha k).sub (pd_smooth (scalar_smooth u ha) k)

theorem vanishes (a : Spacetime → Spacetime) (hp : p u = 0) : scalar u a p = 0 := by
  rw [scalar,hp,intervalIntegral.integral_same]

theorem normal (u : Index) (ha : ContDiff ℝ ∞ a) (p : Spacetime) :
    potential u a p u = 0 := by
  have hd := Pulse.primitive_diff (integrand_smooth u ha) 0 p (p u)
  apply sub_eq_zero.mpr
  simpa only [integrand,scalar,pd,update_self,update_idem,update_eq_self]
    using hd.deriv.symm

theorem tangent (a : Spacetime → Spacetime) (hp : p u = 0) (k : Index) (hk : k ≠ u) :
    potential u a p k = a p k := by
  have hh : (fun t => scalar u a (update p k t)) = fun _ => 0 :=
    funext fun t => vanishes a (by rwa [update_of_ne hk.symm])
  rw [potential,pd,hh,deriv_const',sub_zero]

theorem same_field (u : Index) (ha : ContDiff ℝ ∞ a) :
    exterior (potential u a) = exterior a := by
  have hs := scalar_smooth u ha
  have hd (p : Spacetime) (i j : Index) :
      pd i (fun z => potential u a z j) p =
      pd i (fun z => a z j) p - pd i (pd j (scalar u a)) p :=
    ((pd_spec (contDiff_pi.mp ha j) p i).fun_sub (pd_spec (pd_smooth hs j) p i)).deriv
  funext p
  ext i j
  simp only [exterior,Matrix.of_apply,hd,Component.pd_mixed hs i j]
  ring

theorem scalar_change (hx : Axes u v) (h : p ∈ domain i j)
    (he : ∀ s ∈ uIcc 0 (p u), a (update p u s) =
      Rechart.pullOne (Φ i j) a' (update p u s)) :
    scalar u a p = scalar u a' (Φ i j p) := by
  rw [scalar,scalar,hx.param]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [integrand,integrand,he s hs,hx.pull_one (hx.update_domain h _),hx.update_Φ]

theorem potential_change (hx : Axes u v) (h : p ∈ domain i j)
    (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a')
    (he : ∀ᶠ z in 𝓝 p, ∀ s ∈ uIcc 0 (z u), a (update z u s) =
      Rechart.pullOne (Φ i j) a' (update z u s)) :
    potential u a p = Rechart.pullOne (Φ i j) (potential u a') p := by
  have hh : a p = Rechart.pullOne (Φ i j) a' p := by
    simpa only [update_eq_self] using he.self_of_nhds (p u) right_mem_uIcc
  have hs : scalar u a =ᶠ[𝓝 p] scalar u a' ∘ Φ i j := by
    filter_upwards [he,(domain_open i j).eventually_mem h] with z hz hz'
    exact scalar_change hx hz' hz
  have hd (k : Index) : pd k (scalar u a) p =
      ∑ l, NullPenrose.Curvature.jacMat (Φ i j) p l k * pd l (scalar u a') (Φ i j p) := by
    have hc := NullPenrose.Curvature.pd_comp
      ((scalar_smooth u ha').differentiable (by simp) _) ((Stereo.smooth h).differentiableAt
        (by simp)) k
    rw [pd_formula (scalar_smooth u ha),hs.fderiv_eq]
    simpa only [Function.comp_def,NullPenrose.Curvature.pd,smul_eq_mul,
      pd_formula (scalar_smooth u ha')] using hc
  ext k
  rw [potential,hh,Rechart.pullOne_apply,hd,Rechart.pullOne_apply]
  simp only [potential,mul_sub,Finset.sum_sub_distrib]

theorem change_on_leg (hx : Axes u v) (h : p ∈ domain i j)
    (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a') (hp : p u = 0)
    (he : a p = Rechart.pullOne (Φ i j) a' p) :
    potential u a p = Rechart.pullOne (Φ i j) (potential u a') p := by
  ext k
  by_cases hk : k = u
  · rw [hk,hx.pull_one h,normal _ ha,normal _ ha']
  rw [tangent _ hp k hk,he,Rechart.pullOne_apply,Rechart.pullOne_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = u
  · simp only [hl,hx.jac_row,ite_eq_right hk,zero_mul]
  rw [tangent a' (by rwa [hx.param]) l hl]

theorem change_known (hx : Axes u v) (h : p ∈ domain i j)
    (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a') (hp : p u ≤ 0)
    (he : ∀ᶠ z in 𝓝 p, ∀ s ∈ uIcc 0 (z u), s ≤ 0 → a (update z u s) =
      Rechart.pullOne (Φ i j) a' (update z u s)) :
    potential u a p = Rechart.pullOne (Φ i j) (potential u a') p := by
  rcases hp.eq_or_lt with hp|hp
  · apply change_on_leg hx h ha ha' hp
    simpa only [update_eq_self] using he.self_of_nhds (p u) right_mem_uIcc hp.le
  apply potential_change hx h ha ha'
  filter_upwards [he,(continuous_apply u).continuousAt.eventually (gt_mem_nhds hp)]
    with z hz h₀
  intro s hs
  exact hz _ hs ((uIcc_of_ge (le_of_lt h₀) ▸ hs : s ∈ Icc (z u) 0).2)

end NullPenrose.Characteristic.Goursat.Chart.Stereo.Axial
