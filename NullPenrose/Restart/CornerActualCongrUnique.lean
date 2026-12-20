module

public import NullPenrose.Restart.CornerActualCongrGeodesic

/-!
# Geodesic uniqueness on connected intervals, including endpoints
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

section ODE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} {f : E → E} {I : Set ℝ}
    (hu : ∀ t ∈ I, HasDerivAt u (f (u t)) t)
    (hv : ∀ t ∈ I, HasDerivAt v (f (v t)) t)
include hu hv

private theorem unique_segment {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    {R : Set E} {K : NNReal} (hl : LipschitzOnWith K f R)
    (hm : ∀ s ∈ Icc a b, u s ∈ R ∧ v s ∈ R) :
    u a = v a ↔ u b = v b := by
  have hc : ContinuousOn u (Icc a b) :=
    fun _ hs => (hu _ (hi hs)).continuousAt.continuousWithinAt
  have hd : ContinuousOn v (Icc a b) :=
    fun _ hs => (hv _ (hi hs)).continuousAt.continuousWithinAt
  constructor
  · intro he
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => R) (v := fun _ => f)
      (fun _ _ => hl) hc (fun s hs => (hu s (hi (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (fun s hs => (hm s (Ico_subset_Icc_self hs)).1)
      hd (fun s hs => (hv s (hi (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (fun s hs => (hm s (Ico_subset_Icc_self hs)).2)
      he (right_mem_Icc.mpr hab)
  · intro he
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => R) (v := fun _ => f)
      (fun _ _ => hl) hc (fun s hs => (hu s (hi (Ioc_subset_Icc_self hs))).hasDerivWithinAt)
      (fun s hs => (hm s (Ioc_subset_Icc_self hs)).1)
      hd (fun s hs => (hv s (hi (Ioc_subset_Icc_self hs))).hasDerivWithinAt)
      (fun s hs => (hm s (Ioc_subset_Icc_self hs)).2)
      he (left_mem_Icc.mpr hab)

/-- Uniqueness uses C¹ only near the first path. The time set may
include its endpoints. -/
theorem unique_path (hI : IsPreconnected I)
    (hs : ∀ s ∈ I, ContDiffAt ℝ 1 f (u s)) {s t : ℝ} (ha : s ∈ I) (hb : t ∈ I)
    (he : u s = v s) : u t = v t := by
  refine (hI.induction₂ (fun x y => u x = v x ↔ u y = v y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hb).mp he
  intro x hx
  have hc := (hu _ hx).continuousAt
  have hd := (hv _ hx).continuousAt
  by_cases he : u x = v x
  · obtain ⟨K,R,hR,hl⟩ := (hs x hx).exists_lipschitzOnWith
    have hm : ∀ᶠ y in 𝓝 x, u y ∈ R ∧ v y ∈ R :=
      (hc.eventually hR).and (hd.eventually (show R ∈ 𝓝 (v x) by rwa [← he]))
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hm
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x hr)] with y hy hr'
    have ho := (convex_ball x r).ordConnected
    have hm' := Metric.mem_ball_self (x := x) hr
    rcases le_total x y with h | h
    · exact unique_segment hu hv h (hI.ordConnected.out hx hy) hl
        (fun _ hz => hb (ho.out hm' hr' hz))
    exact (unique_segment hu hv h (hI.ordConnected.out hy hx) hl
      (fun _ hz => hb (ho.out hr' hm' hz))).symm
  have hn := (hc.sub hd).eventually_ne (sub_ne_zero.mpr he)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with y hy
  exact iff_of_false he (sub_ne_zero.mp hy)

end ODE

/-- If the transformed equation is known only off the corner, C¹
regularity there suffices. This includes a closed one-sided collar. -/
theorem unique_path_except_initial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} {f : E → E} {I : Set ℝ}
    (hu : ∀ t ∈ I, t ≠ 0 → HasDerivAt u (f (u t)) t)
    (hv : ∀ t ∈ I, HasDerivAt v (f (v t)) t)
    (hI : IsPreconnected I) (hs : ∀ s ∈ I, ContDiffAt ℝ 1 f (u s))
    (hc : ContDiffAt ℝ 1 u 0) (ha : 0 ∈ I)
    (he : u 0 = v 0) (t : ℝ) (ht : t ∈ I) : u t = v t := by
  by_cases h : t = 0
  · rwa [h]
  have h₀ : 0 ∈ closure (uIoo (0:ℝ) t) := by
    rw [closure_uIoo (Ne.symm h)]
    exact left_mem_uIcc
  have hh : deriv u 0 = f (u 0) := by
    refine tendsto_nhds_unique_of_frequently_eq
      (hc.derivWithin (m := 0) (by simp)).continuousAt.tendsto
      ((hs _ ha).continuousAt.comp hc.continuousAt).tendsto ?_
    exact (mem_closure_iff_frequently.mp h₀).mono fun s h' =>
      (hu s (hI.ordConnected.uIcc_subset ha ht (Ioo_subset_Icc_self h')) (by
        rintro rfl; exact left_notMem_uIoo h')).deriv
  refine unique_path ?_ hv hI hs ha ht he
  intro s hs
  by_cases h : s = 0
  · subst s
    exact (hc.differentiableAt (by norm_num)).hasDerivAt.congr_deriv hh
  exact hu s hs h

/-- The spray expressed in the angular chart. -/
def rawSpray (g : Spacetime → Mat) (q : Spacetime × Spacetime) :
    Spacetime × Spacetime :=
  (q.2,-(fun k => pair (RadialChart.christoffel g q.1 k) q.2 q.2))

theorem rawSpray_regular {g : Spacetime → Mat} {p v : Spacetime}
    (h : Gauge.Regular g p) :
    ContDiffAt ℝ 1 (rawSpray g) (p,v) := by
  have hc (k i j : Index) :
      ContDiffAt ℝ 1 (fun z => RadialChart.christoffel g z k i j) p :=
    ((h.contDiffAt_christoffel _ _ _).of_le (by norm_num)).congr_of_eventuallyEq
      (Gauge.gamma_local h k i j)
  refine contDiffAt_snd.prodMk (ContDiffAt.neg (contDiffAt_pi.mpr fun k => ?_))
  simp only [RadialChart.pair,mulVec,dotProduct]
  have hv (j : Index) : ContDiffAt ℝ 1 (fun q : Spacetime × Spacetime => q.2 j) (p,v) :=
    by fun_prop
  exact ContDiffAt.sum fun i _ => (hv i).mul (ContDiffAt.sum fun j _ =>
    ((hc k i j).comp (p,v) (f := Prod.fst)
      (g := fun z => RadialChart.christoffel g z k i j) contDiffAt_fst).mul (hv j))

namespace Family

variable {g : Spacetime → Mat} {D D' : Set Spacetime}
    {X N X' N' : Plane → Spacetime} {Γ V Γ' V' : ℝ × Plane → Spacetime}
    {x y : Plane} {K K' : Set Plane} {ε ε' : ℝ} {I : Set ℝ}

def phase (Γ V : ℝ × Plane → Spacetime) (x : Plane) (t : ℝ) :
    Spacetime × Spacetime := (Γ (t,x),V (t,x))

theorem phase_deriv (h : Family g D X N K Γ V ε) (hx : x ∈ K)
    (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (phase Γ V x) (rawSpray g (phase Γ V x t)) t :=
  (h.tangent t ht x hx).prodMk (h.geodesic t ht x hx)

theorem unique (h : Family g D X N K Γ V ε) (h' : Family g D' X' N' K' Γ' V' ε')
    (hI : IsPreconnected I) (h₀ : 0 ∈ I)
    (he : I ⊆ Ioo (-ε) ε) (he' : I ⊆ Ioo (-ε') ε')
    (hx : x ∈ K) (hy : y ∈ K') (hX : X' y = X x) (hN : N' y = N x)
    (hr : ∀ t ∈ I, Gauge.Regular g (Γ (t,x))) (t : ℝ) (ht : t ∈ I) :
    Γ' (t,y) = Γ (t,x) ∧ V' (t,y) = V (t,x) := by
  have ha : phase Γ V x 0 = phase Γ' V' y 0 := by
    rw [phase,phase,h.initial _ hx,h.velocity _ hx,h'.initial _ hy,h'.velocity _ hy,hX,hN]
  have hh := unique_path (fun t hs => h.phase_deriv hx t (he hs))
    (fun t hs => h'.phase_deriv hy t (he' hs)) hI (fun s hs => rawSpray_regular (hr s hs))
    h₀ ht ha
  exact ⟨congrArg Prod.fst hh.symm,congrArg Prod.snd hh.symm⟩

end Family

end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
