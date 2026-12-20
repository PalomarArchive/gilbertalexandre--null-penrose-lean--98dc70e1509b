module

public import NullPenrose.Characteristic.QuasilinearLimitMixed

/-!
# Joint derivatives on the spacetime slab

Coordinate increments are summed over a finite set of directions.
At every intermediate point the displacement is a coordinate
projection of the total displacement. Uniform continuity at the
base point controls the sum of the linearization errors.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Limit

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : MatrixField F} {f : Point × F × V → F} {v : Point → V} {a b δ : ℝ}

abbrev Direction := Option Axis

def unit : Direction → Point
  | none => (1,0)
  | some j => (0,axis j)

def coord : Direction → Point →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ ℝ Space
  | some j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ Space)

theorem unit_bound (i : Direction) : ‖unit i‖ ≤ 1 := by
  cases i with
  | none => simp [unit,Prod.norm_def]
  | some j =>
    have he : ‖axis j‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro k
      by_cases h : k = j <;> simp [axis,h]
    rw [unit,Prod.norm_def]
    exact max_le (by simp) he

theorem coord_bound (i : Direction) (x : Point) : |coord i x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  cases i with
  | none => exact norm_fst_le x
  | some j => exact (norm_le_pi_norm x.2 j).trans (norm_snd_le x)

theorem coord_unit (i j : Direction) : coord i (unit j) = if i=j then 1 else 0 := by
  cases i <;> cases j <;> simp [coord,unit,axis,Pi.single_apply]

def hop (x : Point) (I : Finset Direction) := ∑ i ∈ I, coord i x • unit i

theorem coord_hop (x : Point) (I : Finset Direction) (i : Direction) :
    coord i (hop x I) = if i ∈ I then coord i x else 0 := by
  simp [hop,map_sum,coord_unit]

theorem hop_full (x : Point) : hop x Finset.univ = x :=
  Prod.ext (coord_hop x Finset.univ none |>.trans (ite_eq_left (Finset.mem_univ _)))
    (funext fun i => (coord_hop x Finset.univ (some i)).trans (ite_eq_left (Finset.mem_univ _)))

theorem hop_norm (x : Point) (I : Finset Direction) : ‖hop x I‖ ≤ ‖x‖ := by
  have hh (i : Direction) : ‖coord i (hop x I)‖ ≤ ‖x‖ := by
    rw [coord_hop,Real.norm_eq_abs]
    split
    · exact coord_bound _ _
    · simp
  rw [Prod.norm_def]
  exact max_le (hh none) ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => hh (some i))

def differential (D : Direction → Point → F) (p : Point) :=
  ∑ i : Direction, (coord i).smulRight (D i p)

theorem differential_apply (D : Direction → Point → F) (p x : Point) :
    differential D p x = ∑ i, coord i x • D i p := by
  simp [differential]

theorem differential_unit (D : Direction → Point → F) (p : Point) (i : Direction) :
    differential D p (unit i) = D i p := by
  simp [differential_apply,coord_unit]

variable {u : Point → F} {D : Direction → Point → F} {p : Point}

structure Partials (a b : ℝ) (u : Point → F) (D : Direction → Point → F) : Prop where
  cont : ∀ i, ContinuousOn (D i) (slab a b)
  along : ∀ i z, z ∈ slab a b →
    HasDerivAt (fun s : ℝ => u (z + s • unit i)) (D i z) 0

theorem Partials.shift (H : Partials a b u D) (i : Direction) (z : Point) (s : ℝ)
    (h : z + s • unit i ∈ slab a b) :
    HasDerivAt (fun r : ℝ => u (z + r • unit i)) (D i (z + s • unit i)) s := by
  have hd := H.along i _ h
  rw [← sub_self s] at hd
  simpa only [add_assoc,← add_smul,show ∀ r, s + (r-s) = r by intro r; ring] using
    hd.comp_sub_const s s

theorem Partials.accumulate (H : Partials a b u D) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (h : ∀ q ∈ ball p (2*r), q ∈ slab a b ∧ ∀ i, ‖D i q - D i p‖ ≤ ε)
    {x : Point} (hx : ‖x‖ < r) (I : Finset Direction) :
    ‖u (p + hop x I) - u p - ∑ i ∈ I, coord i x • D i p‖ ≤ I.card * ε * ‖x‖ := by
  induction I using Finset.induction_on with
  | empty => simp [hop]
  | @insert i I hi ih =>
    let z := p + hop x I
    have hk (s) (hs : s ∈ ball (0:ℝ) r) : z + s • unit i ∈ ball p (2*r) := by
      have hz : ‖s‖ < r := by simpa using hs
      have hn : ‖s • unit i‖ ≤ ‖s‖ :=
        (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (unit_bound i))
      rw [mem_ball,dist_eq_norm,show z+s • unit i-p = hop x I + s • unit i by unfold z; abel]
      exact (norm_add_le _ _).trans_lt (by linarith [hop_norm x I])
    have he := remainder hr ((coord_bound i x).trans_lt hx)
      (h := fun s => u (z+s • unit i)) (k := fun s => D i (z+s • unit i))
      (fun s hs => H.shift i z s (h _ (hk _ hs)).1) (D i p)
      (fun s hs => (h _ (hk _ hs)).2 i)
    rw [zero_smul,add_zero] at he
    rw [show hop x (insert i I) = hop x I + coord i x • unit i by
      rw [hop,hop,Finset.sum_insert hi,add_comm],← add_assoc,Finset.sum_insert hi,
      Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [show u (p + hop x I + coord i x • unit i) - u p -
        (coord i x • D i p + ∑ j ∈ I, coord j x • D j p) =
        (u (z+coord i x • unit i)-u z-coord i x • D i p) +
        (u (p+hop x I)-u p-∑ j ∈ I, coord j x • D j p) by unfold z; abel]
    exact (norm_add_le _ _).trans ((add_le_add
      (he.trans (mul_le_mul_of_nonneg_left (coord_bound i x) hε.le)) ih).trans (le_of_eq (by ring)))

theorem Partials.deriv (H : Partials a b u D) (hp : p ∈ slab a b) :
    HasFDerivAt u (differential D p) p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have h₀ : 0 < ε/4 := by positivity
  have hk : ∀ᶠ q in 𝓝 p, q ∈ slab a b ∧ ∀ i, ‖D i q - D i p‖ ≤ ε/4 := by
    refine ((slab_open _ _).eventually_mem hp).and (eventually_all.mpr fun i => ?_)
    have hh := (H.cont i).continuousAt ((slab_open _ _).mem_nhds hp)
    filter_upwards [Metric.tendsto_nhds.mp hh.tendsto _ h₀] with q hq
    rw [← dist_eq_norm]
    exact hq.le
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hk
  filter_upwards [ball_mem_nhds p (half_pos hr)] with q hq
  have he := H.accumulate h₀ (half_pos hr) (p := p) (by
    rw [two_mul,add_halves]
    exact fun _ h => hh h) (x := q-p) (by rwa [← dist_eq_norm]) Finset.univ
  rw [hop_full,show p + (q-p) = q by abel,show (Finset.univ : Finset Direction).card = 4 by
    simp [Direction,Axis]] at he
  rw [differential_apply]
  exact he.trans (le_of_eq (by push_cast; ring))

theorem Partials.regular (H : Partials a b u D) {n : ℕ}
    (hD : ∀ i, ContDiffOn ℝ n (D i) (slab a b)) :
    ContDiffOn ℝ (n+1 : ℕ) u (slab a b) := by
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (slab_open _ _)]
  have h : ContDiffOn ℝ n (differential D) (slab a b) :=
    ContDiffOn.sum fun i _ => contDiffOn_const.smulRight (hD i)
  exact ⟨fun _ hp => (H.deriv hp).differentiableAt.differentiableWithinAt,
    fun hh => by simp at hh,h.congr fun _ hp => (H.deriv hp).fderiv⟩

end Limit

end NullPenrose.Characteristic.Quasilinear
