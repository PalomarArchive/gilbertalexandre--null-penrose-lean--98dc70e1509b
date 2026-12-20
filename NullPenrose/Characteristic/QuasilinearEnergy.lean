module

public import NullPenrose.Characteristic.QuasilinearSummation
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiation and coercivity of the grid energy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

universe u

variable {F V : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : MatrixField F} {f : Point × F × V → F} {S : Point × F → Bilinear F}
variable {a b ρ δ ε t : ℝ} {v : Point → V}
variable {N : ℕ} [NeZero N]

def words : ℕ → Finset (List Axis)
  | 0 => {[]}
  | k + 1 => insert [] (Finset.univ.biUnion fun j => (words k).image (List.cons j))

@[simp] theorem mem_words (k : ℕ) (w : List Axis) : w ∈ words k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons j w => simp [words,ih]

def energy (k : ℕ) (S : Point × F → Bilinear F) (t : ℝ) (u : Grid N → F) :=
  ∑ s ∈ words k, pairSum (sample S t u) (jet s u) (jet s u)

def weightRate (S : Point × F → Bilinear F) (t : ℝ) (u w : Grid N → F) (i : Grid N) :=
  fderiv ℝ S ((t,gridPoint i),u i) ((1,0),w i)

def energyRate (k : ℕ) (S : Point × F → Bilinear F) (t : ℝ) (u w : Grid N → F) :=
  ∑ s ∈ words k, (pairSum (weightRate S t u w) (jet s u) (jet s u) +
    2 * pairSum (sample S t u) (jet s w) (jet s u))

variable {k : ℕ} {U : ℝ → Grid N → F} {u w : Grid N → F}

@[simp] theorem energy_zero (k : ℕ) (S : Point × F → Bilinear F) (t : ℝ) :
    energy k S t (0 : Grid N → F) = 0 := by
  simp [energy,pairSum]

omit [NeZero N] in
theorem jet_deriv (hU : HasDerivAt U w t) (s : List Axis) (i : Grid N) :
    HasDerivAt (fun t => jet s (U t) i) (jet s w i) t := by
  induction s generalizing i with
  | nil => exact hasDerivAt_pi.mp hU i
  | cons j s ih => exact ((ih (i + Pi.single j 1)).sub (ih i)).const_smul (N:ℝ)

theorem System.weight_deriv (h : System A f S a b ρ)
    (hU : HasDerivAt U w t) (i : Grid N) :
    HasDerivAt (fun t => sample S t (U t) i) (weightRate S t (U t) w i) t := by
  have hx := ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (gridPoint i))).prodMk
    (hasDerivAt_pi.mp hU i)
  exact ((h.weight.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hx

theorem System.pair_deriv (h : System A f S a b ρ) (ht : t ∈ Icc a b)
    (hU : HasDerivAt U w t) (hu : ∀ i, ‖U t i‖ ≤ ρ) (s : List Axis) :
    HasDerivAt (fun t => pairSum (sample S t (U t)) (jet s (U t)) (jet s (U t)))
      (pairSum (weightRate S t (U t) w) (jet s (U t)) (jet s (U t)) +
        2 * pairSum (sample S t (U t)) (jet s w) (jet s (U t))) t := by
  have hd (i : Grid N) := ((h.weight_deriv hU i).clm_apply (jet_deriv hU s i)).clm_apply
    (jet_deriv hU s i)
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i).div_const
    (Fintype.card (Grid N) : ℝ)).congr_deriv ?_
  rw [pairSum,pairSum,← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_apply,show sample S t (U t) i (jet s (U t) i) (jet s w i) =
    sample S t (U t) i (jet s w i) (jet s (U t) i) from h.symmetric (t,gridPoint i) ht _ (hu i) _ _]
  ring

theorem System.energy_deriv (h : System A f S a b ρ) (ht : t ∈ Icc a b)
    (hU : HasDerivAt U w t) (hu : ∀ i, ‖U t i‖ ≤ ρ) (k : ℕ) :
    HasDerivAt (fun x => energy k S x (U x)) (energyRate k S t (U t) w) t :=
  HasDerivAt.fun_sum (u := words k) fun s _ => h.pair_deriv ht hU hu s

variable {μ : ℝ}

theorem energy_nonneg (hμ : 0 < μ)
    (hc : ∀ i x, μ * ‖x‖^2 ≤ sample S t u i x x) (k : ℕ) :
    0 ≤ energy k S t u :=
  Finset.sum_nonneg fun s _ => (mul_nonneg hμ.le (sq_nonneg _)).trans
    (pairSum_coercive (sample S t u) (jet s u) hc)

theorem energy_bound (hμ : 0 < μ)
    (hc : ∀ i x, μ * ‖x‖^2 ≤ sample S t u i x x) (k : ℕ) :
    MeanBound k u (√(energy k S t u / μ)) := by
  intro s hs
  refine (Real.le_sqrt (rms_nonneg _) (div_nonneg (energy_nonneg hμ hc _) hμ.le)).mpr
    ((le_div_iff₀' hμ).mpr ?_)
  refine (pairSum_coercive _ _ hc).trans ?_
  exact Finset.single_le_sum
    (f := fun s => pairSum (sample S t u) (jet s u) (jet s u))
    (fun w _ => (mul_nonneg hμ.le (sq_nonneg _)).trans (pairSum_coercive _ _ hc))
    ((mem_words k s).mpr hs)

end NullPenrose.Characteristic.Quasilinear
