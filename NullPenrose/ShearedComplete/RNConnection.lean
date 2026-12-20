module

public import NullPenrose.ShearedComplete.RNDisplacement

/-!
# Kinetic identity from the translated two-component momentum equation
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


def dot (u v : Plane) := u 0 * v 0 + u 1 * v 1

lemma dot_deriv {u v : ℝ → Plane} {u' v' : Plane} {s : ℝ}
    (hu : ∀ i, HasDerivAt (fun t => u t i) (u' i) s)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (v' i) s) :
    HasDerivAt (fun t => dot (u t) (v t))
      (dot u' (v s) + dot (u s) v') s := by
  refine (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).congr_deriv ?_
  unfold dot
  ring

lemma dot_swap {A : M2} (hA : A.IsSymm) (a b : Plane) :
    dot a (A *ᵥ b) = dot (A *ᵥ a) b := by
  simpa [dot,dotProduct,Fin.sum_univ_two] using (Optics.symm_dot hA a b).symm

/-- Normal connection, mixed energy current, angular columns and the
continuous flux in one adapted orthonormal frame. -/
structure Carrier (N : Beam) where
  W : ℝ → Plane
  Jm : ℝ → Plane
  columns : ℝ → Plane
  γ : ℝ → Plane
  hγ : ∀ s, 0 ≤ s → γ s = columns s - P (N.M s) (W s)
  continuous : ContinuousOn γ (Ici 0)
  momentum : ∀ s, 0 < s → s ∉ N.X.cuts → ∀ i, HasDerivAt (fun t => γ t i)
    ((N.A s *ᵥ (columns s + P (N.M s) (W s))) i - P (N.M s) (Jm s) i) s
  decay : Tendsto W atTop (𝓝 0)
  slow : ∀ i, Tendsto (fun s => columns s i / s) atTop (𝓝 0)

namespace Carrier

variable {N : Beam} (G : Carrier N) {s : ℝ}

def momentumPair (s : ℝ) := dot (N.Uvec s) (G.γ s)
def square (s : ℝ) := sq (P (N.M s) (G.W s) - N.ρ s • N.target s) / N.ρ s
def angular (s : ℝ) := N.drift s (G.columns s 0)
def totalFlux (s : ℝ) := N.operator s + N.areaCurrent s - G.momentumPair s

lemma square_nonneg (hs : 0 < s) : 0 ≤ G.square s :=
  div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (N.ρ_pos hs.le).le


lemma pair_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    HasDerivAt G.momentumPair
      (N.d * N.κ s * G.columns s 0 - 2 * dot (P (N.M s) (G.W s)) (N.target s) -
        dot (P (N.M s) (G.Jm s)) (N.Uvec s)) s := by
  let p := P (N.M s) (G.W s)
  let q := P (N.M s) (G.Jm s)
  have hu : ∀ i, HasDerivAt (fun t => N.Uvec t i) ((N.Xvec s - N.Vvec s) i) s :=
    N.Uvec_diff hs hn
  have hg : ∀ i, HasDerivAt (fun t => G.γ t i)
      ((N.A s *ᵥ (G.columns s + p) - q) i) s := G.momentum s hs hn
  refine (dot_deriv hu hg).congr_deriv ?_
  rw [G.hγ s hs.le,show dot (N.Uvec s) (N.A s *ᵥ (G.columns s + p) - q) =
      dot (N.Uvec s) (N.A s *ᵥ (G.columns s + p)) - dot (N.Uvec s) q by
        simp only [dot,Pi.sub_apply];ring,dot_swap (N.A_symm hs hn)]
  simp [dot,Beam.Xvec,Beam.target,Beam.Vvec,p,q]
  ring

lemma square_eq (hs : 0 < s) :
    G.square s = sq (P (N.M s) (G.W s)) / N.ρ s -
      2 * dot (P (N.M s) (G.W s)) (N.target s) + N.ρ s * sq (N.target s) := by
  simp only [square,sq,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [(N.ρ_pos hs.le).ne']
  ring

def terms (s e : ℝ) :=
  chargeTerms (N.M s) (N.t s) (G.Jm s) (N.Uvec s) (N.row s)
    (N.j s) e (N.F s) (N.q s) (N.C s) (N.π₀ s)

lemma terms_eq (s e : ℝ) :
    G.terms s e = N.electromagnetic s + N.ρ s * e -
      dot (P (N.M s) (G.Jm s)) (N.Uvec s) + N.ρ s * N.j s * sq (N.Uvec s) := by
  simp only [terms,chargeTerms,remaining,N.M_det,dot,Beam.electromagnetic,
    Beam.source,Beam.focused,Beam.Ξ,Beam.ε,pair]
  ring

lemma total_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) (e : ℝ) :
    HasDerivAt G.totalFlux (sq (P (N.M s) (G.W s)) / N.ρ s + N.ρ s * e -
      G.angular s - (G.square s + N.dir s + N.optical s + G.terms s e)) s := by
  refine (((N.operator_diff hs hn (G.columns s 0)).add (N.area_diff hs hn)).sub
    (G.pair_diff hs hn)).congr_deriv ?_
  rw [G.terms_eq,G.square_eq hs,angular]
  ring


lemma pair_cont : ContinuousOn G.momentumPair (Ici 0) :=
  ((N.Uvec_cont 0).mul ((continuous_apply 0).comp_continuousOn G.continuous)).add
    ((N.Uvec_cont 1).mul ((continuous_apply 1).comp_continuousOn G.continuous))

lemma γ_tends (i : Fin 2) :
    Tendsto (fun s => G.γ s i / s) atTop (𝓝 0) := by
  have ht := (G.slow i).sub (N.P_tends (Z := G.W) (z := 0) (tendsto_pi_nhds.mp G.decay) i)
  rw [Pi.zero_apply,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [G.hγ s hs,Pi.sub_apply,sub_div]

lemma pair_tends : Tendsto G.momentumPair atTop (𝓝 0) := by
  have ht := ((N.scaled_U_tends 0).mul (G.γ_tends 0)).add
    ((N.scaled_U_tends 1).mul (G.γ_tends 1))
  rw [mul_zero,mul_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [momentumPair,dot]
  field_simp

lemma total_cont : ContinuousOn G.totalFlux (Ici 0) :=
  (N.operator_cont.add N.area_cont).sub G.pair_cont

lemma total_zero :
    G.totalFlux 0 = -((1-N.θ.val^2) * N.ρ 0 / (2*N.a)) := by
  simp [totalFlux,N.operator_zero,N.area_zero,momentumPair,N.Uvec_zero,dot]

lemma total_tends : Tendsto G.totalFlux atTop (𝓝 N.operatorFar) := by
  have h := (N.operator_tends.add N.area_tends).sub G.pair_tends
  rw [add_zero,sub_zero] at h
  exact h

end Carrier

end RN


end

end NullPenrose.ShearedFit
