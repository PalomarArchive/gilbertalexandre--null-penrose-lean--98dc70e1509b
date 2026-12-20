module

public import NullPenrose.Characteristic.LegErrors

/-!
# Unreduced target constraints and the characteristic gauge sources
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

/-- A leg may be truncated. Tangential derivatives at an endpoint only
need uniqueness of the one-sided derivative along the generator. -/
def Through (u : Index) (Ω : Set Coord) (p : Coord) :=
  ∀ k, k ≠ u → UniqueDiffWithinAt ℝ {t | update p k t ∈ Ω} (p k)

def EinsteinResidual (g : Coord → Mat) (a : Coord → Coord) (ν : ℝ)
    (p : Coord) (i j : Index) :=
  ricci g p i j + 3*ν * g p i j - stress (g p) (exterior a p) i j

/-- The optical, mixed and cross-focusing equations and the electric
constraint on the prescribed jet, in unreduced spacetime components. -/
structure Constraints (u v : Index) (g : Coord → Mat) (a : Coord → Coord)
    (ν : ℝ) (p : Coord) : Prop where
  focus : EinsteinResidual g a ν p v v = 0
  momentum : ∀ i ∈ screen u v, EinsteinResidual g a ν p v i = 0
  cross : angularTrace u v (g p) (EinsteinResidual g a ν p) = 0
  gauss : current4 g (exterior a) p v = 0

/-- The canonical gauge and (E3) on a target jet. -/
structure Prescription (u v : Index) (B : GaugeData) (g : Coord → Mat)
    (a : Coord → Coord) (p : Coord) : Prop where
  block : NullBlock u v (g p)
  product : ProductFrame u v B p
  affine : pdM g p u v v = 0
  gauge : Sources u v B p (g p) (pdM g p) (a p) (pdA a p)

variable {u v x : Index} {B : GaugeData} {p : Coord} {g : Coord → Mat}
    {a : Coord → Coord} {ν : ℝ} {Ω : Set Coord}

lemma through_plane (u : Index) (hp : p u = 0) : Through u {z | z u = 0} p := by
  intro k hk
  have he : {t | update p k t ∈ {z | z u = 0}} = Set.univ := by
    ext t; simp [update_of_ne hk.symm, hp]
  rw [he]
  exact uniqueDiffWithinAt_univ

lemma Through.constant (h : Through u Ω p) (hx : x ≠ u)
    {f : Coord → ℝ} {d c : ℝ} (hd : Directional p x f d)
    (he : ∀ z ∈ Ω, f z = c) (hp : p ∈ Ω) : d = 0 := by
  have hc : HasDerivWithinAt (fun t => f (update p x t)) 0
      {t | update p x t ∈ Ω} (p x) :=
    (hasDerivAt_const _ c).hasDerivWithinAt.congr (fun _ ht => he _ ht)
      (by rw [update_eq_self]; exact he _ hp)
  exact (h x hx).eq_deriv _ (HasDerivAt.hasDerivWithinAt hd) hc

theorem blockJet (hg : matrixSmooth g) (hs : ∀ z, (g z).IsSymm)
    (hL : ∀ z ∈ Ω, NullBlock u v (g z)) (hp : p ∈ Ω) (h : Through u Ω p) :
    BlockJet u v (g p) (pdM g p) := by
  refine ⟨hL p hp, ?_, ?_, ?_⟩
  · intro k
    ext i j
    exact congrArg (fun f => pd k f p) (funext fun z => (hs z).apply i j)
  · intro k hk i
    exact h.constant hk (Directional.of_smooth (hg u i) k)
      (fun z hz => (hL z hz).transverse i) hp
  · intro k hk i
    exact h.constant hk (Directional.of_smooth (hg v i) k)
      (fun z hz => (hL z hz).generator i) hp

theorem target_errors (hg : matrixSmooth g) (hs : ∀ z, (g z).IsSymm)
    (hL : ∀ z ∈ Ω, Prescription u v B g a z) (hp : p ∈ Ω) (h : Through u Ω p) :
    B.C g p = 0 ∧ B.Υ g a p = 0 := by
  have hv := hL p hp
  have hj := blockJet hg hs (fun z hz => (hL z hz).block) hp h
  exact (sources_iff hj hv.product hv.affine _ _).mp hv.gauge

lemma wave_directional (B : GaugeData) (hg : matrixSmooth g)
    (hu : IsUnit (g p)) (k i : Index) :
    Directional p k (fun z => B.C g z i) (pd k (fun z => B.C g z i) p) := by
  have hj : Gauge.Ctwo g p := fun i j => (hg i j).contDiffAt.of_le (by simp)
  have hd (x y : Index) := (inverse_pd hj hu k x y).mul
    ((B.Dg_pd hj k x y i).sub ((B.Dg_pd hj k i x y).div_const 2))
  have hh := Directional.of_smooth (p := p) (contDiff_pi.mp B.hh i) k
  have he := (Directional.sum fun x => Directional.sum (hd x)).sub hh
  exact (HasDerivAt.differentiableAt he).hasDerivAt

lemma scalar_directional (B : GaugeData) (hg : matrixSmooth g) (ha : ContDiff ℝ ∞ a)
    (hu : IsUnit (g p)) (k : Index) :
    Directional p k (B.Υ g a) (pd k (B.Υ g a) p) := by
  have hj : Gauge.Ctwo g p := fun i j => (hg i j).contDiffAt.of_le (by simp)
  have hd (x y : Index) := (inverse_pd hj hu k x y).mul
    (B.Da_pd (ha.contDiffAt.of_le (by simp)) k x y)
  have hh := Directional.of_smooth (p := p) B.hψ k
  have he := (Directional.sum fun x => Directional.sum (hd x)).sub hh
  exact (HasDerivAt.differentiableAt he).hasDerivAt

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
