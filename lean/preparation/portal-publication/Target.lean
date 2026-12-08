import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Function SymbolicDynamics.FullShift

/-- The restriction of the left shift to a closed, integer-shift-invariant set. -/
def MeddaughStephens53.shiftOne {A : Type} [TopologicalSpace A]
    (X : Subshift A ℤ) (x : X.carrier) : X.carrier :=
  ⟨shift 1 x.1, X.mapsTo 1 x.2⟩

/-- Definition 2.1, with natural-time pseudo-orbits and distance to a finite image set. -/
def MeddaughStephens53.neighborhoodTwoShadowing {Y : Type} [MetricSpace Y]
    (f : Y → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → Y,
    (∀ i, dist (f (x i)) (x (i + 1)) < δ) →
    ∃ S : Finset Y, S.Nonempty ∧ S.card ≤ 2 ∧ Metric.diam (S : Set Y) < ε ∧
      ∀ i, Metric.infDist (x i) (f^[i] '' (S : Set Y)) < ε

/-- A nonempty finite word occurring in a subshift point. -/
def MeddaughStephens53.inLanguage {A : Type} [TopologicalSpace A]
    (X : Subshift A ℤ) (w : List A) : Prop :=
  w ≠ [] ∧ ∃ x : X.carrier, ∃ t : ℤ, ∀ j : Fin w.length, x.1 (t + (j : ℕ)) = w[j]

/-- Definition 3.5, with both bridges of the same length. -/
def MeddaughStephens53.quasiFiniteType {A : Type} [TopologicalSpace A]
    (X : Subshift A ℤ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M ≤ n → ∀ u v : List A,
    inLanguage X u → inLanguage X v →
    (∃ w : List A, w.length = n ∧ inLanguage X w ∧
      inLanguage X (u ++ w) ∧ inLanguage X (w ++ v)) →
    ∃ z : List A, z.length = n ∧ inLanguage X z ∧ inLanguage X (u ++ z ++ v)

/-- Meddaugh–Stephens, arXiv:2509.04312v1, Question 5.3. -/
def wishpool_target_prop : Prop :=
  ∃ (A : Type) (_ : Fintype A) (d : MetricSpace A),
    letI : MetricSpace A := d
    letI : MetricSpace (ℤ → A) := PiCountable.metricSpace
    ∃ X : Subshift A ℤ, X.carrier.Nonempty ∧
      MeddaughStephens53.neighborhoodTwoShadowing (MeddaughStephens53.shiftOne X) ∧
      ¬ MeddaughStephens53.quasiFiniteType X
