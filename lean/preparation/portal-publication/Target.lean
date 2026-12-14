import Mathlib

abbrev WeakMonotonePMMS.Profile (n m : ℕ) := Fin n → Finset (Fin m) → NNReal

def WeakMonotonePMMS.NormalizedMonotone {n m : ℕ} (v : WeakMonotonePMMS.Profile n m) : Prop :=
  ∀ i : Fin n, v i ∅ = 0 ∧
    ∀ S T : Finset (Fin m), S ⊆ T → v i S ≤ v i T

def WeakMonotonePMMS.bundle {n m : ℕ} (owner : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => owner g = i

/-- A zero-valued own bundle and a bipartition with two positive-valued sides. -/
def WeakMonotonePMMS.ZeroScorePair {n m : ℕ} (v : WeakMonotonePMMS.Profile n m)
    (owner : Fin m → Fin n) (i j : Fin n) : Prop :=
  let pool := WeakMonotonePMMS.bundle owner i ∪ WeakMonotonePMMS.bundle owner j
  i ≠ j ∧ v i (WeakMonotonePMMS.bundle owner i) = 0 ∧
    ∃ left : Finset (Fin m),
      left ⊆ pool ∧ 0 < v i left ∧ 0 < v i (pool \ left)

/-- The affirmative statement of the weak-monotone attainment branch of §6, item 3. -/
def wishpool_target_prop : Prop :=
  ∀ n m : ℕ, 3 ≤ n → n + 3 ≤ m →
    ∃ v : WeakMonotonePMMS.Profile n m, WeakMonotonePMMS.NormalizedMonotone v ∧
      ∀ owner : Fin m → Fin n,
        ∃ i j : Fin n, WeakMonotonePMMS.ZeroScorePair v owner i j
