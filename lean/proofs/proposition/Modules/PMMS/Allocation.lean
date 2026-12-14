import PMMS.Encoding

namespace BinaryPMMS

open WeakMonotonePMMS

def ownerAt (code : ℕ) (item : Fin 6) : Fin 3 :=
  ⟨(code / 3 ^ item.val) % 3, Nat.mod_lt _ (by decide)⟩

def assignedMask (code : ℕ) (i : Fin 3) : ℕ := bundleMask (bundle (ownerAt code) i)

def violation (code : ℕ) (i j : Fin 3) : Option (Literal Atom) :=
  let own := assignedMask code i
  let other := assignedMask code j
  let pool := own ||| other
  if i ≠ j ∧ other ≠ 0 ∧ cutMasks pool ≠ [] then
    some (.bad i own pool, true)
  else none

def allocationClause (code : ℕ) : List (Literal Atom) :=
  (List.finRange 3).flatMap fun i =>
    (List.finRange 3).filterMap (violation code i)

def AllFail (v : Profile 3 6) : Prop :=
  ∀ owner : Fin 6 → Fin 3, ∃ i j : Fin 3, ZeroScorePair v owner i j

structure BadProfile where
  values : Profile 3 6
  monotone : NormalizedMonotone values
  fails : AllFail values

theorem sat_allocation_clause (v : Profile 3 6) (hm : NormalizedMonotone v)
    (failure : AllFail v) (code : ℕ) : Sat (truth v) (allocationClause code) := by
  obtain ⟨i, j, hij, hzero, A, hA, hpos, hcompl⟩ := failure (ownerAt code)
  let own := assignedMask code i
  let other := assignedMask code j
  let pool := own ||| other
  have hown : bundleSet own = bundle (ownerAt code) i := bundleSet_mask _
  have hother : bundleSet other = bundle (ownerAt code) j := bundleSet_mask _
  have hpool : bundleSet pool = bundle (ownerAt code) i ∪ bundle (ownerAt code) j := by
    rw [show bundleSet pool = bundleSet own ∪ bundleSet other from bundleSet_or own other,
      hown, hother]
  have hotherNZ : other ≠ 0 := by
    intro hother0
    rw [hother0, empty_bundleSet] at hother
    have hsub : A ⊆ bundle (ownerAt code) i := by simpa [← hother] using hA
    have hle := (hm i).2 A _ hsub
    rw [hzero] at hle
    exact (not_lt_of_ge hle) hpos
  have hpoolLt : pool < 64 := Nat.or_lt_two_pow (n := 6) (bundleMask_lt _) (bundleMask_lt _)
  have hsplit : CanSplit v i pool := mask_split v hm i hpoolLt (hpool.symm ▸ hA) hpos
    (hpool.symm ▸ hcompl)
  have hc : cutMasks pool ≠ [] := by
    intro hempty
    obtain ⟨part, hpart, _⟩ := hsplit
    simp [hempty] at hpart
  apply sat_of_literal (literal := (.bad i own pool, true))
  · apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange i, List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
    simp [violation, own, other, pool, hij, hotherNZ, hc]
  · apply truth_true.mpr
    change ¬Positive v i own ∧ CanSplit v i pool
    exact ⟨by simp [Positive, hown, hzero], hsplit⟩

end BinaryPMMS
