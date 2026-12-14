import Target

namespace BinaryPMMS

open WeakMonotonePMMS

def bundleSet (mask : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter fun i => mask.testBit i.val

def bundleMask (bundle : Finset (Fin 6)) : ℕ :=
  ∑ i ∈ bundle, 2 ^ i.val

theorem mem_bundleSet {i : Fin 6} {mask : ℕ} :
    i ∈ bundleSet mask ↔ mask.testBit i.val := by simp [bundleSet]

theorem empty_bundleSet : bundleSet 0 = ∅ := by
  ext i
  simp [mem_bundleSet]

theorem bundleSet_mask (S : Finset (Fin 6)) : bundleSet (bundleMask S) = S := by
  have hs : bundleMask S = ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i := by
    simp [bundleMask, Finset.sum_map]
  ext i
  rw [mem_bundleSet, hs, ← Nat.mem_bitIndices, ← List.mem_toFinset,
      Finset.toFinset_bitIndices_sum_two_pow]
  simp [Fin.valEmbedding]

theorem bundleMask_lt (S : Finset (Fin 6)) : bundleMask S < 64 := by
  have h : bundleMask S ≤ bundleMask (Finset.univ : Finset (Fin 6)) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hfull : bundleMask (Finset.univ : Finset (Fin 6)) = 63 := by decide +kernel
  omega

theorem bundleSet_or (l r : ℕ) :
    bundleSet (l ||| r) = bundleSet l ∪ bundleSet r := by
  ext i
  simp [mem_bundleSet]

theorem bundleSet_and (l r : ℕ) :
    bundleSet (l &&& r) = bundleSet l ∩ bundleSet r := by
  ext i
  simp [mem_bundleSet]

theorem bundleSet_le {l r : ℕ} (h : l &&& r = l) : bundleSet l ⊆ bundleSet r := by
  intro i hi
  have hh : (l.testBit i.val && r.testBit i.val) = l.testBit i.val := by
    simpa only [Nat.testBit_and] using congrArg (fun m : ℕ => m.testBit i.val) h
  rw [mem_bundleSet] at hi ⊢
  simpa [hi] using hh

theorem bundleSet_unique {l r : ℕ} (hl : l < 64) (hr : r < 64)
    (h : bundleSet l = bundleSet r) : l = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · have hmem := Finset.ext_iff.mp h ⟨i, hi⟩
    simp [mem_bundleSet] at hmem
    exact hmem
  · have ht : 64 ≤ (2 : ℕ)^i := by
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 6 ≤ i)
    rw [Nat.testBit_lt_two_pow (hl.trans_le ht), Nat.testBit_lt_two_pow (hr.trans_le ht)]

theorem bundleSet_diff {l r : ℕ} (h : l &&& r = l) :
    bundleSet (r ^^^ l) = bundleSet r \ bundleSet l := by
  have hsub := bundleSet_le h
  ext i
  simp only [mem_bundleSet, Finset.mem_sdiff, Nat.testBit_xor]
  have ih (hl : l.testBit i.val = true) : r.testBit i.val = true := by
    simpa only [mem_bundleSet] using hsub (show i ∈ bundleSet l by exact mem_bundleSet.mpr hl)
  cases hl : l.testBit i.val <;> simp [hl, ih]

theorem and_eq_of_bundleSet_le {l r : ℕ} (hl : l < 64)
    (h : bundleSet l ⊆ bundleSet r) : l &&& r = l :=
  bundleSet_unique (Nat.and_le_left.trans_lt hl) hl
    (by rw [bundleSet_and, Finset.inter_eq_left.mpr h])

theorem xor_encode_diff {pool : ℕ} (hp : pool < 64) (A : Finset (Fin 6))
    (ha : A ⊆ bundleSet pool) : pool ^^^ bundleMask A = bundleMask (bundleSet pool \ A) := by
  have hs : bundleSet (bundleMask A) ⊆ bundleSet pool := by simpa [bundleSet_mask] using ha
  apply bundleSet_unique (Nat.xor_lt_two_pow (n := 6) hp (bundleMask_lt A)) (bundleMask_lt _)
  rw [bundleSet_diff (and_eq_of_bundleSet_le (bundleMask_lt A) hs), bundleSet_mask, bundleSet_mask]

end BinaryPMMS
