import PMMS.BitBundles
import PMMS.Propositional

namespace BinaryPMMS

open WeakMonotonePMMS

inductive Atom where
  | value (i : Fin 3) (bundle : ℕ)
  | cut (i : Fin 3) (left right : ℕ)
  | pool (i : Fin 3) (pool : ℕ)
  | bad (i : Fin 3) (own pool : ℕ)

def cutMasks (pool : ℕ) : List ℕ :=
  ((List.range 64).reverse).filter fun left =>
    decide (left ≠ 0 ∧ left < pool ^^^ left ∧ left &&& pool = left)

def Positive (v : Profile 3 6) (i : Fin 3) (s : ℕ) : Prop := 0 < v i (bundleSet s)

def CanSplit (v : Profile 3 6) (i : Fin 3) (pool : ℕ) : Prop :=
  ∃ left ∈ cutMasks pool, Positive v i left ∧ Positive v i (pool ^^^ left)

def Meaning (v : Profile 3 6) : Atom → Prop
  | .value i s => Positive v i s
  | .cut i l r => Positive v i l ∧ Positive v i r
  | .pool i s => CanSplit v i s
  | .bad i own pool => ¬Positive v i own ∧ CanSplit v i pool

noncomputable def truth (v : Profile 3 6) (atom : Atom) : Bool :=
  @decide (Meaning v atom) (Classical.propDecidable _)

theorem truth_true {v : Profile 3 6} {atom : Atom} : truth v atom = true ↔ Meaning v atom := by
  simp [truth]

theorem truth_false {v : Profile 3 6} {atom : Atom} :
    truth v atom = false ↔ ¬Meaning v atom := by
  simp [truth]

theorem sat_empty_value (v : Profile 3 6) (hm : NormalizedMonotone v) (i : Fin 3) :
    Sat (truth v) [(.value i 0, false)] := by
  left
  exact truth_false.mpr (by simp [Meaning, Positive, empty_bundleSet, (hm i).1])

theorem sat_mono (v : Profile 3 6) (hm : NormalizedMonotone v) (i : Fin 3) (a b : ℕ)
    (h : a &&& b = a) : Sat (truth v) [(.value i a, false), (.value i b, true)] := by
  by_cases hp : Positive v i a
  · exact Or.inr (Or.inl (truth_true.mpr (hp.trans_le ((hm i).2 _ _ (bundleSet_le h)))))
  · exact Or.inl (truth_false.mpr hp)

theorem sat_cut_left (v : Profile 3 6) (i : Fin 3) (a b : ℕ) :
    Sat (truth v) [(.cut i a b, false), (.value i a, true)] := by
  by_cases h : Positive v i a ∧ Positive v i b
  · exact Or.inr (Or.inl (truth_true.mpr h.1))
  · exact Or.inl (truth_false.mpr h)

theorem sat_cut_right (v : Profile 3 6) (i : Fin 3) (a b : ℕ) :
    Sat (truth v) [(.cut i a b, false), (.value i b, true)] := by
  by_cases h : Positive v i a ∧ Positive v i b
  · exact Or.inr (Or.inl (truth_true.mpr h.2))
  · exact Or.inl (truth_false.mpr h)

theorem sat_pool (v : Profile 3 6) (i : Fin 3) (pool : ℕ) :
    Sat (truth v) ((.pool i pool, false) ::
      (cutMasks pool).map (fun a => (.cut i a (pool ^^^ a), true))) := by
  by_cases h : CanSplit v i pool
  · obtain ⟨a, ha, hpositive⟩ := h
    exact Or.inr (sat_of_literal (List.mem_map.mpr ⟨a, ha, rfl⟩) (truth_true.mpr hpositive))
  · exact Or.inl (truth_false.mpr h)

theorem sat_bad_own (v : Profile 3 6) (i : Fin 3) (a b : ℕ) :
    Sat (truth v) [(.bad i a b, false), (.value i a, false)] := by
  by_cases h : Meaning v (.bad i a b)
  · exact Or.inr (Or.inl (truth_false.mpr h.1))
  · exact Or.inl (truth_false.mpr h)

theorem sat_bad_pool (v : Profile 3 6) (i : Fin 3) (a b : ℕ) :
    Sat (truth v) [(.bad i a b, false), (.pool i b, true)] := by
  by_cases h : Meaning v (.bad i a b)
  · exact Or.inr (Or.inl (truth_true.mpr h.2))
  · exact Or.inl (truth_false.mpr h)

theorem cutMasks_contains {pool left : ℕ} (hlt : left < 64)
    (hnz : left ≠ 0) (horder : left < pool ^^^ left)
    (hsub : left &&& pool = left) : left ∈ cutMasks pool := by
  simp [cutMasks, hlt, hnz, horder, hsub]

theorem mask_split (v : Profile 3 6) (hm : NormalizedMonotone v) (i : Fin 3)
    {pool : ℕ} (hp : pool < 64) {A : Finset (Fin 6)} (hA : A ⊆ bundleSet pool)
    (ha : 0 < v i A) (hb : 0 < v i (bundleSet pool \ A)) : CanSplit v i pool := by
  let B := bundleSet pool \ A
  let a := bundleMask A
  let b := bundleMask B
  have hB : B ⊆ bundleSet pool := Finset.sdiff_subset
  have hA' : bundleSet a = A := bundleSet_mask A
  have hB' : bundleSet b = B := bundleSet_mask B
  have hAa : a < 64 := bundleMask_lt _
  have hBb : b < 64 := bundleMask_lt _
  have hx : pool ^^^ a = b := xor_encode_diff hp A hA
  have hy : pool ^^^ b = a := by
    simpa [a, b, B, Finset.sdiff_sdiff_eq_self hA] using xor_encode_diff hp B hB
  have hzero {t : ℕ} (h : Positive v i t) : t ≠ 0 := by
    rintro rfl
    simp [Positive, empty_bundleSet, (hm i).1] at h
  have hpa : Positive v i a := by simpa only [Positive, hA'] using ha
  have hpb : Positive v i b := by simpa only [Positive, hB'] using hb
  have hne : a ≠ b := by
    intro h
    have hab : A = B := hA'.symm.trans ((congrArg bundleSet h).trans hB')
    have hnonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun hh => by
      rw [hh, (hm i).1] at ha
      exact (lt_irrefl 0) ha)
    obtain ⟨item, hi⟩ := hnonempty
    have hi' : item ∈ B := hab ▸ hi
    exact (Finset.mem_sdiff.mp hi').2 hi
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨a, cutMasks_contains hAa (hzero hpa) (hx ▸ h)
      (and_eq_of_bundleSet_le hAa (hA'.symm ▸ hA)), hpa, ?_⟩
    rw [hx]
    exact hpb
  · refine ⟨b, cutMasks_contains hBb (hzero hpb) (hy ▸ h)
      (and_eq_of_bundleSet_le hBb (hB'.symm ▸ hB)), hpb, ?_⟩
    rw [hy]
    exact hpa

end BinaryPMMS
