import PMMS.Allocation
import PMMS.Proof03

namespace BinaryPMMS

theorem step7405 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 41), false)] := by
  classical
  by_contra hfalse
  have inv708 : truth profile.values (Atom.cut 1 2 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 41), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 41) inv708) u67

theorem step7406 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 44), false)] := by
  classical
  by_contra hfalse
  have inv729 : truth profile.values (Atom.cut 1 2 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 44), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 44) inv729) u67

theorem step7407 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 45), false)] := by
  classical
  by_contra hfalse
  have inv744 : truth profile.values (Atom.cut 1 2 45) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 45), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 45) inv744) u67

theorem step7408 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 48), false)] := by
  classical
  by_contra hfalse
  have inv755 : truth profile.values (Atom.cut 1 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 48), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 48) inv755) u67

theorem step7409 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 49), false)] := by
  classical
  by_contra hfalse
  have inv762 : truth profile.values (Atom.cut 1 2 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 49), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 49) inv762) u67

theorem step7410 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 52), false)] := by
  classical
  by_contra hfalse
  have inv783 : truth profile.values (Atom.cut 1 2 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 52), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 52) inv783) u67

theorem step7411 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 53), false)] := by
  classical
  by_contra hfalse
  have inv798 : truth profile.values (Atom.cut 1 2 53) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 53), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 53) inv798) u67

theorem step7412 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 56), false)] := by
  classical
  by_contra hfalse
  have inv819 : truth profile.values (Atom.cut 1 2 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 56), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 56) inv819) u67

theorem step7413 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 57), false)] := by
  classical
  by_contra hfalse
  have inv834 : truth profile.values (Atom.cut 1 2 57) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 57), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 57) inv834) u67

theorem step7414 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 60), false)] := by
  classical
  by_contra hfalse
  have inv875 : truth profile.values (Atom.cut 1 2 60) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 60), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 60) inv875) u67

theorem step7416 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 3), false)] := by
  classical
  by_contra hfalse
  have inv552 : truth profile.values (Atom.pool 1 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 3), false)) (List.Mem.head _) h)
  have u551 : truth profile.values (Atom.cut 1 1 2) = false :=
    forceHead (step7385 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 3) inv552) u551

theorem step7417 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 6), false)] := by
  classical
  by_contra hfalse
  have inv556 : truth profile.values (Atom.pool 1 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 6), false)) (List.Mem.head _) h)
  have u555 : truth profile.values (Atom.cut 1 2 4) = false :=
    forceHead (step7386 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 6) inv556) u555

theorem step7418 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 10), false)] := by
  classical
  by_contra hfalse
  have inv564 : truth profile.values (Atom.pool 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 10), false)) (List.Mem.head _) h)
  have u563 : truth profile.values (Atom.cut 1 2 8) = false :=
    forceHead (step7388 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 10) inv564) u563

theorem step7419 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 18), false)] := by
  classical
  by_contra hfalse
  have inv590 : truth profile.values (Atom.pool 1 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 18), false)) (List.Mem.head _) h)
  have u589 : truth profile.values (Atom.cut 1 2 16) = false :=
    forceHead (step7392 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 18) inv590) u589

theorem step7420 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 34), false)] := by
  classical
  by_contra hfalse
  have inv670 : truth profile.values (Atom.pool 1 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 34), false)) (List.Mem.head _) h)
  have u669 : truth profile.values (Atom.cut 1 2 32) = false :=
    forceHead (step7400 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 34) inv670) u669

theorem step7421 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 3), false)] := by
  classical
  by_contra hfalse
  have inv1613 : truth profile.values (Atom.bad 1 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 3), false)) (List.Mem.head _) h)
  have u552 : truth profile.values (Atom.pool 1 3) = false :=
    forceHead (step7416 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 3) inv1613) u552

theorem step7423 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 1 3), false)] := by
  classical
  by_contra hfalse
  have inv2664 : truth profile.values (Atom.bad 1 1 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 1 3), false)) (List.Mem.head _) h)
  have u552 : truth profile.values (Atom.pool 1 3) = false :=
    forceHead (step7416 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 1 3) inv2664) u552

theorem step7425 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 4 6), false)] := by
  classical
  by_contra hfalse
  have inv2168 : truth profile.values (Atom.bad 1 4 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 6), false)) (List.Mem.head _) h)
  have u556 : truth profile.values (Atom.pool 1 6) = false :=
    forceHead (step7417 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 4 6) inv2168) u556

theorem step7426 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 6), false)] := by
  classical
  by_contra hfalse
  have inv2276 : truth profile.values (Atom.bad 1 0 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 6), false)) (List.Mem.head _) h)
  have u556 : truth profile.values (Atom.pool 1 6) = false :=
    forceHead (step7417 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 6) inv2276) u556

theorem step7428 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 8 10), false)] := by
  classical
  by_contra hfalse
  have inv2100 : truth profile.values (Atom.bad 1 8 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 10), false)) (List.Mem.head _) h)
  have u564 : truth profile.values (Atom.pool 1 10) = false :=
    forceHead (step7418 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 8 10) inv2100) u564

theorem step7431 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 16 18), false)] := by
  classical
  by_contra hfalse
  have inv2078 : truth profile.values (Atom.bad 1 16 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 18), false)) (List.Mem.head _) h)
  have u590 : truth profile.values (Atom.pool 1 18) = false :=
    forceHead (step7419 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 16 18) inv2078) u590

theorem step7432 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 18), false)] := by
  classical
  by_contra hfalse
  have inv2090 : truth profile.values (Atom.bad 1 0 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 18), false)) (List.Mem.head _) h)
  have u590 : truth profile.values (Atom.pool 1 18) = false :=
    forceHead (step7419 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 18) inv2090) u590

theorem step7434 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 32 34), false)] := by
  classical
  by_contra hfalse
  have inv2071 : truth profile.values (Atom.bad 1 32 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 32 34), false)) (List.Mem.head _) h)
  have u670 : truth profile.values (Atom.pool 1 34) = false :=
    forceHead (step7420 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 32 34) inv2071) u670

theorem step7435 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 34), false)] := by
  classical
  by_contra hfalse
  have inv2075 : truth profile.values (Atom.bad 1 0 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 34), false)) (List.Mem.head _) h)
  have u670 : truth profile.values (Atom.pool 1 34) = false :=
    forceHead (step7420 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 34) inv2075) u670

theorem step7436 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 1), false), ((Atom.value 0 54), false), ((Atom.value 2 8), false)] := by
  classical
  by_contra hfalse
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.head _) h)
  have inv55 : truth profile.values (Atom.value 0 54) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 54), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv137 : truth profile.values (Atom.value 2 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 8), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2431 : truth profile.values (Atom.bad 0 54 62) = false :=
    forceHead (sat_bad_own profile.values 0 54 62) (fun tail => stripKnown (tail) inv55)
  have u2430 : truth profile.values (Atom.bad 0 54 55) = false :=
    forceHead (sat_bad_own profile.values 0 54 55) (fun tail => stripKnown (tail) inv55)
  have u1881 : truth profile.values (Atom.bad 2 8 62) = false :=
    forceHead (sat_bad_own profile.values 2 8 62) (fun tail => stripKnown (tail) inv137)
  have u1880 : truth profile.values (Atom.bad 2 8 9) = false :=
    forceHead (sat_bad_own profile.values 2 8 9) (fun tail => stripKnown (tail) inv137)
  have u2432 : truth profile.values (Atom.bad 1 1 55) = false :=
    forceHead (sat_bad_own profile.values 1 1 55) (fun tail => stripKnown (tail) inv66)
  have u2433 : truth profile.values (Atom.bad 1 1 9) = false :=
    forceHead (sat_bad_own profile.values 1 1 9) (fun tail => stripKnown (tail) inv66)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 55) u2430) u2431) u2432) u2433) u1881) u1880

theorem step7437 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 50), true), ((Atom.pool 1 54), false), ((Atom.cut 1 22 32), true), ((Atom.cut 1 20 34), true)] := by
  classical
  by_contra hfalse
  have inv115 : truth profile.values (Atom.value 1 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 50), true)) (List.Mem.head _) h)
  have inv784 : truth profile.values (Atom.pool 1 54) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 54), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv777 : truth profile.values (Atom.cut 1 22 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 22 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv778 : truth profile.values (Atom.cut 1 20 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u783 : truth profile.values (Atom.cut 1 2 52) = false :=
    forceHead (step7410 profile) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u782 : truth profile.values (Atom.cut 1 4 50) = false :=
    forceHead (sat_cut_right profile.values 1 4 50) (fun tail => stripKnown (tail) inv115)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u779 : truth profile.values (Atom.cut 1 18 36) = false :=
    forceHead (sat_cut_left profile.values 1 18 36) (fun tail => stripKnown (tail) u83)
  have u781 : truth profile.values (Atom.cut 1 6 48) = false :=
    forceHead (sat_cut_right profile.values 1 6 48) (fun tail => stripKnown (tail) u113)
  have u780 : truth profile.values (Atom.cut 1 16 38) = false :=
    forceHead (sat_cut_left profile.values 1 16 38) (fun tail => stripKnown (tail) u81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 54) inv784) inv777) inv778) u779) u780) u781) u782) u783

theorem step7442 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), false), ((Atom.bad 0 2 38), true), ((Atom.bad 0 2 6), true), ((Atom.value 1 34), true), ((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), false)) (List.Mem.head _) h)
  have inv2615 : truth profile.values (Atom.bad 0 2 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 38), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 6), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u701 : truth profile.values (Atom.cut 1 2 40) = false :=
    forceHead (step7404 profile) (fun tail => tail)
  have u2078 : truth profile.values (Atom.bad 1 16 18) = false :=
    forceHead (step7431 profile) (fun tail => tail)
  have u2100 : truth profile.values (Atom.bad 1 8 10) = false :=
    forceHead (step7428 profile) (fun tail => tail)
  have u2168 : truth profile.values (Atom.bad 1 4 6) = false :=
    forceHead (step7425 profile) (fun tail => tail)
  have u1613 : truth profile.values (Atom.bad 1 0 3) = false :=
    forceHead (step7421 profile) (fun tail => tail)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_right profile.values 1 8 34) (fun tail => stripKnown (tail) inv99)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (sat_cut_right profile.values 1 10 32) (fun tail => stripKnown (tail) u97)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (sat_pool profile.values 1 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u699) u700) u701)
  have u2104 : truth profile.values (Atom.bad 1 40 42) = false :=
    forceHead (sat_bad_pool profile.values 1 40 42) (fun tail => stripKnown (tail) u702)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) inv99)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u2082 : truth profile.values (Atom.bad 1 48 50) = false :=
    forceHead (sat_bad_pool profile.values 1 48 50) (fun tail => stripKnown (tail) u756)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_right profile.values 1 6 32) (fun tail => stripKnown (tail) u97)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) inv99)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u2172 : truth profile.values (Atom.bad 1 36 38) = false :=
    forceHead (sat_bad_pool profile.values 1 36 38) (fun tail => stripKnown (tail) u684)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (sat_cut_right profile.values 1 28 32) (fun tail => stripKnown (tail) u97)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 9 (by decide)) u137) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 25 (by decide)) u138) (fun tail => tail)
  have u186 : truth profile.values (Atom.value 2 57) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 25 57 (by decide)) u154) (fun tail => tail)
  have u3132 : truth profile.values (Atom.bad 2 57 61) = false :=
    forceHead (sat_bad_own profile.values 2 57 61) (fun tail => stripKnown (tail) u186)
  have u3131 : truth profile.values (Atom.bad 2 57 59) = false :=
    forceHead (sat_bad_own profile.values 2 57 59) (fun tail => stripKnown (tail) u186)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 8 20) inv990) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 21 (by decide)) u149) (fun tail => tail)
  have u182 : truth profile.values (Atom.value 2 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 21 53 (by decide)) u150) (fun tail => tail)
  have u3164 : truth profile.values (Atom.bad 2 53 61) = false :=
    forceHead (sat_bad_own profile.values 2 53 61) (fun tail => stripKnown (tail) u182)
  have u3163 : truth profile.values (Atom.bad 2 53 55) = false :=
    forceHead (sat_bad_own profile.values 2 53 55) (fun tail => stripKnown (tail) u182)
  have u3130 : truth profile.values (Atom.bad 2 25 61) = false :=
    forceHead (sat_bad_own profile.values 2 25 61) (fun tail => stripKnown (tail) u154)
  have u3129 : truth profile.values (Atom.bad 2 25 27) = false :=
    forceHead (sat_bad_own profile.values 2 25 27) (fun tail => stripKnown (tail) u154)
  have u3162 : truth profile.values (Atom.bad 2 21 61) = false :=
    forceHead (sat_bad_own profile.values 2 21 61) (fun tail => stripKnown (tail) u150)
  have u3161 : truth profile.values (Atom.bad 2 21 23) = false :=
    forceHead (sat_bad_own profile.values 2 21 23) (fun tail => stripKnown (tail) u150)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 28 60 (by decide)) u157) (fun tail => tail)
  have u1615 : truth profile.values (Atom.bad 2 60 63) = false :=
    forceHead (sat_bad_own profile.values 2 60 63) (fun tail => stripKnown (tail) u189)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u174 : truth profile.values (Atom.value 2 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 45 (by decide)) u142) (fun tail => tail)
  have u3174 : truth profile.values (Atom.bad 2 45 61) = false :=
    forceHead (sat_bad_own profile.values 2 45 61) (fun tail => stripKnown (tail) u174)
  have u3173 : truth profile.values (Atom.bad 2 45 47) = false :=
    forceHead (sat_bad_own profile.values 2 45 47) (fun tail => stripKnown (tail) u174)
  have u3172 : truth profile.values (Atom.bad 2 13 61) = false :=
    forceHead (sat_bad_own profile.values 2 13 61) (fun tail => stripKnown (tail) u142)
  have u3171 : truth profile.values (Atom.bad 2 13 15) = false :=
    forceHead (sat_bad_own profile.values 2 13 15) (fun tail => stripKnown (tail) u142)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 3 (by decide)) inv3) (fun tail => tail)
  have u2514 : truth profile.values (Atom.bad 0 2 47) = false :=
    forceHead (sat_bad_own profile.values 0 2 47) (fun tail => stripKnown (tail) inv3)
  have u2515 : truth profile.values (Atom.bad 0 2 18) = false :=
    forceHead (sat_bad_own profile.values 0 2 18) (fun tail => stripKnown (tail) inv3)
  have u2518 : truth profile.values (Atom.bad 0 2 15) = false :=
    forceHead (sat_bad_own profile.values 0 2 15) (fun tail => stripKnown (tail) inv3)
  have u2519 : truth profile.values (Atom.bad 0 2 50) = false :=
    forceHead (sat_bad_own profile.values 0 2 50) (fun tail => stripKnown (tail) inv3)
  have u2538 : truth profile.values (Atom.bad 0 2 55) = false :=
    forceHead (sat_bad_own profile.values 0 2 55) (fun tail => stripKnown (tail) inv3)
  have u2539 : truth profile.values (Atom.bad 0 2 10) = false :=
    forceHead (sat_bad_own profile.values 0 2 10) (fun tail => stripKnown (tail) inv3)
  have u2542 : truth profile.values (Atom.bad 0 2 23) = false :=
    forceHead (sat_bad_own profile.values 0 2 23) (fun tail => stripKnown (tail) inv3)
  have u2543 : truth profile.values (Atom.bad 0 2 42) = false :=
    forceHead (sat_bad_own profile.values 0 2 42) (fun tail => stripKnown (tail) inv3)
  have u2610 : truth profile.values (Atom.bad 0 2 59) = false :=
    forceHead (sat_bad_own profile.values 0 2 59) (fun tail => stripKnown (tail) inv3)
  have u2614 : truth profile.values (Atom.bad 0 2 27) = false :=
    forceHead (sat_bad_own profile.values 0 2 27) (fun tail => stripKnown (tail) inv3)
  have u1435 : truth profile.values (Atom.bad 0 3 63) = false :=
    forceHead (sat_bad_own profile.values 0 3 63) (fun tail => stripKnown (tail) u4)
  have u2077 : truth profile.values (Atom.bad 1 16 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 641) u2515) u2514) u2078) (fun tail => stripKnown (stripKnown (tail) u3173) u3174)
  have u2081 : truth profile.values (Atom.bad 1 48 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 398) u2519) u2518) u2082) (fun tail => stripKnown (stripKnown (tail) u3171) u3172)
  have u2099 : truth profile.values (Atom.bad 1 8 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 695) u2539) u2538) u2100) (fun tail => stripKnown (stripKnown (tail) u3163) u3164)
  have u2103 : truth profile.values (Atom.bad 1 40 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 452) u2543) u2542) u2104) (fun tail => stripKnown (stripKnown (tail) u3161) u3162)
  have u2167 : truth profile.values (Atom.bad 1 4 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 713) inv2611) u2610) u2168) (fun tail => stripKnown (stripKnown (tail) u3131) u3132)
  have u2171 : truth profile.values (Atom.bad 1 36 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 470) inv2615) u2614) u2172) (fun tail => stripKnown (stripKnown (tail) u3129) u3130)
  have u1614 : truth profile.values (Atom.bad 1 0 60) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 720) u1435) u1613) (fun tail => stripKnown (tail) u1615)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 61) u2077) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 61) u2081) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 61) u2099) (fun tail => tail)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 40 61) u2103) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 4 61) u2167) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 36 61) u2171) (fun tail => tail)
  have u844 : truth profile.values (Atom.pool 1 60) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 60) u1614) (fun tail => tail)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_right profile.values 1 12 48) (fun tail => stripKnown (tail) u113)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_right profile.values 1 20 40) (fun tail => stripKnown (tail) u105)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) u69)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_right profile.values 1 24 36) (fun tail => stripKnown (tail) u101)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 60) u844) u837) u838) u839) u840) u841) u842) u843

theorem step7443 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 34), false), ((Atom.pool 1 28), false), ((Atom.bad 0 34 38), true), ((Atom.value 1 34), true), ((Atom.cut 2 8 20), false), ((Atom.value 2 13), false)] := by
  classical
  by_contra hfalse
  have inv35 : truth profile.values (Atom.value 0 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), false)) (List.Mem.head _) h)
  have inv634 : truth profile.values (Atom.pool 1 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 28), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2607 : truth profile.values (Atom.bad 0 34 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 34 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv142 : truth profile.values (Atom.value 2 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 13), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u701 : truth profile.values (Atom.cut 1 2 40) = false :=
    forceHead (step7404 profile) (fun tail => tail)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_right profile.values 1 8 34) (fun tail => stripKnown (tail) inv99)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (sat_cut_right profile.values 1 10 32) (fun tail => stripKnown (tail) u97)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (sat_pool profile.values 1 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u699) u700) u701)
  have u2108 : truth profile.values (Atom.bad 1 8 42) = false :=
    forceHead (sat_bad_pool profile.values 1 8 42) (fun tail => stripKnown (tail) u702)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) inv99)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u2086 : truth profile.values (Atom.bad 1 16 50) = false :=
    forceHead (sat_bad_pool profile.values 1 16 50) (fun tail => stripKnown (tail) u756)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_right profile.values 1 6 32) (fun tail => stripKnown (tail) u97)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) inv99)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u2176 : truth profile.values (Atom.bad 1 4 38) = false :=
    forceHead (sat_bad_pool profile.values 1 4 38) (fun tail => stripKnown (tail) u684)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 9 (by decide)) u137) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 25 (by decide)) u138) (fun tail => tail)
  have u3128 : truth profile.values (Atom.bad 2 25 29) = false :=
    forceHead (sat_bad_own profile.values 2 25 29) (fun tail => stripKnown (tail) u154)
  have u3127 : truth profile.values (Atom.bad 2 25 59) = false :=
    forceHead (sat_bad_own profile.values 2 25 59) (fun tail => stripKnown (tail) u154)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 8 20) inv990) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 21 (by decide)) u149) (fun tail => tail)
  have u3160 : truth profile.values (Atom.bad 2 21 29) = false :=
    forceHead (sat_bad_own profile.values 2 21 29) (fun tail => stripKnown (tail) u150)
  have u3159 : truth profile.values (Atom.bad 2 21 55) = false :=
    forceHead (sat_bad_own profile.values 2 21 55) (fun tail => stripKnown (tail) u150)
  have u3170 : truth profile.values (Atom.bad 2 13 29) = false :=
    forceHead (sat_bad_own profile.values 2 13 29) (fun tail => stripKnown (tail) inv142)
  have u3169 : truth profile.values (Atom.bad 2 13 47) = false :=
    forceHead (sat_bad_own profile.values 2 13 47) (fun tail => stripKnown (tail) inv142)
  have u2510 : truth profile.values (Atom.bad 0 34 47) = false :=
    forceHead (sat_bad_own profile.values 0 34 47) (fun tail => stripKnown (tail) inv35)
  have u2511 : truth profile.values (Atom.bad 0 34 50) = false :=
    forceHead (sat_bad_own profile.values 0 34 50) (fun tail => stripKnown (tail) inv35)
  have u2534 : truth profile.values (Atom.bad 0 34 55) = false :=
    forceHead (sat_bad_own profile.values 0 34 55) (fun tail => stripKnown (tail) inv35)
  have u2535 : truth profile.values (Atom.bad 0 34 42) = false :=
    forceHead (sat_bad_own profile.values 0 34 42) (fun tail => stripKnown (tail) inv35)
  have u2606 : truth profile.values (Atom.bad 0 34 59) = false :=
    forceHead (sat_bad_own profile.values 0 34 59) (fun tail => stripKnown (tail) inv35)
  have u2085 : truth profile.values (Atom.bad 1 16 29) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 155) u2511) u2510) u2086) (fun tail => stripKnown (stripKnown (tail) u3169) u3170)
  have u2107 : truth profile.values (Atom.bad 1 8 29) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 209) u2535) u2534) u2108) (fun tail => stripKnown (stripKnown (tail) u3159) u3160)
  have u2175 : truth profile.values (Atom.bad 1 4 29) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 227) inv2607) u2606) u2176) (fun tail => stripKnown (stripKnown (tail) u3127) u3128)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 29) u2085) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 29) u2107) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 4 29) u2175) (fun tail => tail)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u632 : truth profile.values (Atom.cut 1 8 20) = false :=
    forceHead (sat_cut_left profile.values 1 8 20) (fun tail => stripKnown (tail) u73)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_left profile.values 1 4 24) (fun tail => stripKnown (tail) u69)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 28) inv634) u631) u632) u633

theorem step7444 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 5), false), ((Atom.value 1 50), false), ((Atom.value 2 8), false)] := by
  classical
  by_contra hfalse
  have inv6 : truth profile.values (Atom.value 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 5), false)) (List.Mem.head _) h)
  have inv115 : truth profile.values (Atom.value 1 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 50), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv137 : truth profile.values (Atom.value 2 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 8), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1734 : truth profile.values (Atom.bad 1 50 58) = false :=
    forceHead (sat_bad_own profile.values 1 50 58) (fun tail => stripKnown (tail) inv115)
  have u1733 : truth profile.values (Atom.bad 1 50 55) = false :=
    forceHead (sat_bad_own profile.values 1 50 55) (fun tail => stripKnown (tail) inv115)
  have u1736 : truth profile.values (Atom.bad 2 8 58) = false :=
    forceHead (sat_bad_own profile.values 2 8 58) (fun tail => stripKnown (tail) inv137)
  have u1735 : truth profile.values (Atom.bad 2 8 13) = false :=
    forceHead (sat_bad_own profile.values 2 8 13) (fun tail => stripKnown (tail) inv137)
  have u1731 : truth profile.values (Atom.bad 0 5 55) = false :=
    forceHead (sat_bad_own profile.values 0 5 55) (fun tail => stripKnown (tail) inv6)
  have u1732 : truth profile.values (Atom.bad 0 5 13) = false :=
    forceHead (sat_bad_own profile.values 0 5 13) (fun tail => stripKnown (tail) inv6)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 381) u1731) u1732) u1733) u1734) u1735) u1736

theorem step7446 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 4), false), ((Atom.value 0 16), false), ((Atom.value 2 43), false)] := by
  classical
  by_contra hfalse
  have inv69 : truth profile.values (Atom.value 1 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), false)) (List.Mem.head _) h)
  have inv17 : truth profile.values (Atom.value 0 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 16), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv172 : truth profile.values (Atom.value 2 43) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 43), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2841 : truth profile.values (Atom.bad 0 16 20) = false :=
    forceHead (sat_bad_own profile.values 0 16 20) (fun tail => stripKnown (tail) inv17)
  have u2840 : truth profile.values (Atom.bad 0 16 59) = false :=
    forceHead (sat_bad_own profile.values 0 16 59) (fun tail => stripKnown (tail) inv17)
  have u3220 : truth profile.values (Atom.bad 2 43 59) = false :=
    forceHead (sat_bad_own profile.values 2 43 59) (fun tail => stripKnown (tail) inv172)
  have u3219 : truth profile.values (Atom.bad 2 43 47) = false :=
    forceHead (sat_bad_own profile.values 2 43 47) (fun tail => stripKnown (tail) inv172)
  have u1401 : truth profile.values (Atom.bad 1 4 47) = false :=
    forceHead (sat_bad_own profile.values 1 4 47) (fun tail => stripKnown (tail) inv69)
  have u1402 : truth profile.values (Atom.bad 1 4 20) = false :=
    forceHead (sat_bad_own profile.values 1 4 20) (fun tail => stripKnown (tail) inv69)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 557) u2841) u2840) u1402) u1401) u3220) u3219

theorem step7447 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 16), false), ((Atom.value 0 20), false), ((Atom.value 2 8), false), ((Atom.bad 2 13 63), true)] := by
  classical
  by_contra hfalse
  have inv17 : truth profile.values (Atom.value 0 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 16), false)) (List.Mem.head _) h)
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv137 : truth profile.values (Atom.value 2 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 8), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 13 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 22 (by decide)) inv21) (fun tail => tail)
  have u55 : truth profile.values (Atom.value 0 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 22 54 (by decide)) u23) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7436 profile) (fun tail => stripKnown (stripKnown (tail) u55) inv137)
  have u573 : truth profile.values (Atom.cut 1 1 12) = false :=
    forceHead (sat_cut_left profile.values 1 1 12) (fun tail => stripKnown (tail) u66)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 9 (by decide)) inv137) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (stripKnown (step7369 profile) u138) inv21) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) u99)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u139 : truth profile.values (Atom.value 2 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 10 (by decide)) inv137) (fun tail => tail)
  have u171 : truth profile.values (Atom.value 2 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 10 42 (by decide)) u139) (fun tail => tail)
  have u2156 : truth profile.values (Atom.bad 2 42 58) = false :=
    forceHead (sat_bad_own profile.values 2 42 58) (fun tail => stripKnown (tail) u171)
  have u2155 : truth profile.values (Atom.bad 2 42 47) = false :=
    forceHead (sat_bad_own profile.values 2 42 47) (fun tail => stripKnown (tail) u171)
  have u140 : truth profile.values (Atom.value 2 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 11 (by decide)) u138) (fun tail => tail)
  have u172 : truth profile.values (Atom.value 2 43) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 11 43 (by decide)) u140) (fun tail => tail)
  have u19 : truth profile.values (Atom.value 0 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 16 18 (by decide)) inv17) (fun tail => tail)
  have u2966 : truth profile.values (Atom.bad 0 16 21) = false :=
    forceHead (sat_bad_own profile.values 0 16 21) (fun tail => stripKnown (tail) inv17)
  have u2967 : truth profile.values (Atom.bad 0 16 58) = false :=
    forceHead (sat_bad_own profile.values 0 16 58) (fun tail => stripKnown (tail) inv17)
  have u51 : truth profile.values (Atom.value 0 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 18 50 (by decide)) u19) (fun tail => tail)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    forceHead (sat_bad_own profile.values 0 50 63) (fun tail => stripKnown (tail) u51)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 74) u2494) u2097) (fun tail => stripKnown (tail) inv3165)
  have u574 : truth profile.values (Atom.pool 1 13) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 13) u2096) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step7446 profile) (fun tail => stripKnown (stripKnown (tail) inv17) u172)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_left profile.values 1 4 9) (fun tail => stripKnown (tail) u69)
  have u571 : truth profile.values (Atom.cut 1 5 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 1 13) u574) (fun tail => stripKnown (stripKnown (tail) u572) u573)
  have u70 : truth profile.values (Atom.value 1 5) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 5 8) u571) (fun tail => tail)
  have u2484 : truth profile.values (Atom.bad 1 5 47) = false :=
    forceHead (sat_bad_own profile.values 1 5 47) (fun tail => stripKnown (tail) u70)
  have u2485 : truth profile.values (Atom.bad 1 5 21) = false :=
    forceHead (sat_bad_own profile.values 1 5 21) (fun tail => stripKnown (tail) u70)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 556) u2966) u2967) u2485) u2484) u2156) u2155

theorem step7448 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), false), ((Atom.value 0 20), false), ((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), false)) (List.Mem.head _) h)
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 9 (by decide)) u137) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (stripKnown (step7369 profile) u138) inv21) (fun tail => tail)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    forceHead (sat_bad_own profile.values 2 9 63) (fun tail => stripKnown (tail) u138)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 22 (by decide)) inv21) (fun tail => tail)
  have u55 : truth profile.values (Atom.value 0 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 22 54 (by decide)) u23) (fun tail => tail)
  have u2402 : truth profile.values (Atom.bad 0 54 63) = false :=
    forceHead (sat_bad_own profile.values 0 54 63) (fun tail => stripKnown (tail) u55)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7436 profile) (fun tail => stripKnown (stripKnown (tail) u55) u137)
  have u561 : truth profile.values (Atom.cut 1 1 8) = false :=
    forceHead (sat_cut_left profile.values 1 1 8) (fun tail => stripKnown (tail) u66)
  have u562 : truth profile.values (Atom.pool 1 9) = false :=
    forceHead (sat_pool profile.values 1 9) (fun tail => stripKnown (tail) u561)
  have u2304 : truth profile.values (Atom.bad 1 0 9) = false :=
    forceHead (sat_bad_pool profile.values 1 0 9) (fun tail => stripKnown (tail) u562)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 56) u2402) (fun tail => stripKnown (stripKnown (tail) u2304) u3065)
  have u784 : truth profile.values (Atom.pool 1 54) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 54) u2305) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7437 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u784) u777) u778)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7444 profile) (fun tail => stripKnown (stripKnown (tail) u115) u137)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u197 : truth profile.values (Atom.cut 0 2 4) = false :=
    forceHead (sat_cut_right profile.values 0 2 4) (fun tail => stripKnown (tail) u5)
  have u198 : truth profile.values (Atom.pool 0 6) = false :=
    forceHead (sat_pool profile.values 0 6) (fun tail => stripKnown (tail) u197)
  have u2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    forceHead (sat_bad_pool profile.values 0 2 6) (fun tail => stripKnown (tail) u198)
  have u2615 : truth profile.values (Atom.bad 0 2 38) = false :=
    forceHead (sat_bad_own profile.values 0 2 38) (fun tail => stripKnown (tail) inv3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7442 profile) inv3) u2615) u2611) u99) inv990) inv141

end BinaryPMMS
