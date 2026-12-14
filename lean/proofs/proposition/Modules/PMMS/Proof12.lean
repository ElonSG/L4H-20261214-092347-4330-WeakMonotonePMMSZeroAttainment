import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof03
import PMMS.Proof04
import PMMS.Proof05
import PMMS.Proof06
import PMMS.Proof07
import PMMS.Proof09
import PMMS.Proof10
import PMMS.Proof11

namespace BinaryPMMS

theorem step7734 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 54), false)] := by
  classical
  by_contra hfalse
  have inv799 : truth profile.values (Atom.cut 1 1 54) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 54), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 54) inv799) u66

theorem step7735 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 56), false)] := by
  classical
  by_contra hfalse
  have inv811 : truth profile.values (Atom.cut 1 1 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 56), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 56) inv811) u66

theorem step7736 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 58), false)] := by
  classical
  by_contra hfalse
  have inv835 : truth profile.values (Atom.cut 1 1 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 58), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 58) inv835) u66

theorem step7737 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 60), false)] := by
  classical
  by_contra hfalse
  have inv859 : truth profile.values (Atom.cut 1 1 60) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 60), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 60) inv859) u66

theorem step7739 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 5), false)] := by
  classical
  by_contra hfalse
  have inv554 : truth profile.values (Atom.pool 1 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 5), false)) (List.Mem.head _) h)
  have u553 : truth profile.values (Atom.cut 1 1 4) = false :=
    forceHead (step7709 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 5) inv554) u553

theorem step7740 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 9), false)] := by
  classical
  by_contra hfalse
  have inv562 : truth profile.values (Atom.pool 1 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 9), false)) (List.Mem.head _) h)
  have u561 : truth profile.values (Atom.cut 1 1 8) = false :=
    forceHead (step7711 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 9) inv562) u561

theorem step7741 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 17), false)] := by
  classical
  by_contra hfalse
  have inv588 : truth profile.values (Atom.pool 1 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 17), false)) (List.Mem.head _) h)
  have u587 : truth profile.values (Atom.cut 1 1 16) = false :=
    forceHead (step7715 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 17) inv588) u587

theorem step7742 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 33), false)] := by
  classical
  by_contra hfalse
  have inv668 : truth profile.values (Atom.pool 1 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 33), false)) (List.Mem.head _) h)
  have u667 : truth profile.values (Atom.cut 1 1 32) = false :=
    forceHead (step7723 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 33) inv668) u667

theorem step7743 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 5), false)] := by
  classical
  by_contra hfalse
  have inv2164 : truth profile.values (Atom.bad 1 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 5), false)) (List.Mem.head _) h)
  have u554 : truth profile.values (Atom.pool 1 5) = false :=
    forceHead (step7739 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 5) inv2164) u554

theorem step7744 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 4 5), false)] := by
  classical
  by_contra hfalse
  have inv2271 : truth profile.values (Atom.bad 1 4 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 5), false)) (List.Mem.head _) h)
  have u554 : truth profile.values (Atom.pool 1 5) = false :=
    forceHead (step7739 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 4 5) inv2271) u554

theorem step7746 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 9), false)] := by
  classical
  by_contra hfalse
  have inv2304 : truth profile.values (Atom.bad 1 0 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 9), false)) (List.Mem.head _) h)
  have u562 : truth profile.values (Atom.pool 1 9) = false :=
    forceHead (step7740 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 9) inv2304) u562

theorem step7747 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 8 9), false)] := by
  classical
  by_contra hfalse
  have inv2339 : truth profile.values (Atom.bad 1 8 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 9), false)) (List.Mem.head _) h)
  have u562 : truth profile.values (Atom.pool 1 9) = false :=
    forceHead (step7740 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 8 9) inv2339) u562

theorem step7749 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 17), false)] := by
  classical
  by_contra hfalse
  have inv2350 : truth profile.values (Atom.bad 1 0 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 17), false)) (List.Mem.head _) h)
  have u588 : truth profile.values (Atom.pool 1 17) = false :=
    forceHead (step7741 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 17) inv2350) u588

theorem step7752 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 33), false)] := by
  classical
  by_contra hfalse
  have inv2365 : truth profile.values (Atom.bad 1 0 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 33), false)) (List.Mem.head _) h)
  have u668 : truth profile.values (Atom.pool 1 33) = false :=
    forceHead (step7742 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 33) inv2365) u668

theorem step7757 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 29), true), ((Atom.bad 0 2 35), true), ((Atom.bad 2 34 63), true), ((Atom.value 2 33), false)] := by
  classical
  by_contra hfalse
  have inv94 : truth profile.values (Atom.value 1 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 29), true)) (List.Mem.head _) h)
  have inv2658 : truth profile.values (Atom.bad 0 2 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 35), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2076 : truth profile.values (Atom.bad 2 34 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 34 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u641 : truth profile.values (Atom.cut 1 1 28) = false :=
    forceHead (step7721 profile) (fun tail => tail)
  have u859 : truth profile.values (Atom.cut 1 1 60) = false :=
    forceHead (step7737 profile) (fun tail => tail)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (step7398 profile) (fun tail => tail)
  have u2075 : truth profile.values (Atom.bad 1 0 34) = false :=
    forceHead (step7435 profile) (fun tail => tail)
  have u3108 : truth profile.values (Atom.bad 2 33 61) = false :=
    forceHead (sat_bad_own profile.values 2 33 61) (fun tail => stripKnown (tail) inv162)
  have u3107 : truth profile.values (Atom.bad 2 33 35) = false :=
    forceHead (sat_bad_own profile.values 2 33 35) (fun tail => stripKnown (tail) inv162)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 13 29 (by decide)) (fun tail => stripKnown (tail) inv94)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 21 29 (by decide)) (fun tail => stripKnown (tail) inv94)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 25 29 (by decide)) (fun tail => stripKnown (tail) inv94)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 28 29 (by decide)) (fun tail => stripKnown (tail) inv94)
  have u845 : truth profile.values (Atom.cut 1 29 32) = false :=
    forceHead (sat_cut_left profile.values 1 29 32) (fun tail => stripKnown (tail) inv94)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_left profile.values 1 13 16) (fun tail => stripKnown (tail) u78)
  have u853 : truth profile.values (Atom.cut 1 13 48) = false :=
    forceHead (sat_cut_left profile.values 1 13 48) (fun tail => stripKnown (tail) u78)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_right profile.values 1 8 21) (fun tail => stripKnown (tail) u86)
  have u849 : truth profile.values (Atom.cut 1 21 40) = false :=
    forceHead (sat_cut_left profile.values 1 21 40) (fun tail => stripKnown (tail) u86)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_right profile.values 1 4 25) (fun tail => stripKnown (tail) u90)
  have u847 : truth profile.values (Atom.cut 1 25 36) = false :=
    forceHead (sat_cut_left profile.values 1 25 36) (fun tail => stripKnown (tail) u90)
  have u846 : truth profile.values (Atom.cut 1 28 33) = false :=
    forceHead (sat_cut_left profile.values 1 28 33) (fun tail => stripKnown (tail) u93)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_left profile.values 1 5 24) (fun tail => stripKnown (tail) u70)
  have u857 : truth profile.values (Atom.cut 1 5 56) = false :=
    forceHead (sat_cut_left profile.values 1 5 56) (fun tail => stripKnown (tail) u70)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_left profile.values 1 9 20) (fun tail => stripKnown (tail) u74)
  have u855 : truth profile.values (Atom.cut 1 9 52) = false :=
    forceHead (sat_cut_left profile.values 1 9 52) (fun tail => stripKnown (tail) u74)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_left profile.values 1 12 17) (fun tail => stripKnown (tail) u77)
  have u644 : truth profile.values (Atom.cut 1 12 18) = false :=
    forceHead (sat_cut_left profile.values 1 12 18) (fun tail => stripKnown (tail) u77)
  have u854 : truth profile.values (Atom.cut 1 12 49) = false :=
    forceHead (sat_cut_left profile.values 1 12 49) (fun tail => stripKnown (tail) u77)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 17 (by decide)) (fun tail => stripKnown (tail) u82)
  have u851 : truth profile.values (Atom.cut 1 17 44) = false :=
    forceHead (sat_cut_left profile.values 1 17 44) (fun tail => stripKnown (tail) u82)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_right profile.values 1 10 20) (fun tail => stripKnown (tail) u85)
  have u850 : truth profile.values (Atom.cut 1 20 41) = false :=
    forceHead (sat_cut_left profile.values 1 20 41) (fun tail => stripKnown (tail) u85)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_right profile.values 1 6 24) (fun tail => stripKnown (tail) u89)
  have u848 : truth profile.values (Atom.cut 1 24 37) = false :=
    forceHead (sat_cut_left profile.values 1 24 37) (fun tail => stripKnown (tail) u89)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_left profile.values 1 4 26) (fun tail => stripKnown (tail) u69)
  have u858 : truth profile.values (Atom.cut 1 4 57) = false :=
    forceHead (sat_cut_left profile.values 1 4 57) (fun tail => stripKnown (tail) u69)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u856 : truth profile.values (Atom.cut 1 8 53) = false :=
    forceHead (sat_cut_left profile.values 1 8 53) (fun tail => stripKnown (tail) u73)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (sat_pool profile.values 1 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u636) u637) u638) u639) u640) u641)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_right profile.values 1 14 16) (fun tail => stripKnown (tail) u81)
  have u852 : truth profile.values (Atom.cut 1 16 45) = false :=
    forceHead (sat_cut_left profile.values 1 16 45) (fun tail => stripKnown (tail) u81)
  have u860 : truth profile.values (Atom.pool 1 61) = false :=
    forceHead (sat_pool profile.values 1 61) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u845) u846) u847) u848) u849) u850) u851) u852) u853) u854) u855) u856) u857) u858) u859)
  have u2074 : truth profile.values (Atom.bad 1 0 29) = false :=
    forceHead (sat_bad_pool profile.values 1 0 29) (fun tail => stripKnown (tail) u642)
  have u650 : truth profile.values (Atom.pool 1 30) = false :=
    forceHead (sat_pool profile.values 1 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u643) u644) u645) u646) u647) u648) u649)
  have u2215 : truth profile.values (Atom.bad 1 28 61) = false :=
    forceHead (sat_bad_pool profile.values 1 28 61) (fun tail => stripKnown (tail) u860)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 492) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2074) u2075) inv2076)
  have u2216 : truth profile.values (Atom.bad 1 28 30) = false :=
    forceHead (sat_bad_pool profile.values 1 28 30) (fun tail => stripKnown (tail) u650)
  have u30 : truth profile.values (Atom.value 0 29) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 29 63) u1619) (fun tail => tail)
  have u2659 : truth profile.values (Atom.bad 0 2 30) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 605) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2658) u2216) u2215) u3107) u3108)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 28 29 (by decide)) (fun tail => stripKnown (tail) u30)
  have u292 : truth profile.values (Atom.pool 0 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 2 30) u2659) (fun tail => tail)
  exact stripKnown (stripKnown (step7286 profile) u29) u292

theorem step7759 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 12), true), ((Atom.bad 1 0 50), true), ((Atom.bad 1 0 35), true), ((Atom.pool 0 29), false), ((Atom.bad 2 35 63), true), ((Atom.bad 2 50 63), true)] := by
  classical
  by_contra hfalse
  have inv77 : truth profile.values (Atom.value 1 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 12), true)) (List.Mem.head _) h)
  have inv2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 50), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv284 : truth profile.values (Atom.pool 0 29) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 29), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 35 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 50 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u573 : truth profile.values (Atom.cut 1 1 12) = false :=
    forceHead (step7713 profile) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) inv77)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) inv77)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_left profile.values 1 12 16) (fun tail => stripKnown (tail) inv77)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7518 profile) inv77) (fun tail => stripKnown (tail) u631)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_left profile.values 1 4 9) (fun tail => stripKnown (tail) u69)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) u73)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (sat_pool profile.values 1 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u571) u572) u573)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 494) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1607) inv1606) inv3182)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 654) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2096) inv2097) inv2098)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_left profile.values 0 13 16) (fun tail => stripKnown (tail) u14)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u282 : truth profile.values (Atom.cut 0 4 25) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 29) inv284) u277) u278) u279) u280) u281) (fun tail => stripKnown (tail) u283)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 4 25) u282) u5

theorem step7761 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 35), true), ((Atom.bad 1 46 62), true), ((Atom.bad 1 46 47), true), ((Atom.bad 1 32 41), true), ((Atom.bad 1 28 62), true), ((Atom.bad 1 28 29), true), ((Atom.bad 1 28 30), true), ((Atom.bad 1 28 61), true), ((Atom.bad 1 28 63), true), ((Atom.cut 1 20 34), true), ((Atom.bad 1 26 63), true), ((Atom.cut 1 22 32), true), ((Atom.value 2 2), false), ((Atom.cut 0 5 32), true), ((Atom.value 2 1), false), ((Atom.value 2 33), false)] := by
  classical
  by_contra hfalse
  have inv316 : truth profile.values (Atom.pool 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 35), true)) (List.Mem.head _) h)
  have inv1843 : truth profile.values (Atom.bad 1 46 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 46 62), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1842 : truth profile.values (Atom.bad 1 46 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 46 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2300 : truth profile.values (Atom.bad 1 32 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 32 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2224 : truth profile.values (Atom.bad 1 28 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 28 62), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2223 : truth profile.values (Atom.bad 1 28 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 28 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2216 : truth profile.values (Atom.bad 1 28 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 28 30), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv2215 : truth profile.values (Atom.bad 1 28 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 28 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 28 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv778 : truth profile.values (Atom.cut 1 20 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 26 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv777 : truth profile.values (Atom.cut 1 22 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 22 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv319 : truth profile.values (Atom.cut 0 5 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 34 (by decide)) inv131) (fun tail => tail)
  have u2226 : truth profile.values (Atom.bad 2 34 62) = false :=
    forceHead (sat_bad_own profile.values 2 34 62) (fun tail => stripKnown (tail) u163)
  have u2225 : truth profile.values (Atom.bad 2 34 35) = false :=
    forceHead (sat_bad_own profile.values 2 34 35) (fun tail => stripKnown (tail) u163)
  have u2218 : truth profile.values (Atom.bad 2 2 30) = false :=
    forceHead (sat_bad_own profile.values 2 2 30) (fun tail => stripKnown (tail) inv131)
  have u2217 : truth profile.values (Atom.bad 2 2 35) = false :=
    forceHead (sat_bad_own profile.values 2 2 35) (fun tail => stripKnown (tail) inv131)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 9 (by decide)) inv130) (fun tail => tail)
  have u3067 : truth profile.values (Atom.bad 2 9 41) = false :=
    forceHead (sat_bad_own profile.values 2 9 41) (fun tail => stripKnown (tail) u138)
  have u3066 : truth profile.values (Atom.bad 2 9 31) = false :=
    forceHead (sat_bad_own profile.values 2 9 31) (fun tail => stripKnown (tail) u138)
  have u3038 : truth profile.values (Atom.bad 2 1 17) = false :=
    forceHead (sat_bad_own profile.values 2 1 17) (fun tail => stripKnown (tail) inv130)
  have u3037 : truth profile.values (Atom.bad 2 1 47) = false :=
    forceHead (sat_bad_own profile.values 2 1 47) (fun tail => stripKnown (tail) inv130)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 37 (by decide)) inv162) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    forceHead (sat_bad_own profile.values 2 37 63) (fun tail => stripKnown (tail) u166)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) inv162) (fun tail => tail)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u3108 : truth profile.values (Atom.bad 2 33 61) = false :=
    forceHead (sat_bad_own profile.values 2 33 61) (fun tail => stripKnown (tail) inv162)
  have u3107 : truth profile.values (Atom.bad 2 33 35) = false :=
    forceHead (sat_bad_own profile.values 2 33 35) (fun tail => stripKnown (tail) inv162)
  have u2050 : truth profile.values (Atom.bad 0 33 35) = false :=
    forceHead (sat_bad_pool profile.values 0 33 35) (fun tail => stripKnown (tail) inv316)
  have u2056 : truth profile.values (Atom.bad 0 1 35) = false :=
    forceHead (sat_bad_pool profile.values 0 1 35) (fun tail => stripKnown (tail) inv316)
  have u2658 : truth profile.values (Atom.bad 0 2 35) = false :=
    forceHead (sat_bad_pool profile.values 0 2 35) (fun tail => stripKnown (tail) inv316)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) inv316)
  have u2051 : truth profile.values (Atom.bad 0 33 61) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 123) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2050) inv2215) inv2216) u2217) u2218)
  have u2057 : truth profile.values (Atom.bad 0 1 29) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 609) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2056) inv2223) inv2224) u2225) u2226)
  have u2659 : truth profile.values (Atom.bad 0 2 30) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 605) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2658) inv2216) inv2215) u3107) u3108)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 611) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2869) inv1432) u3182)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 61) u2051) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 1 29) u2057) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 30) u2659) (fun tail => tail)
  have u276 : truth profile.values (Atom.pool 0 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 28) u2870) (fun tail => tail)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_right profile.values 0 4 33) (fun tail => stripKnown (tail) u34)
  have u229 : truth profile.values (Atom.cut 0 1 16) = false :=
    forceHead (sat_cut_left profile.values 0 1 16) (fun tail => stripKnown (tail) u2)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) u3)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (step7450 profile) (fun tail => stripKnown (tail) u276)
  have u230 : truth profile.values (Atom.pool 0 17) = false :=
    forceHead (sat_pool profile.values 0 17) (fun tail => stripKnown (tail) u229)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv319) u320) u321)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 22 (by decide)) u21) (fun tail => tail)
  have u3020 : truth profile.values (Atom.bad 0 16 17) = false :=
    forceHead (sat_bad_pool profile.values 0 16 17) (fun tail => stripKnown (tail) u230)
  have u2976 : truth profile.values (Atom.bad 0 0 37) = false :=
    forceHead (sat_bad_pool profile.values 0 0 37) (fun tail => stripKnown (tail) u322)
  have u2406 : truth profile.values (Atom.bad 0 22 31) = false :=
    forceHead (sat_bad_own profile.values 0 22 31) (fun tail => stripKnown (tail) u23)
  have u2407 : truth profile.values (Atom.bad 0 22 54) = false :=
    forceHead (sat_bad_own profile.values 0 22 54) (fun tail => stripKnown (tail) u23)
  have u3021 : truth profile.values (Atom.bad 0 16 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 284) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3020) inv1843) inv1842) u3038) u3037)
  have u2977 : truth profile.values (Atom.bad 0 0 26) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 617) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2976) inv1676) u3136)
  have u2301 : truth profile.values (Atom.bad 1 32 54) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 299) u2407) u2406) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2300) u3066) u3067)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 16 62) u3021) (fun tail => tail)
  have u264 : truth profile.values (Atom.pool 0 26) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 26) u2977) (fun tail => tail)
  have u784 : truth profile.values (Atom.pool 1 54) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 32 54) u2301) (fun tail => tail)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (sat_cut_right profile.values 0 10 16) (fun tail => stripKnown (tail) u17)
  have u262 : truth profile.values (Atom.cut 0 8 18) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 26) u264) u261) (fun tail => stripKnown (tail) u263)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7437 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u784) inv777) inv778)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 8 18) u262) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7367 profile) u134) u9) u115

theorem step7762 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), true), ((Atom.pool 0 35), false), ((Atom.bad 1 60 62), true), ((Atom.bad 1 60 61), true), ((Atom.value 2 2), false), ((Atom.cut 0 3 32), true)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), true)) (List.Mem.head _) h)
  have inv316 : truth profile.values (Atom.pool 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2220 : truth profile.values (Atom.bad 1 60 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 60 62), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2219 : truth profile.values (Atom.bad 1 60 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 60 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv313 : truth profile.values (Atom.cut 0 3 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u2222 : truth profile.values (Atom.bad 2 2 62) = false :=
    forceHead (sat_bad_own profile.values 2 2 62) (fun tail => stripKnown (tail) inv131)
  have u2221 : truth profile.values (Atom.bad 2 2 3) = false :=
    forceHead (sat_bad_own profile.values 2 2 3) (fun tail => stripKnown (tail) inv131)
  have u193 : truth profile.values (Atom.cut 0 1 2) = false :=
    forceHead (sat_cut_right profile.values 0 1 2) (fun tail => stripKnown (tail) inv3)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) inv3)
  have u194 : truth profile.values (Atom.pool 0 3) = false :=
    forceHead (sat_pool profile.values 0 3) (fun tail => stripKnown (tail) u193)
  have u315 : truth profile.values (Atom.cut 0 1 34) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 35) inv316) inv313) u314) (fun tail => tail)
  have u2062 : truth profile.values (Atom.bad 0 1 3) = false :=
    forceHead (sat_bad_pool profile.values 0 1 3) (fun tail => stripKnown (tail) u194)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 1 34) u315) (fun tail => tail)
  have u2063 : truth profile.values (Atom.bad 0 1 61) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 366) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2062) inv2219) inv2220) u2221) u2222)
  exact stripKnown (stripKnown (sat_bad_own profile.values 0 1 61) u2063) u2

theorem step7763 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 28), false), ((Atom.value 2 2), false), ((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.value 2 33), false), ((Atom.bad 2 2 34), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv29 : truth profile.values (Atom.value 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), false)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2073 : truth profile.values (Atom.bad 2 2 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u2071 : truth profile.values (Atom.bad 1 32 34) = false :=
    forceHead (step7434 profile) (fun tail => tail)
  have u2365 : truth profile.values (Atom.bad 1 0 33) = false :=
    forceHead (step7752 profile) (fun tail => tail)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (step7398 profile) (fun tail => tail)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (step7724 profile) (fun tail => tail)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u697 : truth profile.values (Atom.cut 1 1 40) = false :=
    forceHead (step7727 profile) (fun tail => tail)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 34 (by decide)) inv131) (fun tail => tail)
  have u2076 : truth profile.values (Atom.bad 2 34 63) = false :=
    forceHead (sat_bad_own profile.values 2 34 63) (fun tail => stripKnown (tail) u163)
  have u2218 : truth profile.values (Atom.bad 2 2 30) = false :=
    forceHead (sat_bad_own profile.values 2 2 30) (fun tail => stripKnown (tail) inv131)
  have u2217 : truth profile.values (Atom.bad 2 2 35) = false :=
    forceHead (sat_bad_own profile.values 2 2 35) (fun tail => stripKnown (tail) inv131)
  have u2072 : truth profile.values (Atom.bad 2 2 31) = false :=
    forceHead (sat_bad_own profile.values 2 2 31) (fun tail => stripKnown (tail) inv131)
  have u311 : truth profile.values (Atom.cut 0 2 32) = false :=
    forceHead (sat_cut_right profile.values 0 2 32) (fun tail => stripKnown (tail) inv33)
  have u312 : truth profile.values (Atom.pool 0 34) = false :=
    forceHead (sat_pool profile.values 0 34) (fun tail => stripKnown (tail) u311)
  have u2955 : truth profile.values (Atom.bad 0 0 34) = false :=
    forceHead (sat_bad_pool profile.values 0 0 34) (fun tail => stripKnown (tail) u312)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) inv33)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) inv33)
  have u3104 : truth profile.values (Atom.bad 2 1 29) = false :=
    forceHead (sat_bad_own profile.values 2 1 29) (fun tail => stripKnown (tail) inv130)
  have u3103 : truth profile.values (Atom.bad 2 1 35) = false :=
    forceHead (sat_bad_own profile.values 2 1 35) (fun tail => stripKnown (tail) inv130)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) inv162) (fun tail => tail)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) inv162)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u1660 : truth profile.values (Atom.bad 2 48 50) = false :=
    forceHead (sat_bad_own profile.values 2 48 50) (fun tail => stripKnown (tail) inv177)
  have u1659 : truth profile.values (Atom.bad 2 48 61) = false :=
    forceHead (sat_bad_own profile.values 2 48 61) (fun tail => stripKnown (tail) inv177)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 29 (by decide)) inv29) (fun tail => tail)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 30 (by decide)) inv29) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) inv29)
  have u2875 : truth profile.values (Atom.bad 0 28 61) = false :=
    forceHead (sat_bad_own profile.values 0 28 61) (fun tail => stripKnown (tail) inv29)
  have u2876 : truth profile.values (Atom.bad 0 28 30) = false :=
    forceHead (sat_bad_own profile.values 0 28 30) (fun tail => stripKnown (tail) inv29)
  have u2877 : truth profile.values (Atom.bad 0 28 29) = false :=
    forceHead (sat_bad_own profile.values 0 28 29) (fun tail => stripKnown (tail) inv29)
  have u2878 : truth profile.values (Atom.bad 0 28 62) = false :=
    forceHead (sat_bad_own profile.values 0 28 62) (fun tail => stripKnown (tail) inv29)
  have u1623 : truth profile.values (Atom.bad 0 29 31) = false :=
    forceHead (sat_bad_own profile.values 0 29 31) (fun tail => stripKnown (tail) u30)
  have u1624 : truth profile.values (Atom.bad 0 29 61) = false :=
    forceHead (sat_bad_own profile.values 0 29 61) (fun tail => stripKnown (tail) u30)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2070 : truth profile.values (Atom.bad 1 32 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 249) u1624) u1623) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2071) u2072) inv2073)
  have u2366 : truth profile.values (Atom.bad 1 0 30) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 488) u2376) (fun tail => stripKnown (stripKnown (tail) u2365) u3036)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 61) u2070) (fun tail => tail)
  have u650 : truth profile.values (Atom.pool 1 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 30) u2366) (fun tail => tail)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u695 : truth profile.values (Atom.cut 1 9 32) = false :=
    forceHead (sat_cut_right profile.values 1 9 32) (fun tail => stripKnown (tail) u97)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (step7274 profile) (fun tail => stripKnown (stripKnown (tail) u650) u649)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (sat_bad_pool profile.values 1 34 35) (fun tail => stripKnown (tail) u674)
  have u2660 : truth profile.values (Atom.bad 1 33 35) = false :=
    forceHead (sat_bad_pool profile.values 1 33 35) (fun tail => stripKnown (tail) u674)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) u2668) (fun tail => stripKnown (stripKnown (tail) u1606) u3182)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 248) u2878) u2877) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2058) u3104) u3103)
  have u2661 : truth profile.values (Atom.bad 1 33 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 250) u2875) u2876) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2660) u2218) u2217)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 62) u2059) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 61) u2661) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u696 : truth profile.values (Atom.cut 1 8 33) = false :=
    forceHead (sat_cut_right profile.values 1 8 33) (fun tail => stripKnown (tail) u98)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 25 (by decide)) u89) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) u89) (fun tail => tail)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u698 : truth profile.values (Atom.pool 1 41) = false :=
    forceHead (sat_pool profile.values 1 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u695) u696) u697)
  have u94 : truth profile.values (Atom.value 1 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 25 29 (by decide)) u90) (fun tail => tail)
  have u125 : truth profile.values (Atom.value 1 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 28 60 (by decide)) u93) (fun tail => tail)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u2215 : truth profile.values (Atom.bad 1 28 61) = false :=
    forceHead (sat_bad_own profile.values 1 28 61) (fun tail => stripKnown (tail) u93)
  have u2216 : truth profile.values (Atom.bad 1 28 30) = false :=
    forceHead (sat_bad_own profile.values 1 28 30) (fun tail => stripKnown (tail) u93)
  have u2223 : truth profile.values (Atom.bad 1 28 29) = false :=
    forceHead (sat_bad_own profile.values 1 28 29) (fun tail => stripKnown (tail) u93)
  have u2224 : truth profile.values (Atom.bad 1 28 62) = false :=
    forceHead (sat_bad_own profile.values 1 28 62) (fun tail => stripKnown (tail) u93)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u2300 : truth profile.values (Atom.bad 1 32 41) = false :=
    forceHead (sat_bad_pool profile.values 1 32 41) (fun tail => stripKnown (tail) u698)
  have u2503 : truth profile.values (Atom.bad 1 29 63) = false :=
    forceHead (sat_bad_own profile.values 1 29 63) (fun tail => stripKnown (tail) u94)
  have u2219 : truth profile.values (Atom.bad 1 60 61) = false :=
    forceHead (sat_bad_own profile.values 1 60 61) (fun tail => stripKnown (tail) u125)
  have u2220 : truth profile.values (Atom.bad 1 60 62) = false :=
    forceHead (sat_bad_own profile.values 1 60 62) (fun tail => stripKnown (tail) u125)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 610) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2955) u2503) u2076)
  have u284 : truth profile.values (Atom.pool 0 29) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 29) u2954) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (step7759 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2097) u1606) u284) u3182) u2098)
  have u78 : truth profile.values (Atom.value 1 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 12 13 (by decide)) u77) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 12 14 (by decide)) u77) (fun tail => tail)
  have u2520 : truth profile.values (Atom.bad 1 13 15) = false :=
    forceHead (sat_bad_own profile.values 1 13 15) (fun tail => stripKnown (tail) u78)
  have u2521 : truth profile.values (Atom.bad 1 13 61) = false :=
    forceHead (sat_bad_own profile.values 1 13 61) (fun tail => stripKnown (tail) u78)
  have u111 : truth profile.values (Atom.value 1 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 14 46 (by decide)) u79) (fun tail => tail)
  have u1842 : truth profile.values (Atom.bad 1 46 47) = false :=
    forceHead (sat_bad_own profile.values 1 46 47) (fun tail => stripKnown (tail) u111)
  have u1843 : truth profile.values (Atom.bad 1 46 62) = false :=
    forceHead (sat_bad_own profile.values 1 46 62) (fun tail => stripKnown (tail) u111)
  have u316 : truth profile.values (Atom.pool 0 35) = true :=
    forceHead (step7761 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1843) u1842) u2300) u2224) u2223) u2216) u2215) u1432) u778) u1676) u777) inv131) u319) inv130) inv162)
  have u3 : truth profile.values (Atom.value 0 2) = true :=
    forceHead (step7762 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u316) u2220) u2219) inv131) u313)
  have u2518 : truth profile.values (Atom.bad 0 2 15) = false :=
    forceHead (sat_bad_own profile.values 0 2 15) (fun tail => stripKnown (tail) u3)
  have u2519 : truth profile.values (Atom.bad 0 2 50) = false :=
    forceHead (sat_bad_own profile.values 0 2 50) (fun tail => stripKnown (tail) u3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 685) u2518) u2519) u2520) u2521) u1660) u1659

theorem step7764 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 2), false), ((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.value 2 33), false), ((Atom.bad 2 2 34), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv131 : truth profile.values (Atom.value 2 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), false)) (List.Mem.head _) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2073 : truth profile.values (Atom.bad 2 2 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u2271 : truth profile.values (Atom.bad 1 4 5) = false :=
    forceHead (step7744 profile) (fun tail => tail)
  have u311 : truth profile.values (Atom.cut 0 2 32) = false :=
    forceHead (sat_cut_right profile.values 0 2 32) (fun tail => stripKnown (tail) inv33)
  have u312 : truth profile.values (Atom.pool 0 34) = false :=
    forceHead (sat_pool profile.values 0 34) (fun tail => stripKnown (tail) u311)
  have u2955 : truth profile.values (Atom.bad 0 0 34) = false :=
    forceHead (sat_bad_pool profile.values 0 0 34) (fun tail => stripKnown (tail) u312)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_right profile.values 0 1 32) (fun tail => stripKnown (tail) inv33)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    forceHead (sat_bad_pool profile.values 0 0 33) (fun tail => stripKnown (tail) u310)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) inv33)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) inv162)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 50 58 (by decide)) u179) (fun tail => tail)
  have u2274 : truth profile.values (Atom.bad 2 58 62) = false :=
    forceHead (sat_bad_own profile.values 2 58 62) (fun tail => stripKnown (tail) u187)
  have u2273 : truth profile.values (Atom.bad 2 58 59) = false :=
    forceHead (sat_bad_own profile.values 2 58 59) (fun tail => stripKnown (tail) u187)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 34 (by decide)) inv131) (fun tail => tail)
  have u2076 : truth profile.values (Atom.bad 2 34 63) = false :=
    forceHead (sat_bad_own profile.values 2 34 63) (fun tail => stripKnown (tail) u163)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7763 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv131) inv33) inv130) inv162) inv2073) inv177)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (stripKnown (step7286 profile) u29) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (sat_bad_pool profile.values 0 0 30) (fun tail => stripKnown (tail) u292)
  have u195 : truth profile.values (Atom.cut 0 1 4) = false :=
    forceHead (sat_cut_right profile.values 0 1 4) (fun tail => stripKnown (tail) u5)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 608) u3031) u3030) (fun tail => stripKnown (tail) u3036)
  have u196 : truth profile.values (Atom.pool 0 5) = false :=
    forceHead (sat_pool profile.values 0 5) (fun tail => stripKnown (tail) u195)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = false :=
    forceHead (sat_bad_pool profile.values 0 0 29) (fun tail => stripKnown (tail) u284)
  have u95 : truth profile.values (Atom.value 1 30) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 30 63) u1822) (fun tail => tail)
  have u1985 : truth profile.values (Atom.bad 0 1 5) = false :=
    forceHead (sat_bad_pool profile.values 0 1 5) (fun tail => stripKnown (tail) u196)
  have u2503 : truth profile.values (Atom.bad 1 29 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 610) u2954) u2955) (fun tail => stripKnown (tail) u2076)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (step7246 profile) u95) (fun tail => tail)
  have u94 : truth profile.values (Atom.value 1 29) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 29 63) u2503) (fun tail => tail)
  have u2272 : truth profile.values (Atom.bad 1 4 62) = false :=
    forceHead (sat_bad_pool profile.values 1 4 62) (fun tail => stripKnown (tail) u876)
  have u2658 : truth profile.values (Atom.bad 0 2 35) = true :=
    forceHead (stripKnown (step7757 profile) u94) (fun tail => stripKnown (stripKnown (tail) u2076) inv162)
  have u1984 : truth profile.values (Atom.bad 0 1 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 717) u1985) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2271) u2272) u2273) u2274)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 35) u2658) (fun tail => tail)
  have u316 : truth profile.values (Atom.pool 0 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 2 35) u2658) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 1 59) u1984) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 35) u316) u313) u314) u315

theorem step7765 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 5), false), ((Atom.bad 2 0 50), true), ((Atom.bad 2 58 63), true)] := by
  classical
  by_contra hfalse
  have inv6 : truth profile.values (Atom.value 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 5), false)) (List.Mem.head _) h)
  have inv1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 50), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 58 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2164 : truth profile.values (Atom.bad 1 0 5) = false :=
    forceHead (step7743 profile) (fun tail => tail)
  have u1635 : truth profile.values (Atom.bad 2 0 13) = false :=
    forceHead (step7664 profile) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 13 (by decide)) inv6) (fun tail => tail)
  have u1679 : truth profile.values (Atom.bad 0 5 63) = false :=
    forceHead (sat_bad_own profile.values 0 5 63) (fun tail => stripKnown (tail) inv6)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = false :=
    forceHead (sat_bad_own profile.values 0 13 63) (fun tail => stripKnown (tail) u14)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 708) u1679) u2164) (fun tail => stripKnown (tail) inv2166)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 327) u1633) (fun tail => stripKnown (stripKnown (tail) u1635) inv1636)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 58) u2165) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 50 (by decide)) (fun tail => stripKnown (tail) u115)
  exact stripKnown (stripKnown (stripKnown (step7473 profile) u115) u820) u99

theorem step7766 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), false), ((Atom.bad 0 2 6), true), ((Atom.bad 2 0 25), true), ((Atom.bad 2 0 38), true), ((Atom.value 2 1), false), ((Atom.value 2 45), false), ((Atom.value 2 49), false)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), false)) (List.Mem.head _) h)
  have inv2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 6), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv174 : truth profile.values (Atom.value 2 45) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 45), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv178 : truth profile.values (Atom.value 2 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 49), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u2078 : truth profile.values (Atom.bad 1 16 18) = false :=
    forceHead (step7431 profile) (fun tail => tail)
  have u2100 : truth profile.values (Atom.bad 1 8 10) = false :=
    forceHead (step7428 profile) (fun tail => tail)
  have u2168 : truth profile.values (Atom.bad 1 4 6) = false :=
    forceHead (step7425 profile) (fun tail => tail)
  have u2075 : truth profile.values (Atom.bad 1 0 34) = false :=
    forceHead (step7435 profile) (fun tail => tail)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u641 : truth profile.values (Atom.cut 1 1 28) = false :=
    forceHead (step7721 profile) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 13 (by decide)) u134) (fun tail => tail)
  have u158 : truth profile.values (Atom.value 2 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 29 (by decide)) u142) (fun tail => tail)
  have u3175 : truth profile.values (Atom.bad 2 29 63) = false :=
    forceHead (sat_bad_own profile.values 2 29 63) (fun tail => stripKnown (tail) u158)
  have u3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    forceHead (sat_bad_own profile.values 2 1 25) (fun tail => stripKnown (tail) inv130)
  have u3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    forceHead (sat_bad_own profile.values 2 1 39) (fun tail => stripKnown (tail) inv130)
  have u3174 : truth profile.values (Atom.bad 2 45 61) = false :=
    forceHead (sat_bad_own profile.values 2 45 61) (fun tail => stripKnown (tail) inv174)
  have u3173 : truth profile.values (Atom.bad 2 45 47) = false :=
    forceHead (sat_bad_own profile.values 2 45 47) (fun tail => stripKnown (tail) inv174)
  have u186 : truth profile.values (Atom.value 2 57) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 57 (by decide)) inv178) (fun tail => tail)
  have u3132 : truth profile.values (Atom.bad 2 57 61) = false :=
    forceHead (sat_bad_own profile.values 2 57 61) (fun tail => stripKnown (tail) u186)
  have u3131 : truth profile.values (Atom.bad 2 57 59) = false :=
    forceHead (sat_bad_own profile.values 2 57 59) (fun tail => stripKnown (tail) u186)
  have u182 : truth profile.values (Atom.value 2 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 53 (by decide)) inv178) (fun tail => tail)
  have u3164 : truth profile.values (Atom.bad 2 53 61) = false :=
    forceHead (sat_bad_own profile.values 2 53 61) (fun tail => stripKnown (tail) u182)
  have u3163 : truth profile.values (Atom.bad 2 53 55) = false :=
    forceHead (sat_bad_own profile.values 2 53 55) (fun tail => stripKnown (tail) u182)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 6 (by decide)) inv3) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 34 (by decide)) inv3) (fun tail => tail)
  have u2514 : truth profile.values (Atom.bad 0 2 47) = false :=
    forceHead (sat_bad_own profile.values 0 2 47) (fun tail => stripKnown (tail) inv3)
  have u2515 : truth profile.values (Atom.bad 0 2 18) = false :=
    forceHead (sat_bad_own profile.values 0 2 18) (fun tail => stripKnown (tail) inv3)
  have u2538 : truth profile.values (Atom.bad 0 2 55) = false :=
    forceHead (sat_bad_own profile.values 0 2 55) (fun tail => stripKnown (tail) inv3)
  have u2539 : truth profile.values (Atom.bad 0 2 10) = false :=
    forceHead (sat_bad_own profile.values 0 2 10) (fun tail => stripKnown (tail) inv3)
  have u2610 : truth profile.values (Atom.bad 0 2 59) = false :=
    forceHead (sat_bad_own profile.values 0 2 59) (fun tail => stripKnown (tail) inv3)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 38 (by decide)) u7) (fun tail => tail)
  have u2502 : truth profile.values (Atom.bad 0 34 63) = false :=
    forceHead (sat_bad_own profile.values 0 34 63) (fun tail => stripKnown (tail) u35)
  have u2077 : truth profile.values (Atom.bad 1 16 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 641) u2515) u2514) u2078) (fun tail => stripKnown (stripKnown (tail) u3173) u3174)
  have u2099 : truth profile.values (Atom.bad 1 8 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 695) u2539) u2538) u2100) (fun tail => stripKnown (stripKnown (tail) u3163) u3164)
  have u2167 : truth profile.values (Atom.bad 1 4 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 713) inv2611) u2610) u2168) (fun tail => stripKnown (stripKnown (tail) u3131) u3132)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    forceHead (sat_bad_own profile.values 0 38 63) (fun tail => stripKnown (tail) u39)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_own profile.values 0 38 39) (fun tail => stripKnown (tail) u39)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = false :=
    forceHead (sat_bad_own profile.values 0 38 62) (fun tail => stripKnown (tail) u39)
  have u2074 : truth profile.values (Atom.bad 1 0 29) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 236) u2502) u2075) (fun tail => stripKnown (tail) u3175)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 61) u2077) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 61) u2099) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 4 61) u2167) (fun tail => tail)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 109) u2410) (fun tail => stripKnown (stripKnown (tail) inv1768) inv1767)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 110) u2455) u2454) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2327) u3053) u3054)
  have u642 : truth profile.values (Atom.pool 1 29) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 29) u2074) (fun tail => tail)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_left profile.values 1 4 25) (fun tail => stripKnown (tail) u69)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 25 63) u2411) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 62) u2328) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_left profile.values 1 9 20) (fun tail => stripKnown (tail) u74)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_right profile.values 1 12 17) (fun tail => stripKnown (tail) u82)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 29) u642) u635) u636) u637) u638) u639) u640) u641

theorem step7767 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 25), true), ((Atom.cut 0 2 48), true), ((Atom.cut 0 2 45), true), ((Atom.cut 0 2 40), true), ((Atom.cut 0 2 20), true), ((Atom.bad 0 0 21), true), ((Atom.bad 0 0 13), true), ((Atom.bad 0 9 13), true), ((Atom.cut 0 4 43), true), ((Atom.cut 0 4 18), true), ((Atom.cut 0 1 46), true), ((Atom.cut 0 5 42), true), ((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.value 2 33), false), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv90 : truth profile.values (Atom.value 1 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 25), true)) (List.Mem.head _) h)
  have inv397 : truth profile.values (Atom.cut 0 2 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 48), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv386 : truth profile.values (Atom.cut 0 2 45) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 45), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv343 : truth profile.values (Atom.cut 0 2 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv245 : truth profile.values (Atom.cut 0 2 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1931 : truth profile.values (Atom.bad 0 9 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 9 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv384 : truth profile.values (Atom.cut 0 4 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv244 : truth profile.values (Atom.cut 0 4 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv387 : truth profile.values (Atom.cut 0 1 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv383 : truth profile.values (Atom.cut 0 5 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have u573 : truth profile.values (Atom.cut 1 1 12) = false :=
    forceHead (step7713 profile) (fun tail => tail)
  have u641 : truth profile.values (Atom.cut 1 1 28) = false :=
    forceHead (step7721 profile) (fun tail => tail)
  have u811 : truth profile.values (Atom.cut 1 1 56) = false :=
    forceHead (step7735 profile) (fun tail => tail)
  have u567 : truth profile.values (Atom.cut 1 1 10) = false :=
    forceHead (step7712 profile) (fun tail => tail)
  have u566 : truth profile.values (Atom.cut 1 2 9) = false :=
    forceHead (step7389 profile) (fun tail => tail)
  have u593 : truth profile.values (Atom.cut 1 1 18) = false :=
    forceHead (step7716 profile) (fun tail => tail)
  have u592 : truth profile.values (Atom.cut 1 2 17) = false :=
    forceHead (step7393 profile) (fun tail => tail)
  have u599 : truth profile.values (Atom.cut 1 1 20) = false :=
    forceHead (step7717 profile) (fun tail => tail)
  have u751 : truth profile.values (Atom.cut 1 1 48) = false :=
    forceHead (step7731 profile) (fun tail => tail)
  have u2075 : truth profile.values (Atom.bad 1 0 34) = false :=
    forceHead (step7435 profile) (fun tail => tail)
  have u2276 : truth profile.values (Atom.bad 1 0 6) = false :=
    forceHead (step7426 profile) (fun tail => tail)
  have u701 : truth profile.values (Atom.cut 1 2 40) = false :=
    forceHead (step7404 profile) (fun tail => tail)
  have u603 : truth profile.values (Atom.cut 1 2 20) = false :=
    forceHead (step7394 profile) (fun tail => tail)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) inv33)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) inv33)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) inv33)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 13 (by decide)) u134) (fun tail => tail)
  have u158 : truth profile.values (Atom.value 2 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 29 (by decide)) u142) (fun tail => tail)
  have u3175 : truth profile.values (Atom.bad 2 29 63) = false :=
    forceHead (sat_bad_own profile.values 2 29 63) (fun tail => stripKnown (tail) u158)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 3 (by decide)) inv130) (fun tail => tail)
  have u148 : truth profile.values (Atom.value 2 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 19 (by decide)) u132) (fun tail => tail)
  have u3189 : truth profile.values (Atom.bad 2 19 63) = false :=
    forceHead (sat_bad_own profile.values 2 19 63) (fun tail => stripKnown (tail) u148)
  have u170 : truth profile.values (Atom.value 2 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 41 (by decide)) inv162) (fun tail => tail)
  have u3074 : truth profile.values (Atom.bad 2 41 57) = false :=
    forceHead (sat_bad_own profile.values 2 41 57) (fun tail => stripKnown (tail) u170)
  have u3073 : truth profile.values (Atom.bad 2 41 47) = false :=
    forceHead (sat_bad_own profile.values 2 41 47) (fun tail => stripKnown (tail) u170)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) inv162) (fun tail => tail)
  have u3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    forceHead (sat_bad_own profile.values 2 35 51) (fun tail => stripKnown (tail) u164)
  have u3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    forceHead (sat_bad_own profile.values 2 35 47) (fun tail => stripKnown (tail) u164)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u186 : truth profile.values (Atom.value 2 57) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 57 (by decide)) u178) (fun tail => tail)
  have u3078 : truth profile.values (Atom.bad 2 57 63) = false :=
    forceHead (sat_bad_own profile.values 2 57 63) (fun tail => stripKnown (tail) u186)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    forceHead (sat_bad_own profile.values 2 52 63) (fun tail => stripKnown (tail) u181)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u2202 : truth profile.values (Atom.bad 2 50 54) = false :=
    forceHead (sat_bad_own profile.values 2 50 54) (fun tail => stripKnown (tail) u179)
  have u2201 : truth profile.values (Atom.bad 2 50 59) = false :=
    forceHead (sat_bad_own profile.values 2 50 59) (fun tail => stripKnown (tail) u179)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u3046 : truth profile.values (Atom.bad 2 49 63) = false :=
    forceHead (sat_bad_own profile.values 2 49 63) (fun tail => stripKnown (tail) u178)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 25 (by decide)) (fun tail => stripKnown (tail) inv90)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 25 (by decide)) (fun tail => stripKnown (tail) inv90)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 25 (by decide)) (fun tail => stripKnown (tail) inv90)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_right profile.values 1 4 25) (fun tail => stripKnown (tail) inv90)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (sat_cut_left profile.values 1 25 32) (fun tail => stripKnown (tail) inv90)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_right profile.values 1 4 9) (fun tail => stripKnown (tail) u74)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_left profile.values 1 9 20) (fun tail => stripKnown (tail) u74)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_left profile.values 1 9 48) (fun tail => stripKnown (tail) u74)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 17 (by decide)) (fun tail => stripKnown (tail) u82)
  have u598 : truth profile.values (Atom.cut 1 4 17) = false :=
    forceHead (sat_cut_right profile.values 1 4 17) (fun tail => stripKnown (tail) u82)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_right profile.values 1 12 17) (fun tail => stripKnown (tail) u82)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_left profile.values 1 17 32) (fun tail => stripKnown (tail) u82)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_left profile.values 1 17 40) (fun tail => stripKnown (tail) u82)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_left profile.values 1 24 33) (fun tail => stripKnown (tail) u89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_right profile.values 1 3 8) (fun tail => stripKnown (tail) u73)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) u73)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_left profile.values 1 8 34) (fun tail => stripKnown (tail) u73)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_left profile.values 1 8 36) (fun tail => stripKnown (tail) u73)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (sat_pool profile.values 1 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u571) u572) u573)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_right profile.values 1 3 16) (fun tail => stripKnown (tail) u81)
  have u597 : truth profile.values (Atom.cut 1 5 16) = false :=
    forceHead (sat_cut_right profile.values 1 5 16) (fun tail => stripKnown (tail) u81)
  have u601 : truth profile.values (Atom.cut 1 6 16) = false :=
    forceHead (sat_cut_right profile.values 1 6 16) (fun tail => stripKnown (tail) u81)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u750 : truth profile.values (Atom.cut 1 16 33) = false :=
    forceHead (sat_cut_left profile.values 1 16 33) (fun tail => stripKnown (tail) u81)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) u81)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) u81)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (sat_pool profile.values 1 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u636) u637) u638) u639) u640) u641)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (sat_pool profile.values 1 57) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u805) u806) u807) u808) u809) u810) u811)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (sat_pool profile.values 1 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u565) u566) u567)
  have u2199 : truth profile.values (Atom.bad 1 4 13) = false :=
    forceHead (sat_bad_pool profile.values 1 4 13) (fun tail => stripKnown (tail) u574)
  have u594 : truth profile.values (Atom.pool 1 19) = false :=
    forceHead (sat_pool profile.values 1 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u591) u592) u593)
  have u600 : truth profile.values (Atom.pool 1 21) = false :=
    forceHead (sat_pool profile.values 1 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u597) u598) u599)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (sat_pool profile.values 1 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u749) u750) u751)
  have u2074 : truth profile.values (Atom.bad 1 0 29) = false :=
    forceHead (sat_bad_pool profile.values 1 0 29) (fun tail => stripKnown (tail) u642)
  have u2275 : truth profile.values (Atom.bad 1 0 57) = false :=
    forceHead (sat_bad_pool profile.values 1 0 57) (fun tail => stripKnown (tail) u812)
  have u2285 : truth profile.values (Atom.bad 1 16 57) = false :=
    forceHead (sat_bad_pool profile.values 1 16 57) (fun tail => stripKnown (tail) u812)
  have u1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    forceHead (sat_bad_pool profile.values 1 0 11) (fun tail => stripKnown (tail) u568)
  have u1591 : truth profile.values (Atom.bad 1 0 19) = false :=
    forceHead (sat_bad_pool profile.values 1 0 19) (fun tail => stripKnown (tail) u594)
  have u2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    forceHead (sat_bad_pool profile.values 1 0 21) (fun tail => stripKnown (tail) u600)
  have u2343 : truth profile.values (Atom.bad 1 0 49) = false :=
    forceHead (sat_bad_pool profile.values 1 0 49) (fun tail => stripKnown (tail) u752)
  have u2502 : truth profile.values (Atom.bad 0 34 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 236) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2075) u2074) u3175)
  have u2412 : truth profile.values (Atom.bad 0 6 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 704) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2276) u2275) u3078)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 63) u2502) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 6 63) u2412) (fun tail => tail)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_right profile.values 0 8 34) (fun tail => stripKnown (tail) u35)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_right profile.values 0 13 34) (fun tail => stripKnown (tail) u35)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_right profile.values 0 16 34) (fun tail => stripKnown (tail) u35)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_left profile.values 0 6 16) (fun tail => stripKnown (tail) u7)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) u7)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) inv343)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) u396) inv397)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (sat_pool profile.values 0 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u243) inv244) inv245)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (sat_bad_pool profile.values 0 0 50) (fun tail => stripKnown (tail) u398)
  have u2423 : truth profile.values (Atom.bad 0 6 22) = false :=
    forceHead (sat_bad_pool profile.values 0 6 22) (fun tail => stripKnown (tail) u246)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) inv2972) (fun tail => stripKnown (tail) u3143)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 691) inv2960) u2961) (fun tail => stripKnown (tail) u2098)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 401) u2961) inv2960) (fun tail => stripKnown (tail) u3165)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 13 63) u2495) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (stripKnown (step7526 profile) u115) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (sat_cut_left profile.values 1 10 32) (fun tail => stripKnown (tail) u75)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (stripKnown (step7549 profile) u75) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_right profile.values 1 4 40) (fun tail => stripKnown (tail) u105)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (sat_cut_left profile.values 1 12 32) (fun tail => stripKnown (tail) u77)
  have u602 : truth profile.values (Atom.cut 1 4 18) = false :=
    forceHead (sat_cut_right profile.values 1 4 18) (fun tail => stripKnown (tail) u83)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_right profile.values 1 4 48) (fun tail => stripKnown (tail) u113)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (sat_pool profile.values 1 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u699) u700) u701)
  have u2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    forceHead (sat_bad_pool profile.values 1 0 14) (fun tail => stripKnown (tail) u578)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (sat_cut_right profile.values 1 20 32) (fun tail => stripKnown (tail) u97)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (step7437 profile) u115) (fun tail => stripKnown (stripKnown (tail) u777) u778)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u604 : truth profile.values (Atom.pool 1 22) = false :=
    forceHead (sat_pool profile.values 1 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u601) u602) u603)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u765) u766) u767)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (step7294 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u3188) u1595) u1594) u3187)
  have u2143 : truth profile.values (Atom.bad 1 0 42) = false :=
    forceHead (sat_bad_pool profile.values 1 0 42) (fun tail => stripKnown (tail) u702)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 650) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2344) u2343) u3046)
  have u2200 : truth profile.values (Atom.bad 1 4 54) = false :=
    forceHead (sat_bad_pool profile.values 1 4 54) (fun tail => stripKnown (tail) u784)
  have u1592 : truth profile.values (Atom.bad 1 0 44) = false :=
    forceHead (sat_bad_pool profile.values 1 0 44) (fun tail => stripKnown (tail) u714)
  have u2286 : truth profile.values (Atom.bad 1 16 22) = false :=
    forceHead (sat_bad_pool profile.values 1 16 22) (fun tail => stripKnown (tail) u604)
  have u1546 : truth profile.values (Atom.bad 1 0 52) = false :=
    forceHead (sat_bad_pool profile.values 1 0 52) (fun tail => stripKnown (tail) u768)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_left profile.values 0 12 35) (fun tail => stripKnown (tail) u13)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 182) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2143) u2142) u3143)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 14 63) u2384) (fun tail => tail)
  have u1930 : truth profile.values (Atom.bad 0 9 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 663) inv1931) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2199) u2200) u2201) u2202)
  have u2674 : truth profile.values (Atom.bad 0 44 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 170) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1592) u1591) u3189)
  have u2422 : truth profile.values (Atom.bad 0 6 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 623) u2423) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2286) u2285) u3073) u3074)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 666) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1545) u1546) u1547)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (sat_cut_left profile.values 0 8 39) (fun tail => stripKnown (tail) u9)
  have u43 : truth profile.values (Atom.value 0 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 42 63) u2474) (fun tail => tail)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_left profile.values 0 14 33) (fun tail => stripKnown (tail) u15)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 9 59) u1930) (fun tail => tail)
  have u45 : truth profile.values (Atom.value 0 44) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 44 63) u2674) (fun tail => tail)
  have u388 : truth profile.values (Atom.pool 0 47) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 6 47) u2422) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 11 63) u1389) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 42 (by decide)) (fun tail => stripKnown (tail) u43)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (sat_cut_left profile.values 0 10 37) (fun tail => stripKnown (tail) u11)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_left profile.values 0 9 38) (fun tail => stripKnown (tail) u10)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_right profile.values 0 3 44) (fun tail => stripKnown (tail) u45)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_left profile.values 0 11 36) (fun tail => stripKnown (tail) u12)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_right profile.values 0 7 40) (fun tail => stripKnown (tail) u41)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 47) u388) u373) u374) u375) u376) u377) u378) u379) u380) u381) u382) inv383) inv384) u385) inv386) inv387

theorem step7768 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 24), true), ((Atom.bad 2 0 38), true), ((Atom.cut 2 2 48), true), ((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.value 2 33), false), ((Atom.cut 2 18 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv153 : truth profile.values (Atom.value 2 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), true)) (List.Mem.head _) h)
  have inv1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 38), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1113 : truth profile.values (Atom.cut 2 2 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1111 : truth profile.values (Atom.cut 2 18 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have u974 : truth profile.values (Atom.cut 2 8 17) = false :=
    forceHead (step7612 profile) (fun tail => tail)
  have u709 : truth profile.values (Atom.cut 1 1 42) = false :=
    forceHead (step7728 profile) (fun tail => tail)
  have u708 : truth profile.values (Atom.cut 1 2 41) = false :=
    forceHead (step7405 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (step7724 profile) (fun tail => tail)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) inv33)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) inv33)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) inv33)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 13 (by decide)) u134) (fun tail => tail)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 9 (by decide)) inv130) (fun tail => tail)
  have u3122 : truth profile.values (Atom.bad 2 9 29) = false :=
    forceHead (sat_bad_own profile.values 2 9 29) (fun tail => stripKnown (tail) u138)
  have u3121 : truth profile.values (Atom.bad 2 9 43) = false :=
    forceHead (sat_bad_own profile.values 2 9 43) (fun tail => stripKnown (tail) u138)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    forceHead (sat_bad_own profile.values 2 9 63) (fun tail => stripKnown (tail) u138)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 37 (by decide)) inv162) (fun tail => tail)
  have u174 : truth profile.values (Atom.value 2 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 37 45 (by decide)) u166) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) inv162) (fun tail => tail)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 50 58 (by decide)) u179) (fun tail => tail)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 50 54 (by decide)) u179) (fun tail => tail)
  have u2306 : truth profile.values (Atom.bad 2 54 63) = false :=
    forceHead (sat_bad_own profile.values 2 54 63) (fun tail => stripKnown (tail) u183)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 24 (by decide)) (fun tail => stripKnown (tail) inv153)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_right profile.values 2 1 24) (fun tail => stripKnown (tail) inv153)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (sat_cut_right profile.values 2 9 16) (fun tail => stripKnown (tail) u145)
  have u1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    forceHead (sat_cut_left profile.values 2 16 34) (fun tail => stripKnown (tail) u145)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (sat_pool profile.values 2 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u973) u974) u975)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1114 : truth profile.values (Atom.pool 2 50) = false :=
    forceHead (sat_pool profile.values 2 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv1111) u1112) inv1113)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (sat_bad_pool profile.values 2 0 50) (fun tail => stripKnown (tail) u1114)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7765 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u2166)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_left profile.values 0 5 8) (fun tail => stripKnown (tail) u6)
  have u239 : truth profile.values (Atom.cut 0 5 16) = false :=
    forceHead (sat_cut_left profile.values 0 5 16) (fun tail => stripKnown (tail) u6)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u203 : truth profile.values (Atom.cut 0 1 8) = false :=
    forceHead (sat_cut_left profile.values 0 1 8) (fun tail => stripKnown (tail) u2)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u241 : truth profile.values (Atom.cut 0 1 20) = false :=
    forceHead (sat_cut_left profile.values 0 1 20) (fun tail => stripKnown (tail) u2)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u197 : truth profile.values (Atom.cut 0 2 4) = false :=
    forceHead (sat_cut_right profile.values 0 2 4) (fun tail => stripKnown (tail) u5)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u240 : truth profile.values (Atom.cut 0 4 17) = false :=
    forceHead (sat_cut_left profile.values 0 4 17) (fun tail => stripKnown (tail) u5)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_left profile.values 0 4 18) (fun tail => stripKnown (tail) u5)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) u5)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u204 : truth profile.values (Atom.pool 0 9) = false :=
    forceHead (sat_pool profile.values 0 9) (fun tail => stripKnown (tail) u203)
  have u198 : truth profile.values (Atom.pool 0 6) = false :=
    forceHead (sat_pool profile.values 0 6) (fun tail => stripKnown (tail) u197)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (sat_pool profile.values 0 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u239) u240) u241)
  have u1931 : truth profile.values (Atom.bad 0 9 13) = false :=
    forceHead (sat_bad_pool profile.values 0 9 13) (fun tail => stripKnown (tail) u216)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (sat_bad_pool profile.values 0 0 9) (fun tail => stripKnown (tail) u204)
  have u2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    forceHead (sat_bad_pool profile.values 0 2 6) (fun tail => stripKnown (tail) u198)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    forceHead (sat_bad_pool profile.values 0 0 21) (fun tail => stripKnown (tail) u242)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step7766 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2611) u1767) inv1768) inv130) u174) u178)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_left profile.values 0 2 20) (fun tail => stripKnown (tail) u3)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_left profile.values 0 2 40) (fun tail => stripKnown (tail) u3)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (sat_cut_left profile.values 0 2 45) (fun tail => stripKnown (tail) u3)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) u3)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (sat_cut_left profile.values 0 2 52) (fun tail => stripKnown (tail) u3)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (step7767 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u397) u386) u343) u245) u2972) u2960) u1931) u384) u244) u387) u383) inv33) inv130) inv162) inv177)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) inv1768) u1767)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (sat_cut_right profile.values 0 16 38) (fun tail => stripKnown (tail) u39)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) u7)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_right profile.values 0 8 34) (fun tail => stripKnown (tail) u35)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_right profile.values 0 16 34) (fun tail => stripKnown (tail) u35)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_right profile.values 0 20 34) (fun tail => stripKnown (tail) u35)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (sat_cut_right profile.values 0 18 36) (fun tail => stripKnown (tail) u37)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) u396) u397)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (sat_bad_pool profile.values 0 0 50) (fun tail => stripKnown (tail) u398)
  have u2896 : truth profile.values (Atom.bad 0 20 54) = false :=
    forceHead (sat_bad_pool profile.values 0 20 54) (fun tail => stripKnown (tail) u426)
  have u3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    forceHead (sat_bad_pool profile.values 0 0 54) (fun tail => stripKnown (tail) u426)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) u2972) (fun tail => stripKnown (tail) u3143)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 691) u2960) u2961) (fun tail => stripKnown (tail) u2098)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 401) u2961) u2960) (fun tail => stripKnown (tail) u3165)
  have u1780 : truth profile.values (Atom.bad 1 54 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 392) u3015) u3014) (fun tail => stripKnown (tail) u3065)
  have u2403 : truth profile.values (Atom.bad 1 9 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 700) u3014) u3015) (fun tail => stripKnown (tail) u2306)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 13 63) u2495) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u119 : truth profile.values (Atom.value 1 54) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 54 63) u1780) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 9 63) u2403) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 22 54 (by decide)) (fun tail => stripKnown (tail) u119)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_left profile.values 1 9 34) (fun tail => stripKnown (tail) u74)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_left profile.values 1 10 33) (fun tail => stripKnown (tail) u75)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_right profile.values 1 3 40) (fun tail => stripKnown (tail) u105)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_left profile.values 1 18 32) (fun tail => stripKnown (tail) u83)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_left profile.values 1 22 32) (fun tail => stripKnown (tail) u87)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_left profile.values 1 8 35) (fun tail => stripKnown (tail) u73)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (sat_cut_right profile.values 1 11 32) (fun tail => stripKnown (tail) u97)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (step7437 profile) u115) (fun tail => stripKnown (stripKnown (tail) u777) u778)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (sat_pool profile.values 1 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u703) u704) u705) u706) u707) u708) u709)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u1951 : truth profile.values (Atom.bad 1 34 54) = false :=
    forceHead (sat_bad_pool profile.values 1 34 54) (fun tail => stripKnown (tail) u784)
  have u1950 : truth profile.values (Atom.bad 1 34 43) = false :=
    forceHead (sat_bad_pool profile.values 1 34 43) (fun tail => stripKnown (tail) u710)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u2895 : truth profile.values (Atom.bad 0 20 29) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 302) u2896) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1951) u1950) u3122) u3121)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (step7759 profile) u77) u2097) u1606) (fun tail => stripKnown (stripKnown (tail) u3182) u2098)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 20 29) u2895) u284

theorem step7769 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 34), true), ((Atom.value 0 1), true), ((Atom.value 0 6), true), ((Atom.bad 1 0 25), true), ((Atom.bad 1 12 13), true), ((Atom.bad 1 0 13), true), ((Atom.cut 1 8 54), true), ((Atom.value 0 34), true), ((Atom.value 0 2), true), ((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.bad 2 37 63), true), ((Atom.value 2 50), false)] := by
  classical
  by_contra hfalse
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.head _) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv7 : truth profile.values (Atom.value 0 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 6), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2235 : truth profile.values (Atom.bad 1 12 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 12 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv872 : truth profile.values (Atom.cut 1 8 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv35 : truth profile.values (Atom.value 0 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv3 : truth profile.values (Atom.value 0 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 37 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv179 : truth profile.values (Atom.value 2 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 50), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u875 : truth profile.values (Atom.cut 1 2 60) = false :=
    forceHead (step7414 profile) (fun tail => tail)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) inv33)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) inv7)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_left profile.values 0 4 33) (fun tail => stripKnown (tail) u5)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) inv2)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2976 : truth profile.values (Atom.bad 0 0 37) = false :=
    forceHead (sat_bad_pool profile.values 0 0 37) (fun tail => stripKnown (tail) u322)
  have u229 : truth profile.values (Atom.cut 0 1 16) = false :=
    forceHead (sat_cut_left profile.values 0 1 16) (fun tail => stripKnown (tail) inv2)
  have u230 : truth profile.values (Atom.pool 0 17) = false :=
    forceHead (sat_pool profile.values 0 17) (fun tail => stripKnown (tail) u229)
  have u3026 : truth profile.values (Atom.bad 0 0 17) = false :=
    forceHead (sat_bad_pool profile.values 0 0 17) (fun tail => stripKnown (tail) u230)
  have u203 : truth profile.values (Atom.cut 0 1 8) = false :=
    forceHead (sat_cut_left profile.values 0 1 8) (fun tail => stripKnown (tail) inv2)
  have u204 : truth profile.values (Atom.pool 0 9) = false :=
    forceHead (sat_pool profile.values 0 9) (fun tail => stripKnown (tail) u203)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (sat_bad_pool profile.values 0 0 9) (fun tail => stripKnown (tail) u204)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) inv2)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_left profile.values 0 1 24) (fun tail => stripKnown (tail) inv2)
  have u241 : truth profile.values (Atom.cut 0 1 20) = false :=
    forceHead (sat_cut_left profile.values 0 1 20) (fun tail => stripKnown (tail) inv2)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) inv2)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) inv2)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_right profile.values 0 1 6) (fun tail => stripKnown (tail) inv7)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (sat_cut_left profile.values 0 2 5) (fun tail => stripKnown (tail) inv3)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) u5)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    forceHead (sat_bad_pool profile.values 0 0 7) (fun tail => stripKnown (tail) u202)
  have u195 : truth profile.values (Atom.cut 0 1 4) = false :=
    forceHead (sat_cut_right profile.values 0 1 4) (fun tail => stripKnown (tail) u5)
  have u196 : truth profile.values (Atom.pool 0 5) = false :=
    forceHead (sat_pool profile.values 0 5) (fun tail => stripKnown (tail) u195)
  have u2978 : truth profile.values (Atom.bad 0 0 5) = false :=
    forceHead (sat_bad_pool profile.values 0 0 5) (fun tail => stripKnown (tail) u196)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u240 : truth profile.values (Atom.cut 0 4 17) = false :=
    forceHead (sat_cut_left profile.values 0 4 17) (fun tail => stripKnown (tail) u5)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) inv7)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) inv7)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) inv7)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) inv3)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) inv33)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_right profile.values 0 16 34) (fun tail => stripKnown (tail) inv35)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) u396) u397)
  have u2519 : truth profile.values (Atom.bad 0 2 50) = false :=
    forceHead (sat_bad_pool profile.values 0 2 50) (fun tail => stripKnown (tail) u398)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) inv33)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_left profile.values 0 2 40) (fun tail => stripKnown (tail) inv3)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_right profile.values 0 8 34) (fun tail => stripKnown (tail) inv35)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (sat_cut_left profile.values 0 2 36) (fun tail => stripKnown (tail) inv3)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_right profile.values 0 6 32) (fun tail => stripKnown (tail) inv33)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_right profile.values 0 4 34) (fun tail => stripKnown (tail) inv35)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u456 : truth profile.values (Atom.cut 0 24 34) = false :=
    forceHead (sat_cut_right profile.values 0 24 34) (fun tail => stripKnown (tail) inv35)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_right profile.values 0 20 34) (fun tail => stripKnown (tail) inv35)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_right profile.values 0 17 34) (fun tail => stripKnown (tail) inv35)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_right profile.values 0 12 34) (fun tail => stripKnown (tail) inv35)
  have u461 : truth profile.values (Atom.cut 0 2 56) = false :=
    forceHead (sat_cut_left profile.values 0 2 56) (fun tail => stripKnown (tail) inv3)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (sat_cut_left profile.values 0 2 52) (fun tail => stripKnown (tail) inv3)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_left profile.values 0 2 49) (fun tail => stripKnown (tail) inv3)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (sat_cut_left profile.values 0 2 44) (fun tail => stripKnown (tail) inv3)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) inv3)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (sat_cut_left profile.values 0 2 13) (fun tail => stripKnown (tail) inv3)
  have u455 : truth profile.values (Atom.cut 0 26 32) = false :=
    forceHead (sat_cut_right profile.values 0 26 32) (fun tail => stripKnown (tail) inv33)
  have u443 : truth profile.values (Atom.cut 0 24 32) = false :=
    forceHead (sat_cut_right profile.values 0 24 32) (fun tail => stripKnown (tail) inv33)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) inv33)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) inv33)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) inv33)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 9 (by decide)) inv130) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 25 (by decide)) u138) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) u154)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 13 (by decide)) u134) (fun tail => tail)
  have u3172 : truth profile.values (Atom.bad 2 13 61) = false :=
    forceHead (sat_bad_own profile.values 2 13 61) (fun tail => stripKnown (tail) u142)
  have u3171 : truth profile.values (Atom.bad 2 13 15) = false :=
    forceHead (sat_bad_own profile.values 2 13 15) (fun tail => stripKnown (tail) u142)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 3 (by decide)) inv130) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 7 (by decide)) u132) (fun tail => tail)
  have u3225 : truth profile.values (Atom.bad 2 7 63) = false :=
    forceHead (sat_bad_own profile.values 2 7 63) (fun tail => stripKnown (tail) u136)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 17 (by decide)) inv130) (fun tail => tail)
  have u3043 : truth profile.values (Atom.bad 2 17 63) = false :=
    forceHead (sat_bad_own profile.values 2 17 63) (fun tail => stripKnown (tail) u146)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    forceHead (sat_bad_own profile.values 2 9 63) (fun tail => stripKnown (tail) u138)
  have u3133 : truth profile.values (Atom.bad 2 5 63) = false :=
    forceHead (sat_bad_own profile.values 2 5 63) (fun tail => stripKnown (tail) u134)
  have u2238 : truth profile.values (Atom.bad 2 50 62) = false :=
    forceHead (sat_bad_own profile.values 2 50 62) (fun tail => stripKnown (tail) inv179)
  have u2237 : truth profile.values (Atom.bad 2 50 51) = false :=
    forceHead (sat_bad_own profile.values 2 50 51) (fun tail => stripKnown (tail) inv179)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) inv179)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) inv99)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) inv99)
  have u862 : truth profile.values (Atom.cut 1 28 34) = false :=
    forceHead (sat_cut_right profile.values 1 28 34) (fun tail => stripKnown (tail) inv99)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_right profile.values 1 6 32) (fun tail => stripKnown (tail) u97)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u861 : truth profile.values (Atom.cut 1 30 32) = false :=
    forceHead (sat_cut_right profile.values 1 30 32) (fun tail => stripKnown (tail) u97)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u2082 : truth profile.values (Atom.bad 1 48 50) = false :=
    forceHead (sat_bad_pool profile.values 1 48 50) (fun tail => stripKnown (tail) u756)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 218) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2283) inv2282) u3075)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 74) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2097) inv2096) u3165)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 654) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2096) u2097) u2098)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 50 63) u2494) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (sat_cut_right profile.values 0 8 38) (fun tail => stripKnown (tail) u39)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (sat_cut_right profile.values 0 16 38) (fun tail => stripKnown (tail) u39)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 18 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u460 : truth profile.values (Atom.cut 0 8 50) = false :=
    forceHead (sat_cut_right profile.values 0 8 50) (fun tail => stripKnown (tail) u51)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (sat_cut_right profile.values 0 10 36) (fun tail => stripKnown (tail) u37)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (sat_cut_right profile.values 0 18 36) (fun tail => stripKnown (tail) u37)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 18 (by decide)) (fun tail => stripKnown (tail) u19)
  have u262 : truth profile.values (Atom.cut 0 8 18) = false :=
    forceHead (sat_cut_right profile.values 0 8 18) (fun tail => stripKnown (tail) u19)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_left profile.values 0 18 33) (fun tail => stripKnown (tail) u19)
  have u457 : truth profile.values (Atom.cut 0 18 40) = false :=
    forceHead (sat_cut_left profile.values 0 18 40) (fun tail => stripKnown (tail) u19)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_right profile.values 0 3 48) (fun tail => stripKnown (tail) u49)
  have u445 : truth profile.values (Atom.cut 0 8 48) = false :=
    forceHead (sat_cut_right profile.values 0 8 48) (fun tail => stripKnown (tail) u49)
  have u459 : truth profile.values (Atom.cut 0 10 48) = false :=
    forceHead (sat_cut_right profile.values 0 10 48) (fun tail => stripKnown (tail) u49)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_left profile.values 0 5 8) (fun tail => stripKnown (tail) u6)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (sat_cut_left profile.values 0 5 10) (fun tail => stripKnown (tail) u6)
  have u239 : truth profile.values (Atom.cut 0 5 16) = false :=
    forceHead (sat_cut_left profile.values 0 5 16) (fun tail => stripKnown (tail) u6)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (sat_cut_left profile.values 0 9 16) (fun tail => stripKnown (tail) u10)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) u13)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (sat_cut_right profile.values 0 10 16) (fun tail => stripKnown (tail) u17)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_left profile.values 0 16 35) (fun tail => stripKnown (tail) u17)
  have u444 : truth profile.values (Atom.cut 0 16 40) = false :=
    forceHead (sat_cut_left profile.values 0 16 40) (fun tail => stripKnown (tail) u17)
  have u458 : truth profile.values (Atom.cut 0 16 42) = false :=
    forceHead (sat_cut_left profile.values 0 16 42) (fun tail => stripKnown (tail) u17)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (sat_pool profile.values 0 58) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u455) u456) u457) u458) u459) u460) u461)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (sat_pool profile.values 0 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u399) u400) u401) u402) u403) u404) u405)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (sat_pool profile.values 0 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u239) u240) u241)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (sat_cut_right profile.values 0 7 8) (fun tail => stripKnown (tail) u9)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (sat_cut_left profile.values 0 8 17) (fun tail => stripKnown (tail) u9)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (sat_pool profile.values 0 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u257) u258) u259)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) u222) u223) u224) u225) u226) u227)
  have u3027 : truth profile.values (Atom.bad 0 0 46) = false :=
    forceHead (sat_bad_pool profile.values 0 0 46) (fun tail => stripKnown (tail) u372)
  have u3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    forceHead (sat_bad_pool profile.values 0 0 54) (fun tail => stripKnown (tail) u426)
  have u264 : truth profile.values (Atom.pool 0 26) = false :=
    forceHead (sat_pool profile.values 0 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u261) u262) u263)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (sat_pool profile.values 0 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u443) u444) u445)
  have u2979 : truth profile.values (Atom.bad 0 0 58) = false :=
    forceHead (sat_bad_pool profile.values 0 0 58) (fun tail => stripKnown (tail) u462)
  have u2038 : truth profile.values (Atom.bad 0 1 51) = false :=
    forceHead (sat_bad_pool profile.values 0 1 51) (fun tail => stripKnown (tail) u406)
  have u2039 : truth profile.values (Atom.bad 0 1 13) = false :=
    forceHead (sat_bad_pool profile.values 0 1 13) (fun tail => stripKnown (tail) u216)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    forceHead (sat_bad_pool profile.values 0 0 21) (fun tail => stripKnown (tail) u242)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (sat_bad_pool profile.values 0 0 25) (fun tail => stripKnown (tail) u260)
  have u2518 : truth profile.values (Atom.bad 0 2 15) = false :=
    forceHead (sat_bad_pool profile.values 0 2 15) (fun tail => stripKnown (tail) u228)
  have u1812 : truth profile.values (Atom.bad 1 46 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 446) u3027) u3026) (fun tail => stripKnown (tail) u3043)
  have u1780 : truth profile.values (Atom.bad 1 54 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 392) u3015) u3014) (fun tail => stripKnown (tail) u3065)
  have u2977 : truth profile.values (Atom.bad 0 0 26) = false :=
    forceHead (sat_bad_pool profile.values 0 0 26) (fun tail => stripKnown (tail) u264)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (sat_bad_pool profile.values 0 0 56) (fun tail => stripKnown (tail) u446)
  have u1680 : truth profile.values (Atom.bad 1 58 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 374) u2979) u2978) (fun tail => stripKnown (tail) u3133)
  have u2236 : truth profile.values (Atom.bad 1 12 62) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 690) u2039) u2038) inv2235) (fun tail => stripKnown (stripKnown (tail) u2237) u2238)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) u2972) (fun tail => stripKnown (tail) u3143)
  have u1766 : truth profile.values (Atom.bad 1 38 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 473) u3009) u3008) (fun tail => stripKnown (tail) u3075)
  have u2081 : truth profile.values (Atom.bad 1 48 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 398) u2519) u2518) u2082) (fun tail => stripKnown (stripKnown (tail) u3171) u3172)
  have u111 : truth profile.values (Atom.value 1 46) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 46 63) u1812) (fun tail => tail)
  have u119 : truth profile.values (Atom.value 1 54) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 54 63) u1780) (fun tail => tail)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 617) u2977) u2976) (fun tail => stripKnown (tail) inv3136)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 377) u2819) u2818) (fun tail => stripKnown (tail) u3225)
  have u123 : truth profile.values (Atom.value 1 58) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 58 63) u1680) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 62) u2236) (fun tail => tail)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 12 62) u2236) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 38 63) u1766) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 61) u2081) (fun tail => tail)
  have u109 : truth profile.values (Atom.value 1 44) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 44 46 (by decide)) (fun tail => stripKnown (tail) u111)
  have u868 : truth profile.values (Atom.cut 1 16 46) = false :=
    forceHead (sat_cut_right profile.values 1 16 46) (fun tail => stripKnown (tail) u111)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 22 54 (by decide)) (fun tail => stripKnown (tail) u119)
  have u117 : truth profile.values (Atom.value 1 52) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 52 54 (by decide)) (fun tail => stripKnown (tail) u119)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 26 63) u1676) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  have u874 : truth profile.values (Atom.cut 1 4 58) = false :=
    forceHead (sat_cut_right profile.values 1 4 58) (fun tail => stripKnown (tail) u123)
  have u870 : truth profile.values (Atom.cut 1 12 50) = false :=
    forceHead (sat_cut_left profile.values 1 12 50) (fun tail => stripKnown (tail) u77)
  have u866 : truth profile.values (Atom.cut 1 20 42) = false :=
    forceHead (sat_cut_right profile.values 1 20 42) (fun tail => stripKnown (tail) u107)
  have u864 : truth profile.values (Atom.cut 1 24 38) = false :=
    forceHead (sat_cut_right profile.values 1 24 38) (fun tail => stripKnown (tail) u103)
  have u869 : truth profile.values (Atom.cut 1 14 48) = false :=
    forceHead (sat_cut_right profile.values 1 14 48) (fun tail => stripKnown (tail) u113)
  have u867 : truth profile.values (Atom.cut 1 18 44) = false :=
    forceHead (sat_cut_right profile.values 1 18 44) (fun tail => stripKnown (tail) u109)
  have u865 : truth profile.values (Atom.cut 1 22 40) = false :=
    forceHead (sat_cut_left profile.values 1 22 40) (fun tail => stripKnown (tail) u87)
  have u871 : truth profile.values (Atom.cut 1 10 52) = false :=
    forceHead (sat_cut_right profile.values 1 10 52) (fun tail => stripKnown (tail) u117)
  have u863 : truth profile.values (Atom.cut 1 26 36) = false :=
    forceHead (sat_cut_left profile.values 1 26 36) (fun tail => stripKnown (tail) u91)
  have u873 : truth profile.values (Atom.cut 1 6 56) = false :=
    forceHead (sat_cut_right profile.values 1 6 56) (fun tail => stripKnown (tail) u121)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 62) u876) u861) u862) u863) u864) u865) u866) u867) u868) u869) u870) u871) inv872) u873) u874) u875

theorem step7770 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 34), false), ((Atom.bad 0 0 42), true), ((Atom.value 2 1), false)] := by
  classical
  by_contra hfalse
  have inv99 : truth profile.values (Atom.value 1 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), false)) (List.Mem.head _) h)
  have inv2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 42), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 9 (by decide)) inv130) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 42 (by decide)) inv99) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (stripKnown (step7369 profile) u138) (fun tail => stripKnown (tail) inv99)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (stripKnown (step7378 profile) u21) (fun tail => tail)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) inv2973) (fun tail => stripKnown (stripKnown (tail) u1666) u3143)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 21) u2972) u242

theorem step7771 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 9), true), ((Atom.value 1 8), true), ((Atom.value 0 34), true), ((Atom.value 0 2), true), ((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.bad 2 37 63), true), ((Atom.value 2 50), false)] := by
  classical
  by_contra hfalse
  have inv74 : truth profile.values (Atom.value 1 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 9), true)) (List.Mem.head _) h)
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv35 : truth profile.values (Atom.value 0 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3 : truth profile.values (Atom.value 0 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 37 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv179 : truth profile.values (Atom.value 2 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 50), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u573 : truth profile.values (Atom.cut 1 1 12) = false :=
    forceHead (step7713 profile) (fun tail => tail)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (step7719 profile) (fun tail => tail)
  have u872 : truth profile.values (Atom.cut 1 8 54) = false :=
    forceHead (sat_cut_left profile.values 1 8 54) (fun tail => stripKnown (tail) inv73)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) inv73)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) inv73)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) inv33)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_left profile.values 0 2 40) (fun tail => stripKnown (tail) inv3)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_right profile.values 0 8 34) (fun tail => stripKnown (tail) inv35)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (step7770 profile) (fun tail => stripKnown (stripKnown (tail) u2973) inv130)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) u99)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) u99)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_right profile.values 1 6 32) (fun tail => stripKnown (tail) u97)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 9 (by decide)) inv130) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 25 (by decide)) u138) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) u154)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) inv179)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_right profile.values 1 4 9) (fun tail => stripKnown (tail) inv74)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_left profile.values 1 9 16) (fun tail => stripKnown (tail) inv74)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (sat_pool profile.values 1 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u571) u572) u573)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (sat_pool profile.values 1 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u615) u616) u617)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u2235 : truth profile.values (Atom.bad 1 12 13) = false :=
    forceHead (sat_bad_pool profile.values 1 12 13) (fun tail => stripKnown (tail) u574)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 218) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2283) u2282) u3075)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 654) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2096) u2097) u2098)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (stripKnown (step7769 profile) u99) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u7) u2282) u2235) u2096) u872) inv35) inv3) inv33) inv130) inv3136) inv179)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 1 5 (by decide)) u2) u6

theorem step7772 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 7), false), ((Atom.cut 1 3 4), true)] := by
  classical
  by_contra hfalse
  have inv560 : truth profile.values (Atom.pool 1 7) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 7), false)) (List.Mem.head _) h)
  have inv557 : truth profile.values (Atom.cut 1 3 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 4), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u558 : truth profile.values (Atom.cut 1 2 5) = false :=
    forceHead (step7387 profile) (fun tail => tail)
  have u559 : truth profile.values (Atom.cut 1 1 6) = false :=
    forceHead (step7710 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 7) inv560) inv557) u558) u559

theorem step7773 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 11), false), ((Atom.cut 1 3 8), true)] := by
  classical
  by_contra hfalse
  have inv568 : truth profile.values (Atom.pool 1 11) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 11), false)) (List.Mem.head _) h)
  have inv565 : truth profile.values (Atom.cut 1 3 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 8), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u566 : truth profile.values (Atom.cut 1 2 9) = false :=
    forceHead (step7389 profile) (fun tail => tail)
  have u567 : truth profile.values (Atom.cut 1 1 10) = false :=
    forceHead (step7712 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 11) inv568) inv565) u566) u567

theorem step7774 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 4 9), true), ((Atom.pool 1 13), false), ((Atom.cut 1 5 8), true)] := by
  classical
  by_contra hfalse
  have inv572 : truth profile.values (Atom.cut 1 4 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 9), true)) (List.Mem.head _) h)
  have inv574 : truth profile.values (Atom.pool 1 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 13), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv571 : truth profile.values (Atom.cut 1 5 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u573 : truth profile.values (Atom.cut 1 1 12) = false :=
    forceHead (step7713 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 13) inv574) inv571) inv572) u573

theorem step7775 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 4 10), true), ((Atom.pool 1 14), false), ((Atom.cut 1 6 8), true)] := by
  classical
  by_contra hfalse
  have inv576 : truth profile.values (Atom.cut 1 4 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 10), true)) (List.Mem.head _) h)
  have inv578 : truth profile.values (Atom.pool 1 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 14), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv575 : truth profile.values (Atom.cut 1 6 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u577 : truth profile.values (Atom.cut 1 2 12) = false :=
    forceHead (step7390 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 14) inv578) inv575) inv576) u577

theorem step7776 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 15), false), ((Atom.cut 1 4 11), true), ((Atom.cut 1 5 10), true), ((Atom.cut 1 7 8), true), ((Atom.cut 1 6 9), true), ((Atom.cut 1 3 12), true)] := by
  classical
  by_contra hfalse
  have inv586 : truth profile.values (Atom.pool 1 15) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 15), false)) (List.Mem.head _) h)
  have inv582 : truth profile.values (Atom.cut 1 4 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 11), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv581 : truth profile.values (Atom.cut 1 5 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv579 : truth profile.values (Atom.cut 1 7 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv580 : truth profile.values (Atom.cut 1 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv583 : truth profile.values (Atom.cut 1 3 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u585 : truth profile.values (Atom.cut 1 1 14) = false :=
    forceHead (step7714 profile) (fun tail => tail)
  have u584 : truth profile.values (Atom.cut 1 2 13) = false :=
    forceHead (step7391 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 15) inv586) inv579) inv580) inv581) inv582) inv583) u584) u585

end BinaryPMMS
