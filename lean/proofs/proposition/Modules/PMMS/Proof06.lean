import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof03
import PMMS.Proof04
import PMMS.Proof05

namespace BinaryPMMS

theorem step7495 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 19), true), ((Atom.value 0 3), true), ((Atom.cut 0 1 50), true), ((Atom.pool 0 51), false)] := by
  classical
  by_contra hfalse
  have inv20 : truth profile.values (Atom.value 0 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 19), true)) (List.Mem.head _) h)
  have inv4 : truth profile.values (Atom.value 0 3) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv405 : truth profile.values (Atom.cut 0 1 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) inv4)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_left profile.values 0 2 49) (fun tail => stripKnown (tail) u3)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_left profile.values 0 3 48) (fun tail => stripKnown (tail) inv4)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 19 (by decide)) (fun tail => stripKnown (tail) inv20)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 18 19 (by decide)) (fun tail => stripKnown (tail) inv20)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_left profile.values 0 19 32) (fun tail => stripKnown (tail) inv20)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 17 (by decide)) (fun tail => stripKnown (tail) u18)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_left profile.values 0 17 34) (fun tail => stripKnown (tail) u18)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_left profile.values 0 18 33) (fun tail => stripKnown (tail) u19)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_left profile.values 0 16 35) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 51) inv406) u399) u400) u401) u402) u403) u404) inv405

theorem step7496 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 3), false), ((Atom.bad 0 32 60), true), ((Atom.bad 0 32 35), true), ((Atom.value 2 28), false)] := by
  classical
  by_contra hfalse
  have inv68 : truth profile.values (Atom.value 1 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 3), false)) (List.Mem.head _) h)
  have inv2868 : truth profile.values (Atom.bad 0 32 60) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 32 60), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2867 : truth profile.values (Atom.bad 0 32 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 32 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv157 : truth profile.values (Atom.value 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 28), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1612 : truth profile.values (Atom.bad 2 28 60) = false :=
    forceHead (sat_bad_own profile.values 2 28 60) (fun tail => stripKnown (tail) inv157)
  have u1611 : truth profile.values (Atom.bad 2 28 31) = false :=
    forceHead (sat_bad_own profile.values 2 28 31) (fun tail => stripKnown (tail) inv157)
  have u2672 : truth profile.values (Atom.bad 1 3 31) = false :=
    forceHead (sat_bad_own profile.values 1 3 31) (fun tail => stripKnown (tail) inv68)
  have u2673 : truth profile.values (Atom.bad 1 3 35) = false :=
    forceHead (sat_bad_own profile.values 1 3 35) (fun tail => stripKnown (tail) inv68)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 238) inv2867) inv2868) u2673) u2672) u1612) u1611

theorem step7500 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 36), true), ((Atom.cut 1 4 40), true), ((Atom.value 2 54), false), ((Atom.cut 1 3 16), true), ((Atom.bad 0 19 63), true), ((Atom.bad 0 0 19), true), ((Atom.value 0 1), true), ((Atom.cut 0 4 40), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv101 : truth profile.values (Atom.value 1 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 36), true)) (List.Mem.head _) h)
  have inv713 : truth profile.values (Atom.cut 1 4 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 40), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv183 : truth profile.values (Atom.value 2 54) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 54), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv591 : truth profile.values (Atom.cut 1 3 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2865 : truth profile.values (Atom.bad 0 0 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 19), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv355 : truth profile.values (Atom.cut 0 4 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have u2342 : truth profile.values (Atom.bad 2 54 62) = false :=
    forceHead (sat_bad_own profile.values 2 54 62) (fun tail => stripKnown (tail) inv183)
  have u2341 : truth profile.values (Atom.bad 2 54 55) = false :=
    forceHead (sat_bad_own profile.values 2 54 55) (fun tail => stripKnown (tail) inv183)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 36 (by decide)) (fun tail => stripKnown (tail) inv101)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_right profile.values 1 8 36) (fun tail => stripKnown (tail) inv101)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7492 profile) u97) inv2865) inv591) u712) inv713) u2342) u2341) inv1421) inv2) inv355) inv141

theorem step7501 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 36), false), ((Atom.bad 2 0 52), true), ((Atom.bad 0 11 63), true), ((Atom.bad 0 8 62), true), ((Atom.bad 0 8 61), true), ((Atom.bad 2 2 10), true), ((Atom.bad 2 1 9), true), ((Atom.cut 2 3 8), true), ((Atom.bad 0 8 10), true), ((Atom.bad 0 8 9), true)] := by
  classical
  by_contra hfalse
  have inv101 : truth profile.values (Atom.value 1 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 36), false)) (List.Mem.head _) h)
  have inv1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 52), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 11 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2997 : truth profile.values (Atom.bad 0 8 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 62), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2935 : truth profile.values (Atom.bad 0 8 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3048 : truth profile.values (Atom.bad 2 1 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv923 : truth profile.values (Atom.cut 2 3 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2936 : truth profile.values (Atom.bad 0 8 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv2996 : truth profile.values (Atom.bad 0 8 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have u102 : truth profile.values (Atom.value 1 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 36 37 (by decide)) inv101) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 36 38 (by decide)) inv101) (fun tail => tail)
  have u117 : truth profile.values (Atom.value 1 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 36 52 (by decide)) inv101) (fun tail => tail)
  have u118 : truth profile.values (Atom.value 1 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 37 53 (by decide)) u102) (fun tail => tail)
  have u119 : truth profile.values (Atom.value 1 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 38 54 (by decide)) u103) (fun tail => tail)
  have u1390 : truth profile.values (Atom.bad 1 52 63) = false :=
    forceHead (sat_bad_own profile.values 1 52 63) (fun tail => stripKnown (tail) u117)
  have u2540 : truth profile.values (Atom.bad 1 53 55) = false :=
    forceHead (sat_bad_own profile.values 1 53 55) (fun tail => stripKnown (tail) u118)
  have u2541 : truth profile.values (Atom.bad 1 53 61) = false :=
    forceHead (sat_bad_own profile.values 1 53 61) (fun tail => stripKnown (tail) u118)
  have u1878 : truth profile.values (Atom.bad 1 54 55) = false :=
    forceHead (sat_bad_own profile.values 1 54 55) (fun tail => stripKnown (tail) u119)
  have u1879 : truth profile.values (Atom.bad 1 54 62) = false :=
    forceHead (sat_bad_own profile.values 1 54 62) (fun tail => stripKnown (tail) u119)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 333) inv1389) u1390) (fun tail => stripKnown (tail) inv1392)
  have u2101 : truth profile.values (Atom.bad 2 2 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 340) inv2935) inv2936) u2541) u2540) inv2102) (fun tail => tail)
  have u3047 : truth profile.values (Atom.bad 2 1 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 338) inv2997) inv2996) u1879) u1878) inv3048) (fun tail => tail)
  have u926 : truth profile.values (Atom.pool 2 11) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 11) u1391) (fun tail => tail)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 2 55) u2101) (fun tail => tail)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 1 55) u3047) (fun tail => tail)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) u131)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) u130)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 11) u926) inv923) u924) u925

theorem step7502 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 8), false), ((Atom.cut 1 3 16), true), ((Atom.bad 0 19 63), true), ((Atom.bad 2 0 24), true), ((Atom.bad 2 4 12), true), ((Atom.bad 2 2 10), true), ((Atom.bad 2 1 9), true), ((Atom.cut 2 3 8), true), ((Atom.bad 0 0 19), true), ((Atom.bad 0 8 10), true), ((Atom.value 0 1), true), ((Atom.value 1 35), false), ((Atom.value 0 4), true), ((Atom.bad 2 20 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv9 : truth profile.values (Atom.value 0 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 8), false)) (List.Mem.head _) h)
  have inv591 : truth profile.values (Atom.cut 1 3 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1551 : truth profile.values (Atom.bad 2 4 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3048 : truth profile.values (Atom.bad 2 1 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv923 : truth profile.values (Atom.cut 2 3 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2865 : truth profile.values (Atom.bad 0 0 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 19), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv2936 : truth profile.values (Atom.bad 0 8 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have u203 : truth profile.values (Atom.cut 0 1 8) = false :=
    forceHead (sat_cut_left profile.values 0 1 8) (fun tail => stripKnown (tail) inv2)
  have u204 : truth profile.values (Atom.pool 0 9) = false :=
    forceHead (sat_pool profile.values 0 9) (fun tail => stripKnown (tail) u203)
  have u2996 : truth profile.values (Atom.bad 0 8 9) = false :=
    forceHead (sat_bad_pool profile.values 0 8 9) (fun tail => stripKnown (tail) u204)
  have u116 : truth profile.values (Atom.value 1 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 35 51 (by decide)) inv100) (fun tail => tail)
  have u2741 : truth profile.values (Atom.bad 1 51 59) = false :=
    forceHead (sat_bad_own profile.values 1 51 59) (fun tail => stripKnown (tail) u116)
  have u2740 : truth profile.values (Atom.bad 1 51 55) = false :=
    forceHead (sat_bad_own profile.values 1 51 55) (fun tail => stripKnown (tail) u116)
  have u104 : truth profile.values (Atom.value 1 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 35 39 (by decide)) inv100) (fun tail => tail)
  have u2761 : truth profile.values (Atom.bad 1 39 63) = false :=
    forceHead (sat_bad_own profile.values 1 39 63) (fun tail => stripKnown (tail) u104)
  have u2729 : truth profile.values (Atom.bad 1 35 43) = false :=
    forceHead (sat_bad_own profile.values 1 35 43) (fun tail => stripKnown (tail) inv100)
  have u2728 : truth profile.values (Atom.bad 1 35 55) = false :=
    forceHead (sat_bad_own profile.values 1 35 55) (fun tail => stripKnown (tail) inv100)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) inv5)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u2829 : truth profile.values (Atom.bad 0 8 12) = false :=
    forceHead (sat_bad_pool profile.values 0 8 12) (fun tail => stripKnown (tail) u212)
  have u355 : truth profile.values (Atom.cut 0 4 40) = false :=
    forceHead (sat_cut_left profile.values 0 4 40) (fun tail => stripKnown (tail) inv5)
  have u10 : truth profile.values (Atom.value 0 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 9 (by decide)) inv9) (fun tail => tail)
  have u25 : truth profile.values (Atom.value 0 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 24 (by decide)) inv9) (fun tail => tail)
  have u2828 : truth profile.values (Atom.bad 0 8 59) = false :=
    forceHead (sat_bad_own profile.values 0 8 59) (fun tail => stripKnown (tail) inv9)
  have u2834 : truth profile.values (Atom.bad 0 8 43) = false :=
    forceHead (sat_bad_own profile.values 0 8 43) (fun tail => stripKnown (tail) inv9)
  have u2835 : truth profile.values (Atom.bad 0 8 28) = false :=
    forceHead (sat_bad_own profile.values 0 8 28) (fun tail => stripKnown (tail) inv9)
  have u2935 : truth profile.values (Atom.bad 0 8 61) = false :=
    forceHead (sat_bad_own profile.values 0 8 61) (fun tail => stripKnown (tail) inv9)
  have u2997 : truth profile.values (Atom.bad 0 8 62) = false :=
    forceHead (sat_bad_own profile.values 0 8 62) (fun tail => stripKnown (tail) inv9)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step7368 profile) (fun tail => stripKnown (stripKnown (tail) inv9) u104)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 11 (by decide)) u10) (fun tail => tail)
  have u2760 : truth profile.values (Atom.bad 0 24 63) = false :=
    forceHead (sat_bad_own profile.values 0 24 63) (fun tail => stripKnown (tail) u25)
  have u1550 : truth profile.values (Atom.bad 2 4 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 346) u2828) u2829) u2741) u2740) inv1551) (fun tail => tail)
  have u1574 : truth profile.values (Atom.bad 2 20 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 427) u2834) u2835) u2729) u2728) inv1575) (fun tail => tail)
  have u1124 : truth profile.values (Atom.cut 2 16 36) = false :=
    forceHead (sat_cut_left profile.values 2 16 36) (fun tail => stripKnown (tail) u145)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 256) u2760) u2761) inv1312) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 4 55) u1550) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 20 55) u1574) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1125 : truth profile.values (Atom.cut 2 4 48) = false :=
    forceHead (sat_cut_left profile.values 2 4 48) (fun tail => stripKnown (tail) u133)
  have u1123 : truth profile.values (Atom.cut 2 20 32) = false :=
    forceHead (sat_cut_left profile.values 2 20 32) (fun tail => stripKnown (tail) u149)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step7318 profile) (fun tail => stripKnown (stripKnown (tail) u1050) u1046)
  have u1126 : truth profile.values (Atom.pool 2 52) = false :=
    forceHead (sat_pool profile.values 2 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1123) u1124) u1125)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 54 (by decide)) u167) (fun tail => tail)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (sat_bad_pool profile.values 2 0 52) (fun tail => stripKnown (tail) u1126)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (step7501 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1392) u1389) u2997) u2935) inv2102) inv3048) inv923) inv2936) u2996)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 36 (by decide)) (fun tail => stripKnown (tail) u101)
  have u713 : truth profile.values (Atom.cut 1 4 40) = true :=
    forceHead (stripKnown (step7500 profile) u101) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u183) inv591) inv1421) inv2865) inv2) u355) inv141)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 4 40) u713) u69

theorem step7503 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 16), false), ((Atom.value 1 35), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv17 : truth profile.values (Atom.value 0 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 16), false)) (List.Mem.head _) h)
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2689 : truth profile.values (Atom.bad 1 35 51) = false :=
    forceHead (sat_bad_own profile.values 1 35 51) (fun tail => stripKnown (tail) inv100)
  have u2688 : truth profile.values (Atom.bad 1 35 47) = false :=
    forceHead (sat_bad_own profile.values 1 35 47) (fun tail => stripKnown (tail) inv100)
  have u1597 : truth profile.values (Atom.bad 2 12 28) = false :=
    forceHead (sat_bad_own profile.values 2 12 28) (fun tail => stripKnown (tail) inv141)
  have u1596 : truth profile.values (Atom.bad 2 12 47) = false :=
    forceHead (sat_bad_own profile.values 2 12 47) (fun tail => stripKnown (tail) inv141)
  have u2857 : truth profile.values (Atom.bad 0 16 51) = false :=
    forceHead (sat_bad_own profile.values 0 16 51) (fun tail => stripKnown (tail) inv17)
  have u2858 : truth profile.values (Atom.bad 0 16 28) = false :=
    forceHead (sat_bad_own profile.values 0 16 28) (fun tail => stripKnown (tail) inv17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 319) u2857) u2858) u2689) u2688) u1597) u1596

theorem step7504 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 3), true), ((Atom.value 0 1), true), ((Atom.value 1 35), false), ((Atom.value 0 4), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv4 : truth profile.values (Atom.value 0 3) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), true)) (List.Mem.head _) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) inv2)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) inv2)
  have u235 : truth profile.values (Atom.cut 0 1 18) = false :=
    forceHead (sat_cut_left profile.values 0 1 18) (fun tail => stripKnown (tail) inv2)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step7503 profile) (fun tail => stripKnown (stripKnown (tail) inv100) inv141)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) inv5)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) inv141)
  have u116 : truth profile.values (Atom.value 1 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 35 51 (by decide)) inv100) (fun tail => tail)
  have u2677 : truth profile.values (Atom.bad 1 51 63) = false :=
    forceHead (sat_bad_own profile.values 1 51 63) (fun tail => stripKnown (tail) u116)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 400) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2864) u2677) u1586)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 51) u2863) (fun tail => tail)
  have u2729 : truth profile.values (Atom.bad 1 35 43) = false :=
    forceHead (sat_bad_own profile.values 1 35 43) (fun tail => stripKnown (tail) inv100)
  have u2728 : truth profile.values (Atom.bad 1 35 55) = false :=
    forceHead (sat_bad_own profile.values 1 35 55) (fun tail => stripKnown (tail) inv100)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) inv100)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) inv5)
  have u1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    forceHead (sat_bad_pool profile.values 2 20 28) (fun tail => stripKnown (tail) inv992)
  have u1486 : truth profile.values (Atom.bad 2 8 28) = false :=
    forceHead (sat_bad_pool profile.values 2 8 28) (fun tail => stripKnown (tail) inv992)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) inv4)
  have u233 : truth profile.values (Atom.cut 0 3 16) = false :=
    forceHead (sat_cut_left profile.values 0 3 16) (fun tail => stripKnown (tail) inv4)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) inv4)
  have u205 : truth profile.values (Atom.cut 0 2 8) = false :=
    forceHead (sat_cut_left profile.values 0 2 8) (fun tail => stripKnown (tail) u3)
  have u234 : truth profile.values (Atom.cut 0 2 17) = false :=
    forceHead (sat_cut_left profile.values 0 2 17) (fun tail => stripKnown (tail) u3)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u206 : truth profile.values (Atom.pool 0 10) = false :=
    forceHead (sat_pool profile.values 0 10) (fun tail => stripKnown (tail) u205)
  have u236 : truth profile.values (Atom.pool 0 19) = false :=
    forceHead (sat_pool profile.values 0 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u233) u234) u235)
  have u2867 : truth profile.values (Atom.bad 0 32 35) = false :=
    forceHead (sat_bad_pool profile.values 0 32 35) (fun tail => stripKnown (tail) u316)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u2936 : truth profile.values (Atom.bad 0 8 10) = false :=
    forceHead (sat_bad_pool profile.values 0 8 10) (fun tail => stripKnown (tail) u206)
  have u2865 : truth profile.values (Atom.bad 0 0 19) = false :=
    forceHead (sat_bad_pool profile.values 0 0 19) (fun tail => stripKnown (tail) u236)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 481) u2869) (fun tail => stripKnown (stripKnown (tail) u2669) u1608)
  have u276 : truth profile.values (Atom.pool 0 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 28) u2870) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (step7450 profile) (fun tail => stripKnown (tail) u276)
  have u2726 : truth profile.values (Atom.bad 0 20 55) = false :=
    forceHead (sat_bad_own profile.values 0 20 55) (fun tail => stripKnown (tail) u21)
  have u2727 : truth profile.values (Atom.bad 0 20 28) = false :=
    forceHead (sat_bad_own profile.values 0 20 28) (fun tail => stripKnown (tail) u21)
  have u1485 : truth profile.values (Atom.bad 2 8 43) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 301) u2726) u2727) u2728) u2729) u1486) (fun tail => tail)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 8 43) u1485) (fun tail => tail)
  have u919 : truth profile.values (Atom.cut 2 1 8) = false :=
    forceHead (sat_cut_right profile.values 2 1 8) (fun tail => stripKnown (tail) u137)
  have u921 : truth profile.values (Atom.cut 2 2 8) = false :=
    forceHead (sat_cut_right profile.values 2 2 8) (fun tail => stripKnown (tail) u137)
  have u923 : truth profile.values (Atom.cut 2 3 8) = false :=
    forceHead (sat_cut_right profile.values 2 3 8) (fun tail => stripKnown (tail) u137)
  have u927 : truth profile.values (Atom.cut 2 4 8) = false :=
    forceHead (sat_cut_right profile.values 2 4 8) (fun tail => stripKnown (tail) u137)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u920 : truth profile.values (Atom.pool 2 9) = false :=
    forceHead (sat_pool profile.values 2 9) (fun tail => stripKnown (tail) u919)
  have u922 : truth profile.values (Atom.pool 2 10) = false :=
    forceHead (sat_pool profile.values 2 10) (fun tail => stripKnown (tail) u921)
  have u928 : truth profile.values (Atom.pool 2 12) = false :=
    forceHead (sat_pool profile.values 2 12) (fun tail => stripKnown (tail) u927)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u3048 : truth profile.values (Atom.bad 2 1 9) = false :=
    forceHead (sat_bad_pool profile.values 2 1 9) (fun tail => stripKnown (tail) u920)
  have u2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    forceHead (sat_bad_pool profile.values 2 2 10) (fun tail => stripKnown (tail) u922)
  have u1551 : truth profile.values (Atom.bad 2 4 12) = false :=
    forceHead (sat_bad_pool profile.values 2 4 12) (fun tail => stripKnown (tail) u928)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (step7495 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv4) u405) u406)
  have u1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    forceHead (sat_bad_own profile.values 0 19 63) (fun tail => stripKnown (tail) u20)
  have u274 : truth profile.values (Atom.cut 0 8 20) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 28) u276) u273) (fun tail => stripKnown (tail) u275)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 8 20) u274) (fun tail => tail)
  have u591 : truth profile.values (Atom.cut 1 3 16) = true :=
    forceHead (stripKnown (step7502 profile) u9) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1421) u1312) u1551) u2102) u3048) u923) u2865) u2936) inv2) inv100) inv5) u1575) inv141)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 3 16) u591) (fun tail => tail)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 3 16) u591) (fun tail => tail)
  have u2868 : truth profile.values (Atom.bad 0 32 60) = true :=
    forceHead (stripKnown (step7496 profile) u68) (fun tail => stripKnown (stripKnown (tail) u2867) u157)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (step7491 profile) u81) (fun tail => stripKnown (tail) inv141)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 60) u2868) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7296 profile) u36) u35) u406) u34) u399

theorem step7505 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 1), true), ((Atom.value 2 24), false), ((Atom.bad 2 24 59), true), ((Atom.value 1 35), false), ((Atom.value 0 4), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.head _) h)
  have inv153 : truth profile.values (Atom.value 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  have u1364 : truth profile.values (Atom.bad 2 24 63) = false :=
    forceHead (sat_bad_own profile.values 2 24 63) (fun tail => stripKnown (tail) inv153)
  have u104 : truth profile.values (Atom.value 1 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 35 39 (by decide)) inv100) (fun tail => tail)
  have u2761 : truth profile.values (Atom.bad 1 39 63) = false :=
    forceHead (sat_bad_own profile.values 1 39 63) (fun tail => stripKnown (tail) u104)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step7503 profile) (fun tail => stripKnown (stripKnown (tail) inv100) inv141)
  have u255 : truth profile.values (Atom.cut 0 8 16) = false :=
    forceHead (sat_cut_right profile.values 0 8 16) (fun tail => stripKnown (tail) u17)
  have u256 : truth profile.values (Atom.pool 0 24) = false :=
    forceHead (sat_pool profile.values 0 24) (fun tail => stripKnown (tail) u255)
  have u2817 : truth profile.values (Atom.bad 0 0 24) = false :=
    forceHead (sat_bad_pool profile.values 0 0 24) (fun tail => stripKnown (tail) u256)
  have u2816 : truth profile.values (Atom.bad 0 0 39) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 472) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2817) u2761) u1364)
  have u334 : truth profile.values (Atom.pool 0 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 39) u2816) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 25 (by decide)) inv153) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) u154)
  have u231 : truth profile.values (Atom.cut 0 2 16) = false :=
    forceHead (sat_cut_right profile.values 0 2 16) (fun tail => stripKnown (tail) u17)
  have u232 : truth profile.values (Atom.pool 0 18) = false :=
    forceHead (sat_pool profile.values 0 18) (fun tail => stripKnown (tail) u231)
  have u2515 : truth profile.values (Atom.bad 0 2 18) = false :=
    forceHead (sat_bad_pool profile.values 0 2 18) (fun tail => stripKnown (tail) u232)
  have u197 : truth profile.values (Atom.cut 0 2 4) = false :=
    forceHead (sat_cut_right profile.values 0 2 4) (fun tail => stripKnown (tail) inv5)
  have u198 : truth profile.values (Atom.pool 0 6) = false :=
    forceHead (sat_pool profile.values 0 6) (fun tail => stripKnown (tail) u197)
  have u2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    forceHead (sat_bad_pool profile.values 0 2 6) (fun tail => stripKnown (tail) u198)
  have u355 : truth profile.values (Atom.cut 0 4 40) = false :=
    forceHead (sat_cut_left profile.values 0 4 40) (fun tail => stripKnown (tail) inv5)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) inv5)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_pool profile.values 2 24 28) (fun tail => stripKnown (tail) inv992)
  have u193 : truth profile.values (Atom.cut 0 1 2) = false :=
    forceHead (sat_cut_left profile.values 0 1 2) (fun tail => stripKnown (tail) inv2)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_left profile.values 0 1 38) (fun tail => stripKnown (tail) inv2)
  have u194 : truth profile.values (Atom.pool 0 3) = false :=
    forceHead (sat_pool profile.values 0 3) (fun tail => stripKnown (tail) u193)
  have u2662 : truth profile.values (Atom.bad 0 2 3) = false :=
    forceHead (sat_bad_pool profile.values 0 2 3) (fun tail => stripKnown (tail) u194)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (step7504 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2) inv100) inv5) inv992) inv141)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (step7490 profile) (fun tail => stripKnown (stripKnown (tail) u4) inv153)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (step7493 profile) u4) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2) inv153) inv1503) u355) inv992) inv141)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step7489 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u36) inv1503) u1504)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step7491 profile) (fun tail => stripKnown (stripKnown (tail) u36) inv141)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 36 (by decide)) (fun tail => stripKnown (tail) u101)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (sat_cut_right profile.values 1 1 24) (fun tail => stripKnown (tail) u89)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_right profile.values 1 6 32) (fun tail => stripKnown (tail) u97)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step7488 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2515) u1313) u2662) inv153) u2611) inv141)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (sat_pool profile.values 1 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u615) u616) u617)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (sat_cut_left profile.values 0 2 37) (fun tail => stripKnown (tail) u3)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 218) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2283) u2282) u3075)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) u7)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_right profile.values 0 3 36) (fun tail => stripKnown (tail) u37)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) u33)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 39) u334) u327) u328) u329) u330) u331) u332) u333

theorem step7506 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 24), false), ((Atom.bad 2 24 59), true), ((Atom.value 1 35), false), ((Atom.value 0 4), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv153 : truth profile.values (Atom.value 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), false)) (List.Mem.head _) h)
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_pool profile.values 2 24 28) (fun tail => stripKnown (tail) inv992)
  have u2043 : truth profile.values (Atom.bad 2 12 62) = false :=
    forceHead (sat_bad_own profile.values 2 12 62) (fun tail => stripKnown (tail) inv141)
  have u2042 : truth profile.values (Atom.bad 2 12 13) = false :=
    forceHead (sat_bad_own profile.values 2 12 13) (fun tail => stripKnown (tail) inv141)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 26 (by decide)) inv153) (fun tail => tail)
  have u2162 : truth profile.values (Atom.bad 2 26 31) = false :=
    forceHead (sat_bad_own profile.values 2 26 31) (fun tail => stripKnown (tail) u155)
  have u2163 : truth profile.values (Atom.bad 2 26 58) = false :=
    forceHead (sat_bad_own profile.values 2 26 58) (fun tail => stripKnown (tail) u155)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (step7505 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv153) inv1503) inv100) inv5) inv992) inv141)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 3 (by decide)) u2) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 5 (by decide)) u2) (fun tail => tail)
  have u2038 : truth profile.values (Atom.bad 0 1 51) = false :=
    forceHead (sat_bad_own profile.values 0 1 51) (fun tail => stripKnown (tail) u2)
  have u2039 : truth profile.values (Atom.bad 0 1 13) = false :=
    forceHead (sat_bad_own profile.values 0 1 13) (fun tail => stripKnown (tail) u2)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (stripKnown (step7363 profile) u2) u157) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (step7490 profile) (fun tail => stripKnown (stripKnown (tail) u4) inv153)
  have u1683 : truth profile.values (Atom.bad 0 5 31) = false :=
    forceHead (sat_bad_own profile.values 0 5 31) (fun tail => stripKnown (tail) u6)
  have u1684 : truth profile.values (Atom.bad 0 5 37) = false :=
    forceHead (sat_bad_own profile.values 0 5 37) (fun tail => stripKnown (tail) u6)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step7489 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u36) inv1503) u1504)
  have u679 : truth profile.values (Atom.cut 1 1 36) = false :=
    forceHead (sat_cut_right profile.values 1 1 36) (fun tail => stripKnown (tail) u101)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (sat_cut_right profile.values 1 5 32) (fun tail => stripKnown (tail) u97)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) u69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (sat_pool profile.values 1 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u677) u678) u679)
  have u2160 : truth profile.values (Atom.bad 1 32 37) = false :=
    forceHead (sat_bad_pool profile.values 1 32 37) (fun tail => stripKnown (tail) u680)
  have u2161 : truth profile.values (Atom.bad 1 32 58) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 465) u1684) u1683) u2160) (fun tail => stripKnown (stripKnown (tail) u2162) u2163)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 32 58) u2161) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7473 profile) (fun tail => stripKnown (stripKnown (tail) u820) u99)
  have u2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    forceHead (sat_bad_own profile.values 1 50 51) (fun tail => stripKnown (tail) u115)
  have u2041 : truth profile.values (Atom.bad 1 50 62) = false :=
    forceHead (sat_bad_own profile.values 1 50 62) (fun tail => stripKnown (tail) u115)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 399) u2038) u2039) u2040) u2041) u2042) u2043

theorem step7507 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 1), false), ((Atom.bad 2 0 56), true), ((Atom.bad 2 2 26), true), ((Atom.bad 2 24 59), true), ((Atom.pool 0 51), false), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv2 : truth profile.values (Atom.value 0 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), false)) (List.Mem.head _) h)
  have inv1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 56), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2114 : truth profile.values (Atom.bad 2 2 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_pool profile.values 2 4 28) (fun tail => stripKnown (tail) inv992)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_pool profile.values 2 24 28) (fun tail => stripKnown (tail) inv992)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 3 (by decide)) inv2) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 5 (by decide)) inv2) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 33 (by decide)) inv2) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (stripKnown (step7363 profile) inv2) u157) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 37 (by decide)) u6) (fun tail => tail)
  have u1871 : truth profile.values (Atom.bad 0 33 41) = false :=
    forceHead (sat_bad_own profile.values 0 33 41) (fun tail => stripKnown (tail) u34)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) u99)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_own profile.values 0 35 39) (fun tail => stripKnown (tail) u36)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) u36)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step7489 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u36) inv1503) u1504)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step7491 profile) (fun tail => stripKnown (stripKnown (tail) u36) inv141)
  have u1743 : truth profile.values (Atom.bad 0 37 39) = false :=
    forceHead (sat_bad_own profile.values 0 37 39) (fun tail => stripKnown (tail) u38)
  have u1744 : truth profile.values (Atom.bad 0 37 61) = false :=
    forceHead (sat_bad_own profile.values 0 37 61) (fun tail => stripKnown (tail) u38)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_left profile.values 1 4 24) (fun tail => stripKnown (tail) u69)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) (fun tail => stripKnown (tail) u1608)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u632 : truth profile.values (Atom.cut 1 8 20) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 1 28) u634) u631) (fun tail => stripKnown (tail) u633)
  have u121 : truth profile.values (Atom.value 1 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 56 (by decide)) u89) (fun tail => tail)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u2111 : truth profile.values (Atom.bad 1 24 61) = false :=
    forceHead (sat_bad_own profile.values 1 24 61) (fun tail => stripKnown (tail) u89)
  have u2112 : truth profile.values (Atom.bad 1 24 26) = false :=
    forceHead (sat_bad_own profile.values 1 24 26) (fun tail => stripKnown (tail) u89)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 8 20) u632) (fun tail => tail)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    forceHead (sat_bad_own profile.values 1 56 63) (fun tail => stripKnown (tail) u121)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 126) u1500) u1499) u1560) u1561) (fun tail => stripKnown (tail) u1563)
  have u2113 : truth profile.values (Atom.bad 2 2 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 114) u1744) u1743) u2111) u2112) (fun tail => stripKnown (tail) inv2114)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (step7474 profile) u73) inv406) u1871) (fun tail => tail)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 351) u1313) u1314) (fun tail => stripKnown (tail) inv1316)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 4 39) u1562) (fun tail => tail)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 2 39) u2113) (fun tail => tail)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_right profile.values 2 1 6) (fun tail => stripKnown (tail) u135)
  have u918 : truth profile.values (Atom.pool 2 7) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 7) u1315) (fun tail => tail)
  have u915 : truth profile.values (Atom.cut 2 3 4) = false :=
    forceHead (sat_cut_right profile.values 2 3 4) (fun tail => stripKnown (tail) u133)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) u131)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 7) u918) u915) u916) u917

theorem step7508 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 28), false), ((Atom.cut 1 12 16), true), ((Atom.cut 1 4 24), true), ((Atom.bad 0 35 59), true), ((Atom.bad 0 35 39), true), ((Atom.bad 0 35 43), true), ((Atom.bad 0 35 55), true), ((Atom.bad 0 19 27), true), ((Atom.bad 0 19 55), true), ((Atom.bad 0 7 55), true), ((Atom.bad 0 7 15), true), ((Atom.bad 0 7 39), true), ((Atom.bad 0 7 31), true), ((Atom.bad 0 32 33), true), ((Atom.bad 0 3 63), true), ((Atom.cut 0 1 40), true), ((Atom.bad 2 48 56), true), ((Atom.bad 2 32 56), true), ((Atom.bad 2 0 26), true), ((Atom.cut 2 16 44), true), ((Atom.cut 2 8 52), true), ((Atom.cut 2 8 36), true), ((Atom.cut 2 24 36), true), ((Atom.pool 0 51), false), ((Atom.pool 2 28), true)] := by
  classical
  by_contra hfalse
  have inv634 : truth profile.values (Atom.pool 1 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 28), false)) (List.Mem.head _) h)
  have inv631 : truth profile.values (Atom.cut 1 12 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv633 : truth profile.values (Atom.cut 1 4 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1470 : truth profile.values (Atom.bad 0 19 27) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 27), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1469 : truth profile.values (Atom.bad 0 19 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1336 : truth profile.values (Atom.bad 0 7 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 7 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1335 : truth profile.values (Atom.bad 0 7 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 7 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1318 : truth profile.values (Atom.bad 0 7 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 7 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1317 : truth profile.values (Atom.bad 0 7 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 7 31), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv3028 : truth profile.values (Atom.bad 0 32 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 32 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv1435 : truth profile.values (Atom.bad 0 3 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 3 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv339 : truth profile.values (Atom.cut 0 1 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 48 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv1322 : truth profile.values (Atom.bad 2 32 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 32 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have inv1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) h)
  have inv1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) h)
  have inv1200 : truth profile.values (Atom.cut 2 8 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) h)
  have inv1070 : truth profile.values (Atom.cut 2 8 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) h)
  have inv1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) h)
  have u1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    forceHead (sat_bad_pool profile.values 2 20 28) (fun tail => stripKnown (tail) inv992)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_pool profile.values 2 4 28) (fun tail => stripKnown (tail) inv992)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) inv634)
  have u632 : truth profile.values (Atom.cut 1 8 20) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 1 28) inv634) inv631) (fun tail => stripKnown (tail) inv633)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 26 (by decide)) u89) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) u89) (fun tail => tail)
  have u1319 : truth profile.values (Atom.bad 1 24 31) = false :=
    forceHead (sat_bad_own profile.values 1 24 31) (fun tail => stripKnown (tail) u89)
  have u1320 : truth profile.values (Atom.bad 1 24 56) = false :=
    forceHead (sat_bad_own profile.values 1 24 56) (fun tail => stripKnown (tail) u89)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 8 20) u632) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 26 30 (by decide)) u91) (fun tail => tail)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u125 : truth profile.values (Atom.value 1 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 28 60 (by decide)) u93) (fun tail => tail)
  have u1321 : truth profile.values (Atom.bad 2 32 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 594) inv1317) inv1318) u1319) u1320) (fun tail => stripKnown (tail) inv1322)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 126) inv1500) inv1499) u1560) u1561) (fun tail => stripKnown (tail) u1563)
  have u1337 : truth profile.values (Atom.bad 1 8 15) = false :=
    forceHead (sat_bad_own profile.values 1 8 15) (fun tail => stripKnown (tail) u73)
  have u1338 : truth profile.values (Atom.bad 1 8 56) = false :=
    forceHead (sat_bad_own profile.values 1 8 56) (fun tail => stripKnown (tail) u73)
  have u1556 : truth profile.values (Atom.bad 1 8 27) = false :=
    forceHead (sat_bad_own profile.values 1 8 27) (fun tail => stripKnown (tail) u73)
  have u1557 : truth profile.values (Atom.bad 1 8 44) = false :=
    forceHead (sat_bad_own profile.values 1 8 44) (fun tail => stripKnown (tail) u73)
  have u1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    forceHead (sat_bad_own profile.values 1 8 43) (fun tail => stripKnown (tail) u73)
  have u1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    forceHead (sat_bad_own profile.values 1 8 28) (fun tail => stripKnown (tail) u73)
  have u1830 : truth profile.values (Atom.bad 1 30 31) = false :=
    forceHead (sat_bad_own profile.values 1 30 31) (fun tail => stripKnown (tail) u95)
  have u1831 : truth profile.values (Atom.bad 1 30 62) = false :=
    forceHead (sat_bad_own profile.values 1 30 62) (fun tail => stripKnown (tail) u95)
  have u1436 : truth profile.values (Atom.bad 1 60 63) = false :=
    forceHead (sat_bad_own profile.values 1 60 63) (fun tail => stripKnown (tail) u125)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 32 39) u1321) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 4 39) u1562) (fun tail => tail)
  have u1339 : truth profile.values (Atom.bad 2 48 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 675) inv1335) inv1336) u1337) u1338) (fun tail => stripKnown (tail) inv1340)
  have u1574 : truth profile.values (Atom.bad 2 20 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 207) inv1482) inv1481) u1572) u1573) (fun tail => stripKnown (tail) u1575)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_right profile.values 2 1 32) (fun tail => stripKnown (tail) u161)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_right profile.values 2 5 32) (fun tail => stripKnown (tail) u161)
  have u1069 : truth profile.values (Atom.cut 2 12 32) = false :=
    forceHead (sat_cut_right profile.values 2 12 32) (fun tail => stripKnown (tail) u161)
  have u1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    forceHead (sat_cut_right profile.values 2 28 32) (fun tail => stripKnown (tail) u161)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u1071 : truth profile.values (Atom.cut 2 4 40) = false :=
    forceHead (sat_cut_left profile.values 2 4 40) (fun tail => stripKnown (tail) u133)
  have u1201 : truth profile.values (Atom.cut 2 4 56) = false :=
    forceHead (sat_cut_left profile.values 2 4 56) (fun tail => stripKnown (tail) u133)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 48 55) u1339) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 20 55) u1574) (fun tail => tail)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1072 : truth profile.values (Atom.pool 2 44) = false :=
    forceHead (sat_pool profile.values 2 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1069) inv1070) u1071)
  have u1199 : truth profile.values (Atom.cut 2 12 48) = false :=
    forceHead (sat_cut_right profile.values 2 12 48) (fun tail => stripKnown (tail) u177)
  have u1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    forceHead (sat_cut_left profile.values 2 20 40) (fun tail => stripKnown (tail) u149)
  have u3035 : truth profile.values (Atom.bad 2 1 33) = false :=
    forceHead (sat_bad_pool profile.values 2 1 33) (fun tail => stripKnown (tail) u1026)
  have u1559 : truth profile.values (Atom.bad 2 36 44) = false :=
    forceHead (sat_bad_pool profile.values 2 36 44) (fun tail => stripKnown (tail) u1072)
  have u1202 : truth profile.values (Atom.pool 2 60) = false :=
    forceHead (sat_pool profile.values 2 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1195) inv1196) u1197) inv1198) u1199) inv1200) u1201)
  have u1558 : truth profile.values (Atom.bad 2 36 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 531) inv1470) inv1469) u1556) u1557) (fun tail => stripKnown (tail) u1559)
  have u1438 : truth profile.values (Atom.bad 2 0 60) = false :=
    forceHead (sat_bad_pool profile.values 2 0 60) (fun tail => stripKnown (tail) u1202)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 36 55) u1558) (fun tail => tail)
  have u1437 : truth profile.values (Atom.bad 2 0 3) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 360) inv1435) u1436) (fun tail => stripKnown (tail) u1438)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_right profile.values 2 1 36) (fun tail => stripKnown (tail) u165)
  have u910 : truth profile.values (Atom.pool 2 3) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 3) u1437) (fun tail => tail)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u909 : truth profile.values (Atom.cut 2 1 2) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 3) u910) (fun tail => tail)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 1 2) u909) (fun tail => tail)
  have u131 : truth profile.values (Atom.value 2 2) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 1 2) u909) (fun tail => tail)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 111) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1676) u1677) inv1678)
  have u3034 : truth profile.values (Atom.bad 2 1 31) = false :=
    forceHead (sat_bad_own profile.values 2 1 31) (fun tail => stripKnown (tail) u130)
  have u135 : truth profile.values (Atom.value 2 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 6 (by decide)) u131) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 63) u1675) (fun tail => tail)
  have u3029 : truth profile.values (Atom.bad 0 32 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 122) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv3028) u1831) u1830) u3035) u3034)
  have u1871 : truth profile.values (Atom.bad 0 33 41) = true :=
    forceHead (stripKnown (stripKnown (step7474 profile) u73) inv406) (fun tail => stripKnown (tail) u135)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 62) u3029) (fun tail => tail)
  have u340 : truth profile.values (Atom.pool 0 41) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 33 41) u1871) (fun tail => tail)
  have u338 : truth profile.values (Atom.cut 0 8 33) = false :=
    forceHead (sat_cut_right profile.values 0 8 33) (fun tail => stripKnown (tail) u34)
  have u337 : truth profile.values (Atom.cut 0 9 32) = false :=
    forceHead (sat_cut_right profile.values 0 9 32) (fun tail => stripKnown (tail) u33)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 41) u340) u337) u338) inv339

theorem step7509 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), true), ((Atom.pool 1 35), false), ((Atom.cut 1 3 16), true), ((Atom.bad 0 19 63), true), ((Atom.value 0 1), true), ((Atom.bad 2 0 24), true), ((Atom.bad 2 4 12), true), ((Atom.bad 2 2 10), true), ((Atom.bad 2 1 9), true), ((Atom.cut 2 3 8), true), ((Atom.value 1 35), false), ((Atom.value 0 4), true), ((Atom.bad 2 20 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), true)) (List.Mem.head _) h)
  have inv674 : truth profile.values (Atom.pool 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv591 : truth profile.values (Atom.cut 1 3 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1551 : truth profile.values (Atom.bad 2 4 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv3048 : truth profile.values (Atom.bad 2 1 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv923 : truth profile.values (Atom.cut 2 3 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u2664 : truth profile.values (Atom.bad 1 1 3) = false :=
    forceHead (step7423 profile) (fun tail => tail)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) inv2)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3028 : truth profile.values (Atom.bad 0 32 33) = false :=
    forceHead (sat_bad_pool profile.values 0 32 33) (fun tail => stripKnown (tail) u310)
  have u193 : truth profile.values (Atom.cut 0 1 2) = false :=
    forceHead (sat_cut_left profile.values 0 1 2) (fun tail => stripKnown (tail) inv2)
  have u194 : truth profile.values (Atom.pool 0 3) = false :=
    forceHead (sat_pool profile.values 0 3) (fun tail => stripKnown (tail) u193)
  have u2662 : truth profile.values (Atom.bad 0 2 3) = false :=
    forceHead (sat_bad_pool profile.values 0 2 3) (fun tail => stripKnown (tail) u194)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) inv2)
  have u235 : truth profile.values (Atom.cut 0 1 18) = false :=
    forceHead (sat_cut_left profile.values 0 1 18) (fun tail => stripKnown (tail) inv2)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step7503 profile) (fun tail => stripKnown (stripKnown (tail) inv100) inv141)
  have u233 : truth profile.values (Atom.cut 0 3 16) = false :=
    forceHead (sat_cut_right profile.values 0 3 16) (fun tail => stripKnown (tail) u17)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) inv100)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) inv5)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 28 60 (by decide)) u157) (fun tail => tail)
  have u2067 : truth profile.values (Atom.bad 2 60 62) = false :=
    forceHead (sat_bad_own profile.values 2 60 62) (fun tail => stripKnown (tail) u189)
  have u2066 : truth profile.values (Atom.bad 2 60 61) = false :=
    forceHead (sat_bad_own profile.values 2 60 61) (fun tail => stripKnown (tail) u189)
  have u143 : truth profile.values (Atom.value 2 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 14 (by decide)) inv141) (fun tail => tail)
  have u159 : truth profile.values (Atom.value 2 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 30 (by decide)) u143) (fun tail => tail)
  have u2371 : truth profile.values (Atom.bad 2 30 62) = false :=
    forceHead (sat_bad_own profile.values 2 30 62) (fun tail => stripKnown (tail) u159)
  have u2370 : truth profile.values (Atom.bad 2 30 31) = false :=
    forceHead (sat_bad_own profile.values 2 30 31) (fun tail => stripKnown (tail) u159)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u667 : truth profile.values (Atom.cut 1 1 32) = false :=
    forceHead (sat_cut_right profile.values 1 1 32) (fun tail => stripKnown (tail) inv97)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) inv97)
  have u668 : truth profile.values (Atom.pool 1 33) = false :=
    forceHead (sat_pool profile.values 1 33) (fun tail => stripKnown (tail) u667)
  have u2381 : truth profile.values (Atom.bad 1 1 33) = false :=
    forceHead (sat_bad_pool profile.values 1 1 33) (fun tail => stripKnown (tail) u668)
  have u673 : truth profile.values (Atom.cut 1 1 34) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 35) inv674) u671) u672) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 1 34) u673) (fun tail => tail)
  have u2380 : truth profile.values (Atom.bad 1 1 31) = false :=
    forceHead (sat_bad_own profile.values 1 1 31) (fun tail => stripKnown (tail) u66)
  have u2665 : truth profile.values (Atom.bad 1 1 61) = false :=
    forceHead (sat_bad_own profile.values 1 1 61) (fun tail => stripKnown (tail) u66)
  have u3029 : truth profile.values (Atom.bad 0 32 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 241) u3028) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2381) u2380) u2371) u2370)
  have u2663 : truth profile.values (Atom.bad 0 2 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 721) u2662) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2664) u2665) u2067) u2066)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 62) u3029) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 62) u2663) (fun tail => tail)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u205 : truth profile.values (Atom.cut 0 2 8) = false :=
    forceHead (sat_cut_left profile.values 0 2 8) (fun tail => stripKnown (tail) u3)
  have u234 : truth profile.values (Atom.cut 0 2 17) = false :=
    forceHead (sat_cut_left profile.values 0 2 17) (fun tail => stripKnown (tail) u3)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u206 : truth profile.values (Atom.pool 0 10) = false :=
    forceHead (sat_pool profile.values 0 10) (fun tail => stripKnown (tail) u205)
  have u236 : truth profile.values (Atom.pool 0 19) = false :=
    forceHead (sat_pool profile.values 0 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u233) u234) u235)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u2936 : truth profile.values (Atom.bad 0 8 10) = false :=
    forceHead (sat_bad_pool profile.values 0 8 10) (fun tail => stripKnown (tail) u206)
  have u2865 : truth profile.values (Atom.bad 0 0 19) = false :=
    forceHead (sat_bad_pool profile.values 0 0 19) (fun tail => stripKnown (tail) u236)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 481) u2869) (fun tail => stripKnown (stripKnown (tail) u2669) u1608)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step7502 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv591) inv1421) inv1312) inv1551) inv2102) inv3048) inv923) u2865) u2936) inv2) inv100) inv5) inv1575) inv141)
  have u276 : truth profile.values (Atom.pool 0 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 28) u2870) (fun tail => tail)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 28) u276) u273) u274) u275

theorem step7510 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 24 59), true), ((Atom.value 1 35), false), ((Atom.value 0 4), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.head _) h)
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) inv5)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) inv141)
  have u116 : truth profile.values (Atom.value 1 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 35 51 (by decide)) inv100) (fun tail => tail)
  have u2677 : truth profile.values (Atom.bad 1 51 63) = false :=
    forceHead (sat_bad_own profile.values 1 51 63) (fun tail => stripKnown (tail) u116)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 400) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2864) u2677) u1586)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 51) u2863) (fun tail => tail)
  have u1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    forceHead (sat_bad_pool profile.values 2 20 28) (fun tail => stripKnown (tail) inv992)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_pool profile.values 2 24 28) (fun tail => stripKnown (tail) inv992)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u1590 : truth profile.values (Atom.bad 2 12 44) = false :=
    forceHead (sat_bad_own profile.values 2 12 44) (fun tail => stripKnown (tail) inv141)
  have u1589 : truth profile.values (Atom.bad 2 12 31) = false :=
    forceHead (sat_bad_own profile.values 2 12 31) (fun tail => stripKnown (tail) inv141)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (step7506 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1503) inv100) inv5) inv992) inv141)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 24 (by decide)) (fun tail => stripKnown (tail) u153)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 24 (by decide)) (fun tail => stripKnown (tail) u153)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_right profile.values 2 2 24) (fun tail => stripKnown (tail) u153)
  have u1159 : truth profile.values (Atom.cut 2 24 32) = false :=
    forceHead (sat_cut_left profile.values 2 24 32) (fun tail => stripKnown (tail) u153)
  have u1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    forceHead (sat_cut_left profile.values 2 24 36) (fun tail => stripKnown (tail) u153)
  have u919 : truth profile.values (Atom.cut 2 1 8) = false :=
    forceHead (sat_cut_right profile.values 2 1 8) (fun tail => stripKnown (tail) u137)
  have u921 : truth profile.values (Atom.cut 2 2 8) = false :=
    forceHead (sat_cut_right profile.values 2 2 8) (fun tail => stripKnown (tail) u137)
  have u923 : truth profile.values (Atom.cut 2 3 8) = false :=
    forceHead (sat_cut_right profile.values 2 3 8) (fun tail => stripKnown (tail) u137)
  have u927 : truth profile.values (Atom.cut 2 4 8) = false :=
    forceHead (sat_cut_right profile.values 2 4 8) (fun tail => stripKnown (tail) u137)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (sat_cut_left profile.values 2 8 18) (fun tail => stripKnown (tail) u137)
  have u1070 : truth profile.values (Atom.cut 2 8 36) = false :=
    forceHead (sat_cut_left profile.values 2 8 36) (fun tail => stripKnown (tail) u137)
  have u1161 : truth profile.values (Atom.cut 2 8 48) = false :=
    forceHead (sat_cut_left profile.values 2 8 48) (fun tail => stripKnown (tail) u137)
  have u1200 : truth profile.values (Atom.cut 2 8 52) = false :=
    forceHead (sat_cut_left profile.values 2 8 52) (fun tail => stripKnown (tail) u137)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_right profile.values 2 10 16) (fun tail => stripKnown (tail) u145)
  have u1160 : truth profile.values (Atom.cut 2 16 40) = false :=
    forceHead (sat_cut_left profile.values 2 16 40) (fun tail => stripKnown (tail) u145)
  have u1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    forceHead (sat_cut_left profile.values 2 16 44) (fun tail => stripKnown (tail) u145)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (sat_pool profile.values 2 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u977) u978) u979)
  have u1162 : truth profile.values (Atom.pool 2 56) = false :=
    forceHead (sat_pool profile.values 2 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1159) u1160) u1161)
  have u920 : truth profile.values (Atom.pool 2 9) = false :=
    forceHead (sat_pool profile.values 2 9) (fun tail => stripKnown (tail) u919)
  have u922 : truth profile.values (Atom.pool 2 10) = false :=
    forceHead (sat_pool profile.values 2 10) (fun tail => stripKnown (tail) u921)
  have u928 : truth profile.values (Atom.pool 2 12) = false :=
    forceHead (sat_pool profile.values 2 12) (fun tail => stripKnown (tail) u927)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2114 : truth profile.values (Atom.bad 2 2 26) = false :=
    forceHead (sat_bad_pool profile.values 2 2 26) (fun tail => stripKnown (tail) u980)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (sat_bad_pool profile.values 2 0 56) (fun tail => stripKnown (tail) u1162)
  have u1322 : truth profile.values (Atom.bad 2 32 56) = false :=
    forceHead (sat_bad_pool profile.values 2 32 56) (fun tail => stripKnown (tail) u1162)
  have u1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    forceHead (sat_bad_pool profile.values 2 48 56) (fun tail => stripKnown (tail) u1162)
  have u3048 : truth profile.values (Atom.bad 2 1 9) = false :=
    forceHead (sat_bad_pool profile.values 2 1 9) (fun tail => stripKnown (tail) u920)
  have u2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    forceHead (sat_bad_pool profile.values 2 2 10) (fun tail => stripKnown (tail) u922)
  have u1551 : truth profile.values (Atom.bad 2 4 12) = false :=
    forceHead (sat_bad_pool profile.values 2 4 12) (fun tail => stripKnown (tail) u928)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7507 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1316) u2114) inv1503) u406) inv992) inv141)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) u2)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_left profile.values 0 1 40) (fun tail => stripKnown (tail) u2)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (step7504 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2) inv100) inv5) inv992) inv141)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) u4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u1435 : truth profile.values (Atom.bad 0 3 63) = false :=
    forceHead (sat_bad_own profile.values 0 3 63) (fun tail => stripKnown (tail) u4)
  have u3028 : truth profile.values (Atom.bad 0 32 33) = false :=
    forceHead (sat_bad_pool profile.values 0 32 33) (fun tail => stripKnown (tail) u310)
  have u1317 : truth profile.values (Atom.bad 0 7 31) = false :=
    forceHead (sat_bad_own profile.values 0 7 31) (fun tail => stripKnown (tail) u8)
  have u1318 : truth profile.values (Atom.bad 0 7 39) = false :=
    forceHead (sat_bad_own profile.values 0 7 39) (fun tail => stripKnown (tail) u8)
  have u1335 : truth profile.values (Atom.bad 0 7 15) = false :=
    forceHead (sat_bad_own profile.values 0 7 15) (fun tail => stripKnown (tail) u8)
  have u1336 : truth profile.values (Atom.bad 0 7 55) = false :=
    forceHead (sat_bad_own profile.values 0 7 55) (fun tail => stripKnown (tail) u8)
  have u1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    forceHead (sat_bad_own profile.values 0 19 63) (fun tail => stripKnown (tail) u20)
  have u1425 : truth profile.values (Atom.bad 0 19 31) = false :=
    forceHead (sat_bad_own profile.values 0 19 31) (fun tail => stripKnown (tail) u20)
  have u1426 : truth profile.values (Atom.bad 0 19 51) = false :=
    forceHead (sat_bad_own profile.values 0 19 51) (fun tail => stripKnown (tail) u20)
  have u1469 : truth profile.values (Atom.bad 0 19 55) = false :=
    forceHead (sat_bad_own profile.values 0 19 55) (fun tail => stripKnown (tail) u20)
  have u1470 : truth profile.values (Atom.bad 0 19 27) = false :=
    forceHead (sat_bad_own profile.values 0 19 27) (fun tail => stripKnown (tail) u20)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    forceHead (sat_bad_own profile.values 0 35 55) (fun tail => stripKnown (tail) u36)
  have u1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    forceHead (sat_bad_own profile.values 0 35 43) (fun tail => stripKnown (tail) u36)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_own profile.values 0 35 39) (fun tail => stripKnown (tail) u36)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) u36)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step7489 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u36) inv1503) u1504)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step7491 profile) (fun tail => stripKnown (stripKnown (tail) u36) inv141)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_left profile.values 1 4 24) (fun tail => stripKnown (tail) u69)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_right profile.values 1 3 16) (fun tail => stripKnown (tail) u81)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (step7508 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u631) u633) u1500) u1499) u1482) u1481) u1470) u1469) u1336) u1335) u1318) u1317) u3028) u1435) u339) u1340) u1322) u1678) u1198) u1200) u1070) u1196) u406) inv992)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) (fun tail => stripKnown (stripKnown (tail) u1607) u1608)
  have u674 : truth profile.values (Atom.pool 1 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 35) u1606) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = true :=
    forceHead (step7509 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u674) u591) u1421) u2) u1312) u1551) u2102) u3048) u923) inv100) inv5) u1575) inv141)
  have u1587 : truth profile.values (Atom.bad 1 32 51) = false :=
    forceHead (sat_bad_own profile.values 1 32 51) (fun tail => stripKnown (tail) u97)
  have u1588 : truth profile.values (Atom.bad 1 32 44) = false :=
    forceHead (sat_bad_own profile.values 1 32 44) (fun tail => stripKnown (tail) u97)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 315) u1426) u1425) u1587) u1588) u1589) u1590

theorem step7511 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), false), ((Atom.value 0 19), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), false)) (List.Mem.head _) h)
  have inv20 : truth profile.values (Atom.value 0 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 19), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1426 : truth profile.values (Atom.bad 0 19 51) = false :=
    forceHead (sat_bad_own profile.values 0 19 51) (fun tail => stripKnown (tail) inv20)
  have u1425 : truth profile.values (Atom.bad 0 19 31) = false :=
    forceHead (sat_bad_own profile.values 0 19 31) (fun tail => stripKnown (tail) inv20)
  have u1590 : truth profile.values (Atom.bad 2 12 44) = false :=
    forceHead (sat_bad_own profile.values 2 12 44) (fun tail => stripKnown (tail) inv141)
  have u1589 : truth profile.values (Atom.bad 2 12 31) = false :=
    forceHead (sat_bad_own profile.values 2 12 31) (fun tail => stripKnown (tail) inv141)
  have u1587 : truth profile.values (Atom.bad 1 32 51) = false :=
    forceHead (sat_bad_own profile.values 1 32 51) (fun tail => stripKnown (tail) inv97)
  have u1588 : truth profile.values (Atom.bad 1 32 44) = false :=
    forceHead (sat_bad_own profile.values 1 32 44) (fun tail => stripKnown (tail) inv97)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 315) u1426) u1425) u1587) u1588) u1589) u1590

theorem step7512 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 1), true), ((Atom.value 1 35), false), ((Atom.value 0 4), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.head _) h)
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = true :=
    forceHead (step7510 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv100) inv5) inv992) inv141)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 59) u1503) (fun tail => tail)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 24 (by decide)) (fun tail => stripKnown (tail) u153)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u927 : truth profile.values (Atom.cut 2 4 8) = false :=
    forceHead (sat_cut_right profile.values 2 4 8) (fun tail => stripKnown (tail) u137)
  have u928 : truth profile.values (Atom.pool 2 12) = false :=
    forceHead (sat_pool profile.values 2 12) (fun tail => stripKnown (tail) u927)
  have u1551 : truth profile.values (Atom.bad 2 4 12) = false :=
    forceHead (sat_bad_pool profile.values 2 4 12) (fun tail => stripKnown (tail) u928)
  have u921 : truth profile.values (Atom.cut 2 2 8) = false :=
    forceHead (sat_cut_right profile.values 2 2 8) (fun tail => stripKnown (tail) u137)
  have u922 : truth profile.values (Atom.pool 2 10) = false :=
    forceHead (sat_pool profile.values 2 10) (fun tail => stripKnown (tail) u921)
  have u2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    forceHead (sat_bad_pool profile.values 2 2 10) (fun tail => stripKnown (tail) u922)
  have u919 : truth profile.values (Atom.cut 2 1 8) = false :=
    forceHead (sat_cut_right profile.values 2 1 8) (fun tail => stripKnown (tail) u137)
  have u920 : truth profile.values (Atom.pool 2 9) = false :=
    forceHead (sat_pool profile.values 2 9) (fun tail => stripKnown (tail) u919)
  have u3048 : truth profile.values (Atom.bad 2 1 9) = false :=
    forceHead (sat_bad_pool profile.values 2 1 9) (fun tail => stripKnown (tail) u920)
  have u1161 : truth profile.values (Atom.cut 2 8 48) = false :=
    forceHead (sat_cut_left profile.values 2 8 48) (fun tail => stripKnown (tail) u137)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 24 (by decide)) (fun tail => stripKnown (tail) u153)
  have u1160 : truth profile.values (Atom.cut 2 16 40) = false :=
    forceHead (sat_cut_left profile.values 2 16 40) (fun tail => stripKnown (tail) u145)
  have u1159 : truth profile.values (Atom.cut 2 24 32) = false :=
    forceHead (sat_cut_left profile.values 2 24 32) (fun tail => stripKnown (tail) u153)
  have u1162 : truth profile.values (Atom.pool 2 56) = false :=
    forceHead (sat_pool profile.values 2 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1159) u1160) u1161)
  have u1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    forceHead (sat_bad_pool profile.values 2 48 56) (fun tail => stripKnown (tail) u1162)
  have u1322 : truth profile.values (Atom.bad 2 32 56) = false :=
    forceHead (sat_bad_pool profile.values 2 32 56) (fun tail => stripKnown (tail) u1162)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (sat_cut_left profile.values 2 8 18) (fun tail => stripKnown (tail) u137)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_right profile.values 2 10 16) (fun tail => stripKnown (tail) u145)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_right profile.values 2 2 24) (fun tail => stripKnown (tail) u153)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (sat_pool profile.values 2 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u977) u978) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    forceHead (sat_cut_left profile.values 2 16 44) (fun tail => stripKnown (tail) u145)
  have u1124 : truth profile.values (Atom.cut 2 16 36) = false :=
    forceHead (sat_cut_left profile.values 2 16 36) (fun tail => stripKnown (tail) u145)
  have u1200 : truth profile.values (Atom.cut 2 8 52) = false :=
    forceHead (sat_cut_left profile.values 2 8 52) (fun tail => stripKnown (tail) u137)
  have u1070 : truth profile.values (Atom.cut 2 8 36) = false :=
    forceHead (sat_cut_left profile.values 2 8 36) (fun tail => stripKnown (tail) u137)
  have u923 : truth profile.values (Atom.cut 2 3 8) = false :=
    forceHead (sat_cut_right profile.values 2 3 8) (fun tail => stripKnown (tail) u137)
  have u1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    forceHead (sat_cut_left profile.values 2 24 36) (fun tail => stripKnown (tail) u153)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step7503 profile) (fun tail => stripKnown (stripKnown (tail) inv100) inv141)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) inv5)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) inv141)
  have u116 : truth profile.values (Atom.value 1 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 35 51 (by decide)) inv100) (fun tail => tail)
  have u2677 : truth profile.values (Atom.bad 1 51 63) = false :=
    forceHead (sat_bad_own profile.values 1 51 63) (fun tail => stripKnown (tail) u116)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 400) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2864) u2677) u1586)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 51) u2863) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) inv100)
  have u2829 : truth profile.values (Atom.bad 0 8 12) = false :=
    forceHead (sat_bad_pool profile.values 0 8 12) (fun tail => stripKnown (tail) u212)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) inv5)
  have u1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    forceHead (sat_bad_pool profile.values 2 20 28) (fun tail => stripKnown (tail) inv992)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_pool profile.values 2 4 28) (fun tail => stripKnown (tail) inv992)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u193 : truth profile.values (Atom.cut 0 1 2) = false :=
    forceHead (sat_cut_left profile.values 0 1 2) (fun tail => stripKnown (tail) inv2)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) inv2)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) inv2)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_left profile.values 0 1 40) (fun tail => stripKnown (tail) inv2)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (step7504 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2) inv100) inv5) inv992) inv141)
  have u194 : truth profile.values (Atom.pool 0 3) = false :=
    forceHead (sat_pool profile.values 0 3) (fun tail => stripKnown (tail) u193)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 11 (by decide)) u4) (fun tail => tail)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) u4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u1435 : truth profile.values (Atom.bad 0 3 63) = false :=
    forceHead (sat_bad_own profile.values 0 3 63) (fun tail => stripKnown (tail) u4)
  have u2662 : truth profile.values (Atom.bad 0 2 3) = false :=
    forceHead (sat_bad_pool profile.values 0 2 3) (fun tail => stripKnown (tail) u194)
  have u3028 : truth profile.values (Atom.bad 0 32 33) = false :=
    forceHead (sat_bad_pool profile.values 0 32 33) (fun tail => stripKnown (tail) u310)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1317 : truth profile.values (Atom.bad 0 7 31) = false :=
    forceHead (sat_bad_own profile.values 0 7 31) (fun tail => stripKnown (tail) u8)
  have u1318 : truth profile.values (Atom.bad 0 7 39) = false :=
    forceHead (sat_bad_own profile.values 0 7 39) (fun tail => stripKnown (tail) u8)
  have u1335 : truth profile.values (Atom.bad 0 7 15) = false :=
    forceHead (sat_bad_own profile.values 0 7 15) (fun tail => stripKnown (tail) u8)
  have u1336 : truth profile.values (Atom.bad 0 7 55) = false :=
    forceHead (sat_bad_own profile.values 0 7 55) (fun tail => stripKnown (tail) u8)
  have u1411 : truth profile.values (Atom.bad 0 11 15) = false :=
    forceHead (sat_bad_own profile.values 0 11 15) (fun tail => stripKnown (tail) u12)
  have u1412 : truth profile.values (Atom.bad 0 11 59) = false :=
    forceHead (sat_bad_own profile.values 0 11 59) (fun tail => stripKnown (tail) u12)
  have u1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    forceHead (sat_bad_own profile.values 0 19 63) (fun tail => stripKnown (tail) u20)
  have u1469 : truth profile.values (Atom.bad 0 19 55) = false :=
    forceHead (sat_bad_own profile.values 0 19 55) (fun tail => stripKnown (tail) u20)
  have u1470 : truth profile.values (Atom.bad 0 19 27) = false :=
    forceHead (sat_bad_own profile.values 0 19 27) (fun tail => stripKnown (tail) u20)
  have u1475 : truth profile.values (Atom.bad 0 19 23) = false :=
    forceHead (sat_bad_own profile.values 0 19 23) (fun tail => stripKnown (tail) u20)
  have u1476 : truth profile.values (Atom.bad 0 19 59) = false :=
    forceHead (sat_bad_own profile.values 0 19 59) (fun tail => stripKnown (tail) u20)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    forceHead (sat_bad_own profile.values 0 35 55) (fun tail => stripKnown (tail) u36)
  have u1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    forceHead (sat_bad_own profile.values 0 35 43) (fun tail => stripKnown (tail) u36)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_own profile.values 0 35 39) (fun tail => stripKnown (tail) u36)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) u36)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step7491 profile) (fun tail => stripKnown (stripKnown (tail) u36) inv141)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_right profile.values 1 3 16) (fun tail => stripKnown (tail) u81)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7511 profile) (fun tail => stripKnown (stripKnown (tail) u20) inv141)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (stripKnown (step7509 profile) u97) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u591) u1421) inv2) u1312) u1551) u2102) u3048) u923) inv100) inv5) u1575) inv141)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) (fun tail => stripKnown (tail) u1608)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u633 : truth profile.values (Atom.cut 1 4 24) = true :=
    forceHead (stripKnown (stripKnown (step7508 profile) u634) u631) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1500) u1499) u1482) u1481) u1470) u1469) u1336) u1335) u1318) u1317) u3028) u1435) u339) u1340) u1322) u1678) u1198) u1200) u1070) u1196) u406) inv992)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 26 (by decide)) u89) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) u89) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u1319 : truth profile.values (Atom.bad 1 24 31) = false :=
    forceHead (sat_bad_own profile.values 1 24 31) (fun tail => stripKnown (tail) u89)
  have u1320 : truth profile.values (Atom.bad 1 24 56) = false :=
    forceHead (sat_bad_own profile.values 1 24 56) (fun tail => stripKnown (tail) u89)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u69 : truth profile.values (Atom.value 1 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 4 24) u633) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 26 30 (by decide)) u91) (fun tail => tail)
  have u125 : truth profile.values (Atom.value 1 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 28 60 (by decide)) u93) (fun tail => tail)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) u1309) u1310) (fun tail => stripKnown (tail) u1312)
  have u1321 : truth profile.values (Atom.bad 2 32 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 594) u1317) u1318) u1319) u1320) (fun tail => stripKnown (tail) u1322)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 126) u1500) u1499) u1560) u1561) (fun tail => stripKnown (tail) u1563)
  have u1413 : truth profile.values (Atom.bad 1 4 15) = false :=
    forceHead (sat_bad_own profile.values 1 4 15) (fun tail => stripKnown (tail) u69)
  have u1414 : truth profile.values (Atom.bad 1 4 52) = false :=
    forceHead (sat_bad_own profile.values 1 4 52) (fun tail => stripKnown (tail) u69)
  have u1465 : truth profile.values (Atom.bad 1 4 55) = false :=
    forceHead (sat_bad_own profile.values 1 4 55) (fun tail => stripKnown (tail) u69)
  have u1466 : truth profile.values (Atom.bad 1 4 12) = false :=
    forceHead (sat_bad_own profile.values 1 4 12) (fun tail => stripKnown (tail) u69)
  have u1477 : truth profile.values (Atom.bad 1 4 23) = false :=
    forceHead (sat_bad_own profile.values 1 4 23) (fun tail => stripKnown (tail) u69)
  have u1478 : truth profile.values (Atom.bad 1 4 44) = false :=
    forceHead (sat_bad_own profile.values 1 4 44) (fun tail => stripKnown (tail) u69)
  have u1830 : truth profile.values (Atom.bad 1 30 31) = false :=
    forceHead (sat_bad_own profile.values 1 30 31) (fun tail => stripKnown (tail) u95)
  have u1831 : truth profile.values (Atom.bad 1 30 62) = false :=
    forceHead (sat_bad_own profile.values 1 30 62) (fun tail => stripKnown (tail) u95)
  have u1436 : truth profile.values (Atom.bad 1 60 63) = false :=
    forceHead (sat_bad_own profile.values 1 60 63) (fun tail => stripKnown (tail) u125)
  have u2219 : truth profile.values (Atom.bad 1 60 61) = false :=
    forceHead (sat_bad_own profile.values 1 60 61) (fun tail => stripKnown (tail) u125)
  have u2220 : truth profile.values (Atom.bad 1 60 62) = false :=
    forceHead (sat_bad_own profile.values 1 60 62) (fun tail => stripKnown (tail) u125)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 32 39) u1321) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 4 39) u1562) (fun tail => tail)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_right profile.values 2 1 32) (fun tail => stripKnown (tail) u161)
  have u1069 : truth profile.values (Atom.cut 2 12 32) = false :=
    forceHead (sat_cut_right profile.values 2 12 32) (fun tail => stripKnown (tail) u161)
  have u1123 : truth profile.values (Atom.cut 2 20 32) = false :=
    forceHead (sat_cut_right profile.values 2 20 32) (fun tail => stripKnown (tail) u161)
  have u1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    forceHead (sat_cut_right profile.values 2 28 32) (fun tail => stripKnown (tail) u161)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1071 : truth profile.values (Atom.cut 2 4 40) = false :=
    forceHead (sat_cut_left profile.values 2 4 40) (fun tail => stripKnown (tail) u133)
  have u1125 : truth profile.values (Atom.cut 2 4 48) = false :=
    forceHead (sat_cut_left profile.values 2 4 48) (fun tail => stripKnown (tail) u133)
  have u1201 : truth profile.values (Atom.cut 2 4 56) = false :=
    forceHead (sat_cut_left profile.values 2 4 56) (fun tail => stripKnown (tail) u133)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1072 : truth profile.values (Atom.pool 2 44) = false :=
    forceHead (sat_pool profile.values 2 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1069) u1070) u1071)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (step7321 profile) (fun tail => stripKnown (stripKnown (tail) u1050) u1046)
  have u1126 : truth profile.values (Atom.pool 2 52) = false :=
    forceHead (sat_pool profile.values 2 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1123) u1124) u1125)
  have u3035 : truth profile.values (Atom.bad 2 1 33) = false :=
    forceHead (sat_bad_pool profile.values 2 1 33) (fun tail => stripKnown (tail) u1026)
  have u1480 : truth profile.values (Atom.bad 2 40 44) = false :=
    forceHead (sat_bad_pool profile.values 2 40 44) (fun tail => stripKnown (tail) u1072)
  have u3209 : truth profile.values (Atom.bad 2 51 55) = false :=
    forceHead (sat_bad_own profile.values 2 51 55) (fun tail => stripKnown (tail) u180)
  have u3210 : truth profile.values (Atom.bad 2 51 59) = false :=
    forceHead (sat_bad_own profile.values 2 51 59) (fun tail => stripKnown (tail) u180)
  have u1416 : truth profile.values (Atom.bad 2 48 52) = false :=
    forceHead (sat_bad_pool profile.values 2 48 52) (fun tail => stripKnown (tail) u1126)
  have u1479 : truth profile.values (Atom.bad 2 40 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 549) u1475) u1476) u1477) u1478) (fun tail => stripKnown (tail) u1480)
  have u2828 : truth profile.values (Atom.bad 0 8 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 665) u2829) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1466) u1465) u3210) u3209)
  have u1415 : truth profile.values (Atom.bad 2 48 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 657) u1411) u1412) u1413) u1414) (fun tail => stripKnown (tail) u1416)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 40 59) u1479) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 8 59) u2828) (fun tail => tail)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 48 59) u1415) (fun tail => tail)
  have u1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    forceHead (sat_cut_right profile.values 2 20 40) (fun tail => stripKnown (tail) u169)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u1199 : truth profile.values (Atom.cut 2 12 48) = false :=
    forceHead (sat_cut_right profile.values 2 12 48) (fun tail => stripKnown (tail) u177)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) u274) u275)
  have u1202 : truth profile.values (Atom.pool 2 60) = false :=
    forceHead (sat_pool profile.values 2 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1195) u1196) u1197) u1198) u1199) u1200) u1201)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    forceHead (sat_bad_pool profile.values 0 0 28) (fun tail => stripKnown (tail) u276)
  have u1438 : truth profile.values (Atom.bad 2 0 60) = false :=
    forceHead (sat_bad_pool profile.values 2 0 60) (fun tail => stripKnown (tail) u1202)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 481) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2870) u2669) u1608)
  have u1437 : truth profile.values (Atom.bad 2 0 3) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 360) u1435) u1436) (fun tail => stripKnown (tail) u1438)
  have u316 : truth profile.values (Atom.pool 0 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 35) u2869) (fun tail => tail)
  have u910 : truth profile.values (Atom.pool 2 3) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 3) u1437) (fun tail => tail)
  have u909 : truth profile.values (Atom.cut 2 1 2) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 3) u910) (fun tail => tail)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 1 2) u909) (fun tail => tail)
  have u3034 : truth profile.values (Atom.bad 2 1 31) = false :=
    forceHead (sat_bad_own profile.values 2 1 31) (fun tail => stripKnown (tail) u130)
  have u3105 : truth profile.values (Atom.bad 2 1 3) = false :=
    forceHead (sat_bad_own profile.values 2 1 3) (fun tail => stripKnown (tail) u130)
  have u3106 : truth profile.values (Atom.bad 2 1 61) = false :=
    forceHead (sat_bad_own profile.values 2 1 61) (fun tail => stripKnown (tail) u130)
  have u3029 : truth profile.values (Atom.bad 0 32 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 122) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3028) u1831) u1830) u3035) u3034)
  have u2663 : truth profile.values (Atom.bad 0 2 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 362) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2662) u2220) u2219) u3105) u3106)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 62) u3029) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 62) u2663) (fun tail => tail)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 35) u316) u313) u314) u315

theorem step7513 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 35), false), ((Atom.value 0 4), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv100 : truth profile.values (Atom.value 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 35), false)) (List.Mem.head _) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_pool profile.values 2 4 28) (fun tail => stripKnown (tail) inv992)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = true :=
    forceHead (step7510 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv100) inv5) inv992) inv141)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 59) u1503) (fun tail => tail)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 24 (by decide)) (fun tail => stripKnown (tail) u153)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (step7512 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv100) inv5) inv992) inv141)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 3 (by decide)) u2) (fun tail => tail)
  have u1894 : truth profile.values (Atom.bad 0 1 39) = false :=
    forceHead (sat_bad_own profile.values 0 1 39) (fun tail => stripKnown (tail) u2)
  have u1895 : truth profile.values (Atom.bad 0 1 25) = false :=
    forceHead (sat_bad_own profile.values 0 1 25) (fun tail => stripKnown (tail) u2)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (stripKnown (step7363 profile) u2) u157) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) u99)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_own profile.values 0 35 39) (fun tail => stripKnown (tail) u36)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) u36)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) (fun tail => stripKnown (tail) u1608)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = false :=
    forceHead (sat_bad_own profile.values 1 24 62) (fun tail => stripKnown (tail) u89)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) u1309) u1310) (fun tail => stripKnown (tail) u1312)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 126) u1500) u1499) u1560) u1561) (fun tail => stripKnown (tail) u1563)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 4 39) u1562) (fun tail => tail)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step7318 profile) (fun tail => stripKnown (stripKnown (tail) u1050) u1046)
  have u2329 : truth profile.values (Atom.bad 2 38 39) = false :=
    forceHead (sat_bad_own profile.values 2 38 39) (fun tail => stripKnown (tail) u167)
  have u2330 : truth profile.values (Atom.bad 2 38 62) = false :=
    forceHead (sat_bad_own profile.values 2 38 62) (fun tail => stripKnown (tail) u167)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 618) u1895) u1894) u2327) u2328) u2329) u2330

theorem step7514 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 3), false), ((Atom.bad 1 48 51), true), ((Atom.bad 1 0 51), true), ((Atom.bad 1 0 39), true), ((Atom.bad 1 0 11), true), ((Atom.bad 1 0 7), true), ((Atom.bad 1 0 43), true), ((Atom.bad 1 0 35), true), ((Atom.cut 1 24 32), true), ((Atom.cut 1 20 32), true), ((Atom.bad 0 0 12), true), ((Atom.bad 2 4 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.head _) h)
  have inv1598 : truth profile.values (Atom.bad 1 48 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 48 51), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 11), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 7), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv801 : truth profile.values (Atom.cut 1 24 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv765 : truth profile.values (Atom.cut 1 20 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u1601 : truth profile.values (Atom.bad 2 12 60) = false :=
    forceHead (sat_bad_own profile.values 2 12 60) (fun tail => stripKnown (tail) inv141)
  have u1600 : truth profile.values (Atom.bad 2 12 15) = false :=
    forceHead (sat_bad_own profile.values 2 12 15) (fun tail => stripKnown (tail) inv141)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) inv141)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) inv4) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 11 (by decide)) inv4) (fun tail => tail)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) inv4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) inv4) (fun tail => tail)
  have u1457 : truth profile.values (Atom.bad 0 3 15) = false :=
    forceHead (sat_bad_own profile.values 0 3 15) (fun tail => stripKnown (tail) inv4)
  have u1458 : truth profile.values (Atom.bad 0 3 51) = false :=
    forceHead (sat_bad_own profile.values 0 3 51) (fun tail => stripKnown (tail) inv4)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u44 : truth profile.values (Atom.value 0 43) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 11 43 (by decide)) u12) (fun tail => tail)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u52 : truth profile.values (Atom.value 0 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 19 51 (by decide)) u20) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_own profile.values 0 35 39) (fun tail => stripKnown (tail) u36)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) u36)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step7491 profile) (fun tail => stripKnown (stripKnown (tail) u36) inv141)
  have u1599 : truth profile.values (Atom.bad 1 48 60) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 396) u1458) u1457) inv1598) (fun tail => stripKnown (stripKnown (tail) u1600) u1601)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1385 : truth profile.values (Atom.bad 0 43 63) = false :=
    forceHead (sat_bad_own profile.values 0 43 63) (fun tail => stripKnown (tail) u44)
  have u1417 : truth profile.values (Atom.bad 0 51 63) = false :=
    forceHead (sat_bad_own profile.values 0 51 63) (fun tail => stripKnown (tail) u52)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) inv1606) (fun tail => stripKnown (tail) u1608)
  have u595 : truth profile.values (Atom.cut 1 4 16) = false :=
    forceHead (sat_cut_right profile.values 1 4 16) (fun tail => stripKnown (tail) u81)
  have u613 : truth profile.values (Atom.cut 1 8 16) = false :=
    forceHead (sat_cut_right profile.values 1 8 16) (fun tail => stripKnown (tail) u81)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) u81)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) u81)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 60) u1599) (fun tail => tail)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 72) u1417) inv1584) (fun tail => stripKnown (tail) u1586)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u596 : truth profile.values (Atom.pool 1 20) = false :=
    forceHead (sat_pool profile.values 1 20) (fun tail => stripKnown (tail) u595)
  have u614 : truth profile.values (Atom.pool 1 24) = false :=
    forceHead (sat_pool profile.values 1 24) (fun tail => stripKnown (tail) u613)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_right profile.values 1 4 48) (fun tail => stripKnown (tail) u113)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_right profile.values 1 8 48) (fun tail => stripKnown (tail) u113)
  have u570 : truth profile.values (Atom.pool 1 12) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 12) u1585) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u1539 : truth profile.values (Atom.bad 1 0 20) = false :=
    forceHead (sat_bad_pool profile.values 1 0 20) (fun tail => stripKnown (tail) u596)
  have u1363 : truth profile.values (Atom.bad 1 0 24) = false :=
    forceHead (sat_bad_pool profile.values 1 0 24) (fun tail => stripKnown (tail) u614)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv765) u766) u767)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv801) u802) u803)
  have u569 : truth profile.values (Atom.cut 1 4 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 1 12) u570) (fun tail => tail)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u1540 : truth profile.values (Atom.bad 2 20 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 180) u1385) inv1538) u1539) (fun tail => tail)
  have u1364 : truth profile.values (Atom.bad 2 24 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 216) u1309) inv1362) u1363) (fun tail => tail)
  have u1546 : truth profile.values (Atom.bad 1 0 52) = false :=
    forceHead (sat_bad_pool profile.values 1 0 52) (fun tail => stripKnown (tail) u768)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = false :=
    forceHead (sat_bad_pool profile.values 1 0 56) (fun tail => stripKnown (tail) u804)
  have u69 : truth profile.values (Atom.value 1 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 4 8) u569) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 4 8) u569) (fun tail => tail)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 126) u1500) u1499) u1560) u1561) (fun tail => stripKnown (tail) inv1563)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 20 63) u1540) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 63) u1364) (fun tail => tail)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 666) u1389) inv1545) u1546) (fun tail => tail)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 702) u1313) inv1369) u1370) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 6 (by decide)) u69) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 12 (by decide)) u69) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 8 10 (by decide)) u73) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 4 39) u1562) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 4 39) u1562) (fun tail => tail)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 20 (by decide)) (fun tail => stripKnown (tail) u149)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_right profile.values 2 2 20) (fun tail => stripKnown (tail) u149)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_left profile.values 2 20 33) (fun tail => stripKnown (tail) u149)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 24 (by decide)) (fun tail => stripKnown (tail) u153)
  have u181 : truth profile.values (Atom.value 2 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 52 63) u1547) (fun tail => tail)
  have u185 : truth profile.values (Atom.value 2 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 56 63) u1371) (fun tail => tail)
  have u87 : truth profile.values (Atom.value 1 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 22 (by decide)) u71) (fun tail => tail)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = false :=
    forceHead (sat_bad_own profile.values 1 12 63) (fun tail => stripKnown (tail) u77)
  have u1662 : truth profile.values (Atom.bad 1 10 63) = false :=
    forceHead (sat_bad_own profile.values 1 10 63) (fun tail => stripKnown (tail) u75)
  have u960 : truth profile.values (Atom.cut 2 4 18) = false :=
    forceHead (sat_cut_left profile.values 2 4 18) (fun tail => stripKnown (tail) u133)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1132 : truth profile.values (Atom.cut 2 4 49) = false :=
    forceHead (sat_cut_left profile.values 2 4 49) (fun tail => stripKnown (tail) u133)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (sat_cut_right profile.values 2 6 16) (fun tail => stripKnown (tail) u145)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (sat_cut_left profile.values 2 16 37) (fun tail => stripKnown (tail) u145)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (sat_pool profile.values 2 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u959) u960) u961)
  have u921 : truth profile.values (Atom.cut 2 2 8) = false :=
    forceHead (sat_cut_right profile.values 2 2 8) (fun tail => stripKnown (tail) u137)
  have u1054 : truth profile.values (Atom.cut 2 8 33) = false :=
    forceHead (sat_cut_left profile.values 2 8 33) (fun tail => stripKnown (tail) u137)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 52 (by decide)) (fun tail => stripKnown (tail) u181)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 48 52 (by decide)) (fun tail => stripKnown (tail) u181)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_right profile.values 2 1 52) (fun tail => stripKnown (tail) u181)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u1776 : truth profile.values (Atom.bad 1 22 63) = false :=
    forceHead (sat_bad_own profile.values 1 22 63) (fun tail => stripKnown (tail) u87)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (step7321 profile) (fun tail => stripKnown (stripKnown (tail) u1050) u1046)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u922 : truth profile.values (Atom.pool 2 10) = false :=
    forceHead (sat_pool profile.values 2 10) (fun tail => stripKnown (tail) u921)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 36 (by decide)) (fun tail => stripKnown (tail) u165)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_right profile.values 2 17 36) (fun tail => stripKnown (tail) u165)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (sat_cut_right profile.values 2 5 48) (fun tail => stripKnown (tail) u177)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_right profile.values 2 1 40) (fun tail => stripKnown (tail) u169)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u1664 : truth profile.values (Atom.bad 2 0 10) = false :=
    forceHead (sat_bad_pool profile.values 2 0 10) (fun tail => stripKnown (tail) u922)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (sat_cut_right profile.values 2 9 32) (fun tail => stripKnown (tail) u161)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (sat_cut_right profile.values 2 21 32) (fun tail => stripKnown (tail) u161)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (sat_pool profile.values 2 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1053) u1054) u1055)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 692) inv2864) (fun tail => stripKnown (stripKnown (tail) u1418) u3192)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (sat_pool profile.values 2 53) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1127) u1128) u1129) u1130) u1131) u1132) u1133)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 51) u2863) (fun tail => tail)
  have u1663 : truth profile.values (Atom.bad 2 0 53) = false :=
    forceHead (sat_bad_pool profile.values 2 0 53) (fun tail => stripKnown (tail) u1134)
  have u1775 : truth profile.values (Atom.bad 0 41 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 93) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1776) u1777) u1778)
  have u1661 : truth profile.values (Atom.bad 0 53 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 30) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1662) u1663) u1664)
  have u42 : truth profile.values (Atom.value 0 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 41 63) u1775) (fun tail => tail)
  have u54 : truth profile.values (Atom.value 0 53) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 53 63) u1661) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 41 (by decide)) (fun tail => stripKnown (tail) u42)
  have u50 : truth profile.values (Atom.value 0 49) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 49 53 (by decide)) (fun tail => stripKnown (tail) u54)
  exact stripKnown (stripKnown (stripKnown (step7328 profile) u50) u406) u34

theorem step7515 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), false), ((Atom.bad 0 0 7), true), ((Atom.value 0 3), true), ((Atom.bad 1 0 51), true), ((Atom.bad 1 0 39), true), ((Atom.bad 1 0 43), true), ((Atom.bad 1 0 35), true), ((Atom.bad 0 0 12), true), ((Atom.bad 0 8 12), true), ((Atom.bad 2 4 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.head _) h)
  have inv2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 7), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv4 : truth profile.values (Atom.value 0 3) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2829 : truth profile.values (Atom.bad 0 8 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) inv4)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) inv141)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 35 39 (by decide)) inv36) (fun tail => tail)
  have u44 : truth profile.values (Atom.value 0 43) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 35 43 (by decide)) inv36) (fun tail => tail)
  have u52 : truth profile.values (Atom.value 0 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 35 51 (by decide)) inv36) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) inv36)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_own profile.values 0 35 39) (fun tail => stripKnown (tail) inv36)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) inv36)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step7491 profile) (fun tail => stripKnown (stripKnown (tail) inv36) inv141)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1385 : truth profile.values (Atom.bad 0 43 63) = false :=
    forceHead (sat_bad_own profile.values 0 43 63) (fun tail => stripKnown (tail) u44)
  have u1417 : truth profile.values (Atom.bad 0 51 63) = false :=
    forceHead (sat_bad_own profile.values 0 51 63) (fun tail => stripKnown (tail) u52)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) inv1606) (fun tail => stripKnown (tail) u1608)
  have u595 : truth profile.values (Atom.cut 1 4 16) = false :=
    forceHead (sat_cut_right profile.values 1 4 16) (fun tail => stripKnown (tail) u81)
  have u613 : truth profile.values (Atom.cut 1 8 16) = false :=
    forceHead (sat_cut_right profile.values 1 8 16) (fun tail => stripKnown (tail) u81)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 72) u1417) inv1584) (fun tail => stripKnown (tail) u1586)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u596 : truth profile.values (Atom.pool 1 20) = false :=
    forceHead (sat_pool profile.values 1 20) (fun tail => stripKnown (tail) u595)
  have u614 : truth profile.values (Atom.pool 1 24) = false :=
    forceHead (sat_pool profile.values 1 24) (fun tail => stripKnown (tail) u613)
  have u570 : truth profile.values (Atom.pool 1 12) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 12) u1585) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u1539 : truth profile.values (Atom.bad 1 0 20) = false :=
    forceHead (sat_bad_pool profile.values 1 0 20) (fun tail => stripKnown (tail) u596)
  have u1363 : truth profile.values (Atom.bad 1 0 24) = false :=
    forceHead (sat_bad_pool profile.values 1 0 24) (fun tail => stripKnown (tail) u614)
  have u569 : truth profile.values (Atom.cut 1 4 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 1 12) u570) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 56 (by decide)) u89) (fun tail => tail)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u1540 : truth profile.values (Atom.bad 2 20 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 180) u1385) inv1538) u1539) (fun tail => tail)
  have u1364 : truth profile.values (Atom.bad 2 24 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 216) u1309) inv1362) u1363) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 4 8) u569) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 4 8) u569) (fun tail => tail)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    forceHead (sat_bad_own profile.values 1 56 63) (fun tail => stripKnown (tail) u121)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 126) u1500) u1499) u1560) u1561) (fun tail => stripKnown (tail) inv1563)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 20 63) u1540) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 63) u1364) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 12 (by decide)) u69) (fun tail => tail)
  have u1465 : truth profile.values (Atom.bad 1 4 55) = false :=
    forceHead (sat_bad_own profile.values 1 4 55) (fun tail => stripKnown (tail) u69)
  have u1466 : truth profile.values (Atom.bad 1 4 12) = false :=
    forceHead (sat_bad_own profile.values 1 4 12) (fun tail => stripKnown (tail) u69)
  have u105 : truth profile.values (Atom.value 1 40) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 8 40 (by decide)) u73) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 4 39) u1562) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 4 39) u1562) (fun tail => tail)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 20 (by decide)) (fun tail => stripKnown (tail) u149)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_right profile.values 2 3 20) (fun tail => stripKnown (tail) u149)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 24 (by decide)) (fun tail => stripKnown (tail) u153)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = false :=
    forceHead (sat_bad_own profile.values 1 12 63) (fun tail => stripKnown (tail) u77)
  have u1300 : truth profile.values (Atom.bad 1 40 63) = false :=
    forceHead (sat_bad_own profile.values 1 40 63) (fun tail => stripKnown (tail) u105)
  have u966 : truth profile.values (Atom.cut 2 4 19) = false :=
    forceHead (sat_cut_left profile.values 2 4 19) (fun tail => stripKnown (tail) u133)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (sat_cut_right profile.values 2 7 16) (fun tail => stripKnown (tail) u145)
  have u1051 : truth profile.values (Atom.cut 2 8 32) = false :=
    forceHead (sat_cut_left profile.values 2 8 32) (fun tail => stripKnown (tail) u137)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (step7321 profile) (fun tail => stripKnown (stripKnown (tail) u1050) u1046)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step7318 profile) (fun tail => stripKnown (stripKnown (tail) u1050) u1046)
  have u1052 : truth profile.values (Atom.pool 2 40) = false :=
    forceHead (sat_pool profile.values 2 40) (fun tail => stripKnown (tail) u1051)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u3209 : truth profile.values (Atom.bad 2 51 55) = false :=
    forceHead (sat_bad_own profile.values 2 51 55) (fun tail => stripKnown (tail) u180)
  have u3210 : truth profile.values (Atom.bad 2 51 59) = false :=
    forceHead (sat_bad_own profile.values 2 51 59) (fun tail => stripKnown (tail) u180)
  have u168 : truth profile.values (Atom.value 2 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 39 (by decide)) u167) (fun tail => tail)
  have u1302 : truth profile.values (Atom.bad 2 0 40) = false :=
    forceHead (sat_bad_pool profile.values 2 0 40) (fun tail => stripKnown (tail) u1052)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 692) inv2864) (fun tail => stripKnown (stripKnown (tail) u1418) u3192)
  have u2828 : truth profile.values (Atom.bad 0 8 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 665) inv2829) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1466) u1465) u3210) u3209)
  have u3228 : truth profile.values (Atom.bad 2 39 63) = false :=
    forceHead (sat_bad_own profile.values 2 39 63) (fun tail => stripKnown (tail) u168)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 51) u2863) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 8 59) u2828) (fun tail => tail)
  have u2760 : truth profile.values (Atom.bad 0 24 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 512) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1363) inv1362) u3228)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (step7495 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv4) u405) u406)
  have u445 : truth profile.values (Atom.cut 0 8 48) = false :=
    forceHead (sat_cut_left profile.values 0 8 48) (fun tail => stripKnown (tail) u9)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 24 63) u2760) (fun tail => tail)
  have u24 : truth profile.values (Atom.value 0 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 19 23 (by decide)) u20) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 24 (by decide)) (fun tail => stripKnown (tail) u25)
  have u443 : truth profile.values (Atom.cut 0 24 32) = false :=
    forceHead (sat_cut_left profile.values 0 24 32) (fun tail => stripKnown (tail) u25)
  have u1299 : truth profile.values (Atom.bad 0 23 63) = false :=
    forceHead (sat_bad_own profile.values 0 23 63) (fun tail => stripKnown (tail) u24)
  have u444 : truth profile.values (Atom.cut 0 16 40) = false :=
    forceHead (sat_cut_left profile.values 0 16 40) (fun tail => stripKnown (tail) u17)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (sat_pool profile.values 0 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u443) u444) u445)
  have u1301 : truth profile.values (Atom.bad 2 0 23) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 270) u1299) u1300) (fun tail => stripKnown (tail) u1302)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (sat_bad_pool profile.values 0 0 56) (fun tail => stripKnown (tail) u446)
  have u970 : truth profile.values (Atom.pool 2 23) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 23) u1301) (fun tail => tail)
  have u3225 : truth profile.values (Atom.bad 2 7 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 377) u2819) inv2818) u1314) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 7 63) u3225) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) u130)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) u131)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 23) u970) u963) u964) u965) u966) u967) u968) u969

theorem step7518 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 12), true), ((Atom.pool 1 28), false), ((Atom.cut 1 12 16), true)] := by
  classical
  by_contra hfalse
  have inv77 : truth profile.values (Atom.value 1 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 12), true)) (List.Mem.head _) h)
  have inv634 : truth profile.values (Atom.pool 1 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 28), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv631 : truth profile.values (Atom.cut 1 12 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) inv77)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) inv77)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_left profile.values 1 4 24) (fun tail => stripKnown (tail) u69)
  have u632 : truth profile.values (Atom.cut 1 8 20) = false :=
    forceHead (sat_cut_left profile.values 1 8 20) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 28) inv634) inv631) u632) u633

theorem step7520 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 51), true), ((Atom.bad 1 35 55), true), ((Atom.bad 1 35 59), true), ((Atom.bad 0 4 39), true), ((Atom.bad 1 35 39), true), ((Atom.bad 1 35 43), true), ((Atom.pool 2 28), true)] := by
  classical
  by_contra hfalse
  have inv180 : truth profile.values (Atom.value 2 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 51), true)) (List.Mem.head _) h)
  have inv2728 : truth profile.values (Atom.bad 1 35 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 55), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2753 : truth profile.values (Atom.bad 1 35 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2750 : truth profile.values (Atom.bad 0 4 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 4 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2752 : truth profile.values (Atom.bad 1 35 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2729 : truth profile.values (Atom.bad 1 35 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_pool profile.values 2 24 28) (fun tail => stripKnown (tail) inv992)
  have u1486 : truth profile.values (Atom.bad 2 8 28) = false :=
    forceHead (sat_bad_pool profile.values 2 8 28) (fun tail => stripKnown (tail) inv992)
  have u148 : truth profile.values (Atom.value 2 19) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 19 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 35 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u178 : truth profile.values (Atom.value 2 49) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 49 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u179 : truth profile.values (Atom.value 2 50) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 50 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u1190 : truth profile.values (Atom.cut 2 8 51) = false :=
    forceHead (sat_cut_right profile.values 2 8 51) (fun tail => stripKnown (tail) inv180)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 17 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u147 : truth profile.values (Atom.value 2 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 18 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u1183 : truth profile.values (Atom.cut 2 19 40) = false :=
    forceHead (sat_cut_left profile.values 2 19 40) (fun tail => stripKnown (tail) u148)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1064 : truth profile.values (Atom.cut 2 8 35) = false :=
    forceHead (sat_cut_right profile.values 2 8 35) (fun tail => stripKnown (tail) u164)
  have u1182 : truth profile.values (Atom.cut 2 24 35) = false :=
    forceHead (sat_cut_right profile.values 2 24 35) (fun tail => stripKnown (tail) u164)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 48 49 (by decide)) (fun tail => stripKnown (tail) u178)
  have u1188 : truth profile.values (Atom.cut 2 10 49) = false :=
    forceHead (sat_cut_right profile.values 2 10 49) (fun tail => stripKnown (tail) u178)
  have u1189 : truth profile.values (Atom.cut 2 9 50) = false :=
    forceHead (sat_cut_right profile.values 2 9 50) (fun tail => stripKnown (tail) u179)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_left profile.values 2 3 40) (fun tail => stripKnown (tail) u132)
  have u1191 : truth profile.values (Atom.cut 2 3 56) = false :=
    forceHead (sat_cut_left profile.values 2 3 56) (fun tail => stripKnown (tail) u132)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 17 (by decide)) (fun tail => stripKnown (tail) u146)
  have u1185 : truth profile.values (Atom.cut 2 17 42) = false :=
    forceHead (sat_cut_left profile.values 2 17 42) (fun tail => stripKnown (tail) u146)
  have u1184 : truth profile.values (Atom.cut 2 18 41) = false :=
    forceHead (sat_cut_left profile.values 2 18 41) (fun tail => stripKnown (tail) u147)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 33 (by decide)) (fun tail => stripKnown (tail) u162)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_right profile.values 2 10 33) (fun tail => stripKnown (tail) u162)
  have u1180 : truth profile.values (Atom.cut 2 26 33) = false :=
    forceHead (sat_cut_right profile.values 2 26 33) (fun tail => stripKnown (tail) u162)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_right profile.values 2 9 34) (fun tail => stripKnown (tail) u163)
  have u1181 : truth profile.values (Atom.cut 2 25 34) = false :=
    forceHead (sat_cut_right profile.values 2 25 34) (fun tail => stripKnown (tail) u163)
  have u1187 : truth profile.values (Atom.cut 2 11 48) = false :=
    forceHead (sat_cut_right profile.values 2 11 48) (fun tail => stripKnown (tail) u177)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) u130)
  have u1193 : truth profile.values (Atom.cut 2 1 58) = false :=
    forceHead (sat_cut_left profile.values 2 1 58) (fun tail => stripKnown (tail) u130)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) u131)
  have u1192 : truth profile.values (Atom.cut 2 2 57) = false :=
    forceHead (sat_cut_left profile.values 2 2 57) (fun tail => stripKnown (tail) u131)
  have u1186 : truth profile.values (Atom.cut 2 16 43) = false :=
    forceHead (sat_cut_left profile.values 2 16 43) (fun tail => stripKnown (tail) u145)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (sat_cut_right profile.values 2 11 32) (fun tail => stripKnown (tail) u161)
  have u1179 : truth profile.values (Atom.cut 2 27 32) = false :=
    forceHead (sat_cut_right profile.values 2 27 32) (fun tail => stripKnown (tail) u161)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (sat_pool profile.values 2 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1061) u1062) u1063) u1064) u1065) u1066) u1067)
  have u1194 : truth profile.values (Atom.pool 2 59) = false :=
    forceHead (sat_pool profile.values 2 59) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1179) u1180) u1181) u1182) u1183) u1184) u1185) u1186) u1187) u1188) u1189) u1190) u1191) u1192) u1193)
  have u1485 : truth profile.values (Atom.bad 2 8 43) = false :=
    forceHead (sat_bad_pool profile.values 2 8 43) (fun tail => stripKnown (tail) u1068)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    forceHead (sat_bad_pool profile.values 2 24 59) (fun tail => stripKnown (tail) u1194)
  have u2751 : truth profile.values (Atom.bad 0 4 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 463) inv2750) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2752) inv2753) u1504) u1503)
  have u276 : truth profile.values (Atom.pool 0 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 4 28) u2751) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (step7450 profile) (fun tail => stripKnown (tail) u276)
  have u2726 : truth profile.values (Atom.bad 0 20 55) = false :=
    forceHead (sat_bad_own profile.values 0 20 55) (fun tail => stripKnown (tail) u21)
  have u2727 : truth profile.values (Atom.bad 0 20 28) = false :=
    forceHead (sat_bad_own profile.values 0 20 28) (fun tail => stripKnown (tail) u21)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 301) u2726) u2727) inv2728) inv2729) u1486) u1485

theorem step7521 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 4), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.head _) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u708 : truth profile.values (Atom.cut 1 2 41) = false :=
    forceHead (step7405 profile) (fun tail => tail)
  have u558 : truth profile.values (Atom.cut 1 2 5) = false :=
    forceHead (step7387 profile) (fun tail => tail)
  have u566 : truth profile.values (Atom.cut 1 2 9) = false :=
    forceHead (step7389 profile) (fun tail => tail)
  have u690 : truth profile.values (Atom.cut 1 2 37) = false :=
    forceHead (step7403 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (step7409 profile) (fun tail => tail)
  have u834 : truth profile.values (Atom.cut 1 2 57) = false :=
    forceHead (step7413 profile) (fun tail => tail)
  have u798 : truth profile.values (Atom.cut 1 2 53) = false :=
    forceHead (step7411 profile) (fun tail => tail)
  have u577 : truth profile.values (Atom.cut 1 2 12) = false :=
    forceHead (step7390 profile) (fun tail => tail)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_pool profile.values 2 4 28) (fun tail => stripKnown (tail) inv992)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u2019 : truth profile.values (Atom.bad 2 12 14) = false :=
    forceHead (sat_bad_own profile.values 2 12 14) (fun tail => stripKnown (tail) inv141)
  have u2018 : truth profile.values (Atom.bad 2 12 61) = false :=
    forceHead (sat_bad_own profile.values 2 12 61) (fun tail => stripKnown (tail) inv141)
  have u1590 : truth profile.values (Atom.bad 2 12 44) = false :=
    forceHead (sat_bad_own profile.values 2 12 44) (fun tail => stripKnown (tail) inv141)
  have u1589 : truth profile.values (Atom.bad 2 12 31) = false :=
    forceHead (sat_bad_own profile.values 2 12 31) (fun tail => stripKnown (tail) inv141)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) inv141)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) inv5)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) inv5)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) inv5)
  have u438 : truth profile.values (Atom.cut 0 4 51) = false :=
    forceHead (sat_cut_left profile.values 0 4 51) (fun tail => stripKnown (tail) inv5)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u2739 : truth profile.values (Atom.bad 0 4 12) = false :=
    forceHead (sat_bad_pool profile.values 0 4 12) (fun tail => stripKnown (tail) u212)
  have u2829 : truth profile.values (Atom.bad 0 8 12) = false :=
    forceHead (sat_bad_pool profile.values 0 8 12) (fun tail => stripKnown (tail) u212)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (step7513 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv5) inv992) inv141)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_right profile.values 1 4 35) (fun tail => stripKnown (tail) u100)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_right profile.values 1 8 35) (fun tail => stripKnown (tail) u100)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u788 : truth profile.values (Atom.cut 1 20 35) = false :=
    forceHead (sat_cut_right profile.values 1 20 35) (fun tail => stripKnown (tail) u100)
  have u824 : truth profile.values (Atom.cut 1 24 35) = false :=
    forceHead (sat_cut_right profile.values 1 24 35) (fun tail => stripKnown (tail) u100)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 3 (by decide)) (fun tail => stripKnown (tail) u68)
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_left profile.values 1 3 4) (fun tail => stripKnown (tail) u68)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_left profile.values 1 3 8) (fun tail => stripKnown (tail) u68)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_left profile.values 1 3 32) (fun tail => stripKnown (tail) u68)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_left profile.values 1 3 36) (fun tail => stripKnown (tail) u68)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u797 : truth profile.values (Atom.cut 1 3 52) = false :=
    forceHead (sat_cut_left profile.values 1 3 52) (fun tail => stripKnown (tail) u68)
  have u833 : truth profile.values (Atom.cut 1 3 56) = false :=
    forceHead (sat_cut_left profile.values 1 3 56) (fun tail => stripKnown (tail) u68)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u786 : truth profile.values (Atom.cut 1 22 33) = false :=
    forceHead (sat_cut_right profile.values 1 22 33) (fun tail => stripKnown (tail) u98)
  have u822 : truth profile.values (Atom.cut 1 26 33) = false :=
    forceHead (sat_cut_right profile.values 1 26 33) (fun tail => stripKnown (tail) u98)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) u99)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) u99)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u787 : truth profile.values (Atom.cut 1 21 34) = false :=
    forceHead (sat_cut_right profile.values 1 21 34) (fun tail => stripKnown (tail) u99)
  have u823 : truth profile.values (Atom.cut 1 25 34) = false :=
    forceHead (sat_cut_right profile.values 1 25 34) (fun tail => stripKnown (tail) u99)
  have u559 : truth profile.values (Atom.cut 1 1 6) = false :=
    forceHead (sat_cut_left profile.values 1 1 6) (fun tail => stripKnown (tail) u66)
  have u567 : truth profile.values (Atom.cut 1 1 10) = false :=
    forceHead (sat_cut_left profile.values 1 1 10) (fun tail => stripKnown (tail) u66)
  have u573 : truth profile.values (Atom.cut 1 1 12) = false :=
    forceHead (sat_cut_left profile.values 1 1 12) (fun tail => stripKnown (tail) u66)
  have u691 : truth profile.values (Atom.cut 1 1 38) = false :=
    forceHead (sat_cut_left profile.values 1 1 38) (fun tail => stripKnown (tail) u66)
  have u709 : truth profile.values (Atom.cut 1 1 42) = false :=
    forceHead (sat_cut_left profile.values 1 1 42) (fun tail => stripKnown (tail) u66)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) u66)
  have u799 : truth profile.values (Atom.cut 1 1 54) = false :=
    forceHead (sat_cut_left profile.values 1 1 54) (fun tail => stripKnown (tail) u66)
  have u835 : truth profile.values (Atom.cut 1 1 58) = false :=
    forceHead (sat_cut_left profile.values 1 1 58) (fun tail => stripKnown (tail) u66)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (sat_cut_right profile.values 1 7 32) (fun tail => stripKnown (tail) u97)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (sat_cut_right profile.values 1 11 32) (fun tail => stripKnown (tail) u97)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (sat_cut_right profile.values 1 12 32) (fun tail => stripKnown (tail) u97)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (sat_cut_right profile.values 1 20 32) (fun tail => stripKnown (tail) u97)
  have u785 : truth profile.values (Atom.cut 1 23 32) = false :=
    forceHead (sat_cut_right profile.values 1 23 32) (fun tail => stripKnown (tail) u97)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (sat_cut_right profile.values 1 24 32) (fun tail => stripKnown (tail) u97)
  have u821 : truth profile.values (Atom.cut 1 27 32) = false :=
    forceHead (sat_cut_right profile.values 1 27 32) (fun tail => stripKnown (tail) u97)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (sat_pool profile.values 1 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u703) u704) u705) u706) u707) u708) u709)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (sat_pool profile.values 1 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u557) u558) u559)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (sat_pool profile.values 1 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u565) u566) u567)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (sat_pool profile.values 1 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u685) u686) u687) u688) u689) u690) u691)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) u763)
  have u1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    forceHead (sat_bad_pool profile.values 1 0 43) (fun tail => stripKnown (tail) u710)
  have u2729 : truth profile.values (Atom.bad 1 35 43) = false :=
    forceHead (sat_bad_pool profile.values 1 35 43) (fun tail => stripKnown (tail) u710)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    forceHead (sat_bad_pool profile.values 1 0 7) (fun tail => stripKnown (tail) u560)
  have u1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    forceHead (sat_bad_pool profile.values 1 0 11) (fun tail => stripKnown (tail) u568)
  have u1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    forceHead (sat_bad_pool profile.values 1 0 39) (fun tail => stripKnown (tail) u692)
  have u2752 : truth profile.values (Atom.bad 1 35 39) = false :=
    forceHead (sat_bad_pool profile.values 1 35 39) (fun tail => stripKnown (tail) u692)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    forceHead (sat_bad_pool profile.values 1 0 51) (fun tail => stripKnown (tail) u764)
  have u1587 : truth profile.values (Atom.bad 1 32 51) = false :=
    forceHead (sat_bad_pool profile.values 1 32 51) (fun tail => stripKnown (tail) u764)
  have u1598 : truth profile.values (Atom.bad 1 48 51) = false :=
    forceHead (sat_bad_pool profile.values 1 48 51) (fun tail => stripKnown (tail) u764)
  have u2016 : truth profile.values (Atom.bad 1 2 51) = false :=
    forceHead (sat_bad_pool profile.values 1 2 51) (fun tail => stripKnown (tail) u764)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step7514 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1598) u1584) u1362) u1545) u1369) u1538) u1606) u801) u765) u2864) u1563) inv141)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_left profile.values 0 3 36) (fun tail => stripKnown (tail) u4)
  have u439 : truth profile.values (Atom.cut 0 3 52) = false :=
    forceHead (sat_cut_left profile.values 0 3 52) (fun tail => stripKnown (tail) u4)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_left profile.values 0 1 6) (fun tail => stripKnown (tail) u2)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_left profile.values 0 1 38) (fun tail => stripKnown (tail) u2)
  have u441 : truth profile.values (Atom.cut 0 1 54) = false :=
    forceHead (sat_cut_left profile.values 0 1 54) (fun tail => stripKnown (tail) u2)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (sat_cut_left profile.values 0 2 5) (fun tail => stripKnown (tail) u3)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (sat_cut_left profile.values 0 2 37) (fun tail => stripKnown (tail) u3)
  have u440 : truth profile.values (Atom.cut 0 2 53) = false :=
    forceHead (sat_cut_left profile.values 0 2 53) (fun tail => stripKnown (tail) u3)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    forceHead (sat_bad_pool profile.values 0 0 7) (fun tail => stripKnown (tail) u202)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (step7515 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2818) u4) u1584) u1362) u1538) u1606) u2864) u2829) u1563) inv141)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u430 : truth profile.values (Atom.cut 0 20 35) = false :=
    forceHead (sat_cut_right profile.values 0 20 35) (fun tail => stripKnown (tail) u36)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_right profile.values 0 6 33) (fun tail => stripKnown (tail) u34)
  have u428 : truth profile.values (Atom.cut 0 22 33) = false :=
    forceHead (sat_cut_right profile.values 0 22 33) (fun tail => stripKnown (tail) u34)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u429 : truth profile.values (Atom.cut 0 21 34) = false :=
    forceHead (sat_cut_right profile.values 0 21 34) (fun tail => stripKnown (tail) u35)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) u33)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u427 : truth profile.values (Atom.cut 0 23 32) = false :=
    forceHead (sat_cut_right profile.values 0 23 32) (fun tail => stripKnown (tail) u33)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (stripKnown (step7296 profile) u36) u35) (fun tail => stripKnown (stripKnown (tail) u34) u399)
  have u2750 : truth profile.values (Atom.bad 0 4 39) = false :=
    forceHead (sat_bad_pool profile.values 0 4 39) (fun tail => stripKnown (tail) u334)
  have u1426 : truth profile.values (Atom.bad 0 19 51) = false :=
    forceHead (sat_bad_pool profile.values 0 19 51) (fun tail => stripKnown (tail) u406)
  have u2014 : truth profile.values (Atom.bad 0 49 51) = false :=
    forceHead (sat_bad_pool profile.values 0 49 51) (fun tail => stripKnown (tail) u406)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = false :=
    forceHead (sat_bad_pool profile.values 0 0 51) (fun tail => stripKnown (tail) u406)
  have u2677 : truth profile.values (Atom.bad 1 51 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 400) u2863) u2864) (fun tail => stripKnown (tail) u1586)
  have u116 : truth profile.values (Atom.value 1 51) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 51 63) u2677) (fun tail => tail)
  have u84 : truth profile.values (Atom.value 1 19) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 19 51 (by decide)) (fun tail => stripKnown (tail) u116)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 49 51 (by decide)) (fun tail => stripKnown (tail) u116)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 50 51 (by decide)) (fun tail => stripKnown (tail) u116)
  have u796 : truth profile.values (Atom.cut 1 4 51) = false :=
    forceHead (sat_cut_right profile.values 1 4 51) (fun tail => stripKnown (tail) u116)
  have u832 : truth profile.values (Atom.cut 1 8 51) = false :=
    forceHead (sat_cut_right profile.values 1 8 51) (fun tail => stripKnown (tail) u116)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 19 (by decide)) (fun tail => stripKnown (tail) u84)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 19 (by decide)) (fun tail => stripKnown (tail) u84)
  have u789 : truth profile.values (Atom.cut 1 19 36) = false :=
    forceHead (sat_cut_left profile.values 1 19 36) (fun tail => stripKnown (tail) u84)
  have u825 : truth profile.values (Atom.cut 1 19 40) = false :=
    forceHead (sat_cut_left profile.values 1 19 40) (fun tail => stripKnown (tail) u84)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u794 : truth profile.values (Atom.cut 1 6 49) = false :=
    forceHead (sat_cut_right profile.values 1 6 49) (fun tail => stripKnown (tail) u114)
  have u830 : truth profile.values (Atom.cut 1 10 49) = false :=
    forceHead (sat_cut_right profile.values 1 10 49) (fun tail => stripKnown (tail) u114)
  have u795 : truth profile.values (Atom.cut 1 5 50) = false :=
    forceHead (sat_cut_right profile.values 1 5 50) (fun tail => stripKnown (tail) u115)
  have u831 : truth profile.values (Atom.cut 1 9 50) = false :=
    forceHead (sat_cut_right profile.values 1 9 50) (fun tail => stripKnown (tail) u115)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 17 (by decide)) (fun tail => stripKnown (tail) u82)
  have u791 : truth profile.values (Atom.cut 1 17 38) = false :=
    forceHead (sat_cut_left profile.values 1 17 38) (fun tail => stripKnown (tail) u82)
  have u827 : truth profile.values (Atom.cut 1 17 42) = false :=
    forceHead (sat_cut_left profile.values 1 17 42) (fun tail => stripKnown (tail) u82)
  have u790 : truth profile.values (Atom.cut 1 18 37) = false :=
    forceHead (sat_cut_left profile.values 1 18 37) (fun tail => stripKnown (tail) u83)
  have u826 : truth profile.values (Atom.cut 1 18 41) = false :=
    forceHead (sat_cut_left profile.values 1 18 41) (fun tail => stripKnown (tail) u83)
  have u793 : truth profile.values (Atom.cut 1 7 48) = false :=
    forceHead (sat_cut_right profile.values 1 7 48) (fun tail => stripKnown (tail) u113)
  have u829 : truth profile.values (Atom.cut 1 11 48) = false :=
    forceHead (sat_cut_right profile.values 1 11 48) (fun tail => stripKnown (tail) u113)
  have u792 : truth profile.values (Atom.cut 1 16 39) = false :=
    forceHead (sat_cut_left profile.values 1 16 39) (fun tail => stripKnown (tail) u81)
  have u828 : truth profile.values (Atom.cut 1 16 43) = false :=
    forceHead (sat_cut_left profile.values 1 16 43) (fun tail => stripKnown (tail) u81)
  have u836 : truth profile.values (Atom.pool 1 59) = false :=
    forceHead (sat_pool profile.values 1 59) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u821) u822) u823) u824) u825) u826) u827) u828) u829) u830) u831) u832) u833) u834) u835)
  have u800 : truth profile.values (Atom.pool 1 55) = false :=
    forceHead (sat_pool profile.values 1 55) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u785) u786) u787) u788) u789) u790) u791) u792) u793) u794) u795) u796) u797) u798) u799)
  have u1548 : truth profile.values (Atom.bad 1 8 59) = false :=
    forceHead (sat_bad_pool profile.values 1 8 59) (fun tail => stripKnown (tail) u836)
  have u2753 : truth profile.values (Atom.bad 1 35 59) = false :=
    forceHead (sat_bad_pool profile.values 1 35 59) (fun tail => stripKnown (tail) u836)
  have u2728 : truth profile.values (Atom.bad 1 35 55) = false :=
    forceHead (sat_bad_pool profile.values 1 35 55) (fun tail => stripKnown (tail) u800)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (step7520 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2728) u2753) u2750) u2752) u2729) inv992)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u3209 : truth profile.values (Atom.bad 2 51 55) = false :=
    forceHead (sat_bad_own profile.values 2 51 55) (fun tail => stripKnown (tail) u180)
  have u3210 : truth profile.values (Atom.bad 2 51 59) = false :=
    forceHead (sat_bad_own profile.values 2 51 59) (fun tail => stripKnown (tail) u180)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 692) u2864) u2863) (fun tail => stripKnown (tail) u3192)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 63) u1418) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_left profile.values 1 4 8) (fun tail => stripKnown (tail) u69)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_left profile.values 1 4 9) (fun tail => stripKnown (tail) u69)
  have u576 : truth profile.values (Atom.cut 1 4 10) = false :=
    forceHead (sat_cut_left profile.values 1 4 10) (fun tail => stripKnown (tail) u69)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_left profile.values 1 4 40) (fun tail => stripKnown (tail) u69)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) u73)
  have u575 : truth profile.values (Atom.cut 1 6 8) = false :=
    forceHead (sat_cut_right profile.values 1 6 8) (fun tail => stripKnown (tail) u73)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_left profile.values 1 8 36) (fun tail => stripKnown (tail) u73)
  have u570 : truth profile.values (Atom.pool 1 12) = false :=
    forceHead (sat_pool profile.values 1 12) (fun tail => stripKnown (tail) u569)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (sat_pool profile.values 1 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u571) u572) u573)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (sat_pool profile.values 1 14) (fun tail => stripKnown (stripKnown (stripKnown (tail) u575) u576) u577)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u1549 : truth profile.values (Atom.bad 1 8 12) = false :=
    forceHead (sat_bad_pool profile.values 1 8 12) (fun tail => stripKnown (tail) u570)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u2017 : truth profile.values (Atom.bad 1 2 14) = false :=
    forceHead (sat_bad_pool profile.values 1 2 14) (fun tail => stripKnown (tail) u578)
  have u1588 : truth profile.values (Atom.bad 1 32 44) = false :=
    forceHead (sat_bad_pool profile.values 1 32 44) (fun tail => stripKnown (tail) u714)
  have u2738 : truth profile.values (Atom.bad 0 4 55) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 683) u2739) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1549) u1548) u3209) u3210)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 74) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2097) u2096) u3165)
  have u2015 : truth profile.values (Atom.bad 0 49 61) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 75) u2014) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2016) u2017) u2018) u2019)
  have u1425 : truth profile.values (Atom.bad 0 19 31) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 315) u1426) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1587) u1588) u1589) u1590)
  have u442 : truth profile.values (Atom.pool 0 55) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 4 55) u2738) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 50 63) u2494) (fun tail => tail)
  have u50 : truth profile.values (Atom.value 0 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 49 61) u2015) (fun tail => tail)
  have u20 : truth profile.values (Atom.value 0 19) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 19 31) u1425) (fun tail => tail)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 18 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u437 : truth profile.values (Atom.cut 0 5 50) = false :=
    forceHead (sat_cut_right profile.values 0 5 50) (fun tail => stripKnown (tail) u51)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u436 : truth profile.values (Atom.cut 0 6 49) = false :=
    forceHead (sat_cut_right profile.values 0 6 49) (fun tail => stripKnown (tail) u50)
  have u431 : truth profile.values (Atom.cut 0 19 36) = false :=
    forceHead (sat_cut_left profile.values 0 19 36) (fun tail => stripKnown (tail) u20)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 18 (by decide)) (fun tail => stripKnown (tail) u19)
  have u432 : truth profile.values (Atom.cut 0 18 37) = false :=
    forceHead (sat_cut_left profile.values 0 18 37) (fun tail => stripKnown (tail) u19)
  have u435 : truth profile.values (Atom.cut 0 7 48) = false :=
    forceHead (sat_cut_right profile.values 0 7 48) (fun tail => stripKnown (tail) u49)
  have u433 : truth profile.values (Atom.cut 0 17 38) = false :=
    forceHead (sat_cut_left profile.values 0 17 38) (fun tail => stripKnown (tail) u18)
  have u434 : truth profile.values (Atom.cut 0 16 39) = false :=
    forceHead (sat_cut_left profile.values 0 16 39) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 55) u442) u427) u428) u429) u430) u431) u432) u433) u434) u435) u436) u437) u438) u439) u440) u441

theorem step7525 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 8), false), ((Atom.value 2 51), false), ((Atom.value 0 4), false)] := by
  classical
  by_contra hfalse
  have inv73 : truth profile.values (Atom.value 1 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), false)) (List.Mem.head _) h)
  have inv180 : truth profile.values (Atom.value 2 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 51), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv5 : truth profile.values (Atom.value 0 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u3210 : truth profile.values (Atom.bad 2 51 59) = false :=
    forceHead (sat_bad_own profile.values 2 51 59) (fun tail => stripKnown (tail) inv180)
  have u3209 : truth profile.values (Atom.bad 2 51 55) = false :=
    forceHead (sat_bad_own profile.values 2 51 55) (fun tail => stripKnown (tail) inv180)
  have u2739 : truth profile.values (Atom.bad 0 4 12) = false :=
    forceHead (sat_bad_own profile.values 0 4 12) (fun tail => stripKnown (tail) inv5)
  have u2738 : truth profile.values (Atom.bad 0 4 55) = false :=
    forceHead (sat_bad_own profile.values 0 4 55) (fun tail => stripKnown (tail) inv5)
  have u1548 : truth profile.values (Atom.bad 1 8 59) = false :=
    forceHead (sat_bad_own profile.values 1 8 59) (fun tail => stripKnown (tail) inv73)
  have u1549 : truth profile.values (Atom.bad 1 8 12) = false :=
    forceHead (sat_bad_own profile.values 1 8 12) (fun tail => stripKnown (tail) inv73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 683) u2739) u2738) u1549) u1548) u3209) u3210

theorem step7526 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 50), true), ((Atom.pool 1 51), false)] := by
  classical
  by_contra hfalse
  have inv115 : truth profile.values (Atom.value 1 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 50), true)) (List.Mem.head _) h)
  have inv764 : truth profile.values (Atom.pool 1 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (step7409 profile) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_right profile.values 1 1 50) (fun tail => stripKnown (tail) inv115)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_left profile.values 1 18 33) (fun tail => stripKnown (tail) u83)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_right profile.values 1 3 48) (fun tail => stripKnown (tail) u113)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_left profile.values 1 16 35) (fun tail => stripKnown (tail) u81)
  have u757 : truth profile.values (Atom.cut 1 19 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 1 51) inv764) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u758) u759) u760) u761) u762) u763)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 19 32) u757) u97

theorem step7527 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), false), ((Atom.value 2 49), false), ((Atom.value 0 4), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), false)) (List.Mem.head _) h)
  have inv178 : truth profile.values (Atom.value 2 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 49), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv5 : truth profile.values (Atom.value 0 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u3096 : truth profile.values (Atom.bad 2 49 53) = false :=
    forceHead (sat_bad_own profile.values 2 49 53) (fun tail => stripKnown (tail) inv178)
  have u3095 : truth profile.values (Atom.bad 2 49 59) = false :=
    forceHead (sat_bad_own profile.values 2 49 59) (fun tail => stripKnown (tail) inv178)
  have u2918 : truth profile.values (Atom.bad 0 4 14) = false :=
    forceHead (sat_bad_own profile.values 0 4 14) (fun tail => stripKnown (tail) inv5)
  have u2917 : truth profile.values (Atom.bad 0 4 53) = false :=
    forceHead (sat_bad_own profile.values 0 4 53) (fun tail => stripKnown (tail) inv5)
  have u1962 : truth profile.values (Atom.bad 1 10 59) = false :=
    forceHead (sat_bad_own profile.values 1 10 59) (fun tail => stripKnown (tail) inv75)
  have u1963 : truth profile.values (Atom.bad 1 10 14) = false :=
    forceHead (sat_bad_own profile.values 1 10 14) (fun tail => stripKnown (tail) inv75)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 680) u2918) u2917) u1963) u1962) u3096) u3095

theorem step7528 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 1), true), ((Atom.pool 2 35), false), ((Atom.cut 2 3 32), true), ((Atom.bad 1 1 61), true), ((Atom.value 0 60), false)] := by
  classical
  by_contra hfalse
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.head _) h)
  have inv1032 : truth profile.values (Atom.pool 2 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2665 : truth profile.values (Atom.bad 1 1 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 1 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv61 : truth profile.values (Atom.value 0 60) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 60), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2664 : truth profile.values (Atom.bad 1 1 3) = false :=
    forceHead (step7423 profile) (fun tail => tail)
  have u2874 : truth profile.values (Atom.bad 0 60 62) = false :=
    forceHead (sat_bad_own profile.values 0 60 62) (fun tail => stripKnown (tail) inv61)
  have u2873 : truth profile.values (Atom.bad 0 60 61) = false :=
    forceHead (sat_bad_own profile.values 0 60 61) (fun tail => stripKnown (tail) inv61)
  have u909 : truth profile.values (Atom.cut 2 1 2) = false :=
    forceHead (sat_cut_left profile.values 2 1 2) (fun tail => stripKnown (tail) inv130)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u910 : truth profile.values (Atom.pool 2 3) = false :=
    forceHead (sat_pool profile.values 2 3) (fun tail => stripKnown (tail) u909)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 2 35) inv1032) inv1029) (fun tail => stripKnown (tail) u1031)
  have u2221 : truth profile.values (Atom.bad 2 2 3) = false :=
    forceHead (sat_bad_pool profile.values 2 2 3) (fun tail => stripKnown (tail) u910)
  have u131 : truth profile.values (Atom.value 2 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 2 33) u1030) (fun tail => tail)
  have u2222 : truth profile.values (Atom.bad 2 2 62) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 7) u2873) u2874) inv2665) u2664) (fun tail => stripKnown (tail) u2221)
  exact stripKnown (stripKnown (sat_bad_own profile.values 2 2 62) u2222) u131

theorem step7529 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 48), false), ((Atom.bad 0 28 63), true), ((Atom.value 0 60), false), ((Atom.bad 0 14 62), true), ((Atom.bad 0 14 15), true), ((Atom.value 0 20), false), ((Atom.bad 2 0 28), true)] := by
  classical
  by_contra hfalse
  have inv751 : truth profile.values (Atom.cut 1 1 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 48), false)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv61 : truth profile.values (Atom.value 0 60) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 60), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2399 : truth profile.values (Atom.bad 0 14 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 14 62), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2398 : truth profile.values (Atom.bad 0 14 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 14 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 1 48) inv751) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 1 48) inv751) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 3 (by decide)) u66) (fun tail => tail)
  have u2665 : truth profile.values (Atom.bad 1 1 61) = false :=
    forceHead (sat_bad_own profile.values 1 1 61) (fun tail => stripKnown (tail) u66)
  have u2357 : truth profile.values (Atom.bad 1 48 49) = false :=
    forceHead (sat_bad_own profile.values 1 48 49) (fun tail => stripKnown (tail) u113)
  have u2358 : truth profile.values (Atom.bad 1 48 62) = false :=
    forceHead (sat_bad_own profile.values 1 48 62) (fun tail => stripKnown (tail) u113)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 11 (by decide)) u68) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 35 (by decide)) u68) (fun tail => tail)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7372 profile) (fun tail => stripKnown (stripKnown (tail) inv21) u76)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) u161)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) inv2668) u2669) inv1434) (fun tail => tail)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (step7528 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1032) u1029) u2665) inv61)
  have u3039 : truth profile.values (Atom.bad 2 1 15) = false :=
    forceHead (sat_bad_own profile.values 2 1 15) (fun tail => stripKnown (tail) u130)
  have u3040 : truth profile.values (Atom.bad 2 1 49) = false :=
    forceHead (sat_bad_own profile.values 2 1 49) (fun tail => stripKnown (tail) u130)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 326) inv2399) inv2398) u2358) u2357) u3039) u3040

theorem step7532 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), true), ((Atom.pool 0 51), false)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), true)) (List.Mem.head _) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u399 : truth profile.values (Atom.cut 0 19 32) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7296 profile) inv36) u35) inv406) u34) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 19 32) u399) u33

theorem step7534 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 34), false), ((Atom.bad 0 28 63), true), ((Atom.value 0 60), false), ((Atom.value 0 20), false), ((Atom.bad 2 0 28), true)] := by
  classical
  by_contra hfalse
  have inv673 : truth profile.values (Atom.cut 1 1 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 34), false)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv61 : truth profile.values (Atom.value 0 60) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 60), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 1 34) inv673) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 1 34) inv673) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 3 (by decide)) u66) (fun tail => tail)
  have u2665 : truth profile.values (Atom.bad 1 1 61) = false :=
    forceHead (sat_bad_own profile.values 1 1 61) (fun tail => stripKnown (tail) u66)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 35 (by decide)) u99) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (step7369 profile) (fun tail => stripKnown (stripKnown (tail) inv21) u99)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 11 (by decide)) u68) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7372 profile) (fun tail => stripKnown (stripKnown (tail) inv21) u76)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) inv2668) u2669) inv1434) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) u161)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7528 profile) u130) u1032) u1029) u2665) inv61

theorem step7535 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 33), false), ((Atom.cut 1 17 32), true), ((Atom.cut 1 1 48), true), ((Atom.value 0 4), false)] := by
  classical
  by_contra hfalse
  have inv1030 : truth profile.values (Atom.cut 2 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 33), false)) (List.Mem.head _) h)
  have inv749 : truth profile.values (Atom.cut 1 17 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv751 : truth profile.values (Atom.cut 1 1 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv5 : truth profile.values (Atom.value 0 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2078 : truth profile.values (Atom.bad 1 16 18) = false :=
    forceHead (step7431 profile) (fun tail => tail)
  have u2100 : truth profile.values (Atom.bad 1 8 10) = false :=
    forceHead (step7428 profile) (fun tail => tail)
  have u577 : truth profile.values (Atom.cut 1 2 12) = false :=
    forceHead (step7390 profile) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) inv5) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 21 (by decide)) u6) (fun tail => tail)
  have u54 : truth profile.values (Atom.value 0 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 21 53 (by decide)) u22) (fun tail => tail)
  have u1708 : truth profile.values (Atom.bad 0 53 61) = false :=
    forceHead (sat_bad_own profile.values 0 53 61) (fun tail => stripKnown (tail) u54)
  have u1707 : truth profile.values (Atom.bad 0 53 55) = false :=
    forceHead (sat_bad_own profile.values 0 53 55) (fun tail => stripKnown (tail) u54)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 13 (by decide)) u6) (fun tail => tail)
  have u46 : truth profile.values (Atom.value 0 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 13 45 (by decide)) u14) (fun tail => tail)
  have u1644 : truth profile.values (Atom.bad 0 45 61) = false :=
    forceHead (sat_bad_own profile.values 0 45 61) (fun tail => stripKnown (tail) u46)
  have u1643 : truth profile.values (Atom.bad 0 45 47) = false :=
    forceHead (sat_bad_own profile.values 0 45 47) (fun tail => stripKnown (tail) u46)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 6 (by decide)) inv5) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 14 (by decide)) u7) (fun tail => tail)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    forceHead (sat_bad_own profile.values 0 14 63) (fun tail => stripKnown (tail) u15)
  have u131 : truth profile.values (Atom.value 2 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 2 33) inv1030) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 2 33) inv1030) (fun tail => tail)
  have u2079 : truth profile.values (Atom.bad 2 2 47) = false :=
    forceHead (sat_bad_own profile.values 2 2 47) (fun tail => stripKnown (tail) u131)
  have u2080 : truth profile.values (Atom.bad 2 2 18) = false :=
    forceHead (sat_bad_own profile.values 2 2 18) (fun tail => stripKnown (tail) u131)
  have u2101 : truth profile.values (Atom.bad 2 2 55) = false :=
    forceHead (sat_bad_own profile.values 2 2 55) (fun tail => stripKnown (tail) u131)
  have u2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    forceHead (sat_bad_own profile.values 2 2 10) (fun tail => stripKnown (tail) u131)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 49 (by decide)) u162) (fun tail => tail)
  have u2077 : truth profile.values (Atom.bad 1 16 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 87) u1644) u1643) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2078) u2079) u2080)
  have u2099 : truth profile.values (Atom.bad 1 8 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 33) u1708) u1707) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2100) u2101) u2102)
  have u3046 : truth profile.values (Atom.bad 2 49 63) = false :=
    forceHead (sat_bad_own profile.values 2 49 63) (fun tail => stripKnown (tail) u178)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step7527 profile) (fun tail => stripKnown (stripKnown (tail) u178) inv5)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 61) u2077) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 61) u2099) (fun tail => tail)
  have u576 : truth profile.values (Atom.cut 1 4 10) = false :=
    forceHead (sat_cut_right profile.values 1 4 10) (fun tail => stripKnown (tail) u75)
  have u750 : truth profile.values (Atom.cut 1 16 33) = false :=
    forceHead (sat_cut_left profile.values 1 16 33) (fun tail => stripKnown (tail) u81)
  have u575 : truth profile.values (Atom.cut 1 6 8) = false :=
    forceHead (sat_cut_right profile.values 1 6 8) (fun tail => stripKnown (tail) u73)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (sat_pool profile.values 1 14) (fun tail => stripKnown (stripKnown (stripKnown (tail) u575) u576) u577)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (sat_pool profile.values 1 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv749) u750) inv751)
  have u2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    forceHead (sat_bad_pool profile.values 1 0 14) (fun tail => stripKnown (tail) u578)
  have u2343 : truth profile.values (Atom.bad 1 0 49) = false :=
    forceHead (sat_bad_pool profile.values 1 0 49) (fun tail => stripKnown (tail) u752)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 650) u2384) u2344) u2343) u3046

theorem step7536 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 2), false), ((Atom.bad 1 49 51), true), ((Atom.bad 1 48 50), true), ((Atom.bad 1 40 42), true), ((Atom.bad 1 33 37), true), ((Atom.bad 1 41 43), true), ((Atom.bad 1 17 19), true), ((Atom.bad 1 9 11), true), ((Atom.cut 1 1 58), true), ((Atom.cut 1 25 34), true), ((Atom.cut 1 26 33), true), ((Atom.cut 1 3 56), true), ((Atom.cut 1 24 35), true), ((Atom.cut 1 27 32), true), ((Atom.value 0 4), false)] := by
  classical
  by_contra hfalse
  have inv131 : truth profile.values (Atom.value 2 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), false)) (List.Mem.head _) h)
  have inv2648 : truth profile.values (Atom.bad 1 49 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 49 51), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2082 : truth profile.values (Atom.bad 1 48 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 48 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2104 : truth profile.values (Atom.bad 1 40 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 40 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2565 : truth profile.values (Atom.bad 1 33 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 33 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2624 : truth profile.values (Atom.bad 1 41 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 41 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2652 : truth profile.values (Atom.bad 1 17 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 17 19), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv2628 : truth profile.values (Atom.bad 1 9 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 9 11), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv835 : truth profile.values (Atom.cut 1 1 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv823 : truth profile.values (Atom.cut 1 25 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 25 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv822 : truth profile.values (Atom.cut 1 26 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 26 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv833 : truth profile.values (Atom.cut 1 3 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv824 : truth profile.values (Atom.cut 1 24 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv821 : truth profile.values (Atom.cut 1 27 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 27 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv5 : truth profile.values (Atom.value 0 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have u2078 : truth profile.values (Atom.bad 1 16 18) = false :=
    forceHead (step7431 profile) (fun tail => tail)
  have u2100 : truth profile.values (Atom.bad 1 8 10) = false :=
    forceHead (step7428 profile) (fun tail => tail)
  have u834 : truth profile.values (Atom.cut 1 2 57) = false :=
    forceHead (step7413 profile) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) inv5) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 21 (by decide)) u6) (fun tail => tail)
  have u54 : truth profile.values (Atom.value 0 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 21 53 (by decide)) u22) (fun tail => tail)
  have u1708 : truth profile.values (Atom.bad 0 53 61) = false :=
    forceHead (sat_bad_own profile.values 0 53 61) (fun tail => stripKnown (tail) u54)
  have u1707 : truth profile.values (Atom.bad 0 53 55) = false :=
    forceHead (sat_bad_own profile.values 0 53 55) (fun tail => stripKnown (tail) u54)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 13 (by decide)) u6) (fun tail => tail)
  have u46 : truth profile.values (Atom.value 0 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 13 45 (by decide)) u14) (fun tail => tail)
  have u1644 : truth profile.values (Atom.bad 0 45 61) = false :=
    forceHead (sat_bad_own profile.values 0 45 61) (fun tail => stripKnown (tail) u46)
  have u1643 : truth profile.values (Atom.bad 0 45 47) = false :=
    forceHead (sat_bad_own profile.values 0 45 47) (fun tail => stripKnown (tail) u46)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 20 (by decide)) inv5) (fun tail => tail)
  have u53 : truth profile.values (Atom.value 0 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 52 (by decide)) u21) (fun tail => tail)
  have u2892 : truth profile.values (Atom.bad 0 52 54) = false :=
    forceHead (sat_bad_own profile.values 0 52 54) (fun tail => stripKnown (tail) u53)
  have u2891 : truth profile.values (Atom.bad 0 52 61) = false :=
    forceHead (sat_bad_own profile.values 0 52 61) (fun tail => stripKnown (tail) u53)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 12 (by decide)) inv5) (fun tail => tail)
  have u45 : truth profile.values (Atom.value 0 44) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 12 44 (by decide)) u13) (fun tail => tail)
  have u2880 : truth profile.values (Atom.bad 0 44 46) = false :=
    forceHead (sat_bad_own profile.values 0 44 46) (fun tail => stripKnown (tail) u45)
  have u2879 : truth profile.values (Atom.bad 0 44 61) = false :=
    forceHead (sat_bad_own profile.values 0 44 61) (fun tail => stripKnown (tail) u45)
  have u1720 : truth profile.values (Atom.bad 0 21 61) = false :=
    forceHead (sat_bad_own profile.values 0 21 61) (fun tail => stripKnown (tail) u22)
  have u1719 : truth profile.values (Atom.bad 0 21 23) = false :=
    forceHead (sat_bad_own profile.values 0 21 23) (fun tail => stripKnown (tail) u22)
  have u1656 : truth profile.values (Atom.bad 0 13 61) = false :=
    forceHead (sat_bad_own profile.values 0 13 61) (fun tail => stripKnown (tail) u14)
  have u1655 : truth profile.values (Atom.bad 0 13 15) = false :=
    forceHead (sat_bad_own profile.values 0 13 15) (fun tail => stripKnown (tail) u14)
  have u2894 : truth profile.values (Atom.bad 0 20 22) = false :=
    forceHead (sat_bad_own profile.values 0 20 22) (fun tail => stripKnown (tail) u21)
  have u2893 : truth profile.values (Atom.bad 0 20 61) = false :=
    forceHead (sat_bad_own profile.values 0 20 61) (fun tail => stripKnown (tail) u21)
  have u2882 : truth profile.values (Atom.bad 0 12 14) = false :=
    forceHead (sat_bad_own profile.values 0 12 14) (fun tail => stripKnown (tail) u13)
  have u2881 : truth profile.values (Atom.bad 0 12 61) = false :=
    forceHead (sat_bad_own profile.values 0 12 61) (fun tail => stripKnown (tail) u13)
  have u2924 : truth profile.values (Atom.bad 0 4 30) = false :=
    forceHead (sat_bad_own profile.values 0 4 30) (fun tail => stripKnown (tail) inv5)
  have u2923 : truth profile.values (Atom.bad 0 4 37) = false :=
    forceHead (sat_bad_own profile.values 0 4 37) (fun tail => stripKnown (tail) inv5)
  have u139 : truth profile.values (Atom.value 2 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 10 (by decide)) inv131) (fun tail => tail)
  have u2079 : truth profile.values (Atom.bad 2 2 47) = false :=
    forceHead (sat_bad_own profile.values 2 2 47) (fun tail => stripKnown (tail) inv131)
  have u2080 : truth profile.values (Atom.bad 2 2 18) = false :=
    forceHead (sat_bad_own profile.values 2 2 18) (fun tail => stripKnown (tail) inv131)
  have u2083 : truth profile.values (Atom.bad 2 2 15) = false :=
    forceHead (sat_bad_own profile.values 2 2 15) (fun tail => stripKnown (tail) inv131)
  have u2084 : truth profile.values (Atom.bad 2 2 50) = false :=
    forceHead (sat_bad_own profile.values 2 2 50) (fun tail => stripKnown (tail) inv131)
  have u2101 : truth profile.values (Atom.bad 2 2 55) = false :=
    forceHead (sat_bad_own profile.values 2 2 55) (fun tail => stripKnown (tail) inv131)
  have u2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    forceHead (sat_bad_own profile.values 2 2 10) (fun tail => stripKnown (tail) inv131)
  have u2105 : truth profile.values (Atom.bad 2 2 23) = false :=
    forceHead (sat_bad_own profile.values 2 2 23) (fun tail => stripKnown (tail) inv131)
  have u2106 : truth profile.values (Atom.bad 2 2 42) = false :=
    forceHead (sat_bad_own profile.values 2 2 42) (fun tail => stripKnown (tail) inv131)
  have u2181 : truth profile.values (Atom.bad 2 2 43) = false :=
    forceHead (sat_bad_own profile.values 2 2 43) (fun tail => stripKnown (tail) inv131)
  have u2182 : truth profile.values (Atom.bad 2 2 22) = false :=
    forceHead (sat_bad_own profile.values 2 2 22) (fun tail => stripKnown (tail) inv131)
  have u2185 : truth profile.values (Atom.bad 2 2 11) = false :=
    forceHead (sat_bad_own profile.values 2 2 11) (fun tail => stripKnown (tail) inv131)
  have u2186 : truth profile.values (Atom.bad 2 2 54) = false :=
    forceHead (sat_bad_own profile.values 2 2 54) (fun tail => stripKnown (tail) inv131)
  have u2205 : truth profile.values (Atom.bad 2 2 51) = false :=
    forceHead (sat_bad_own profile.values 2 2 51) (fun tail => stripKnown (tail) inv131)
  have u2206 : truth profile.values (Atom.bad 2 2 14) = false :=
    forceHead (sat_bad_own profile.values 2 2 14) (fun tail => stripKnown (tail) inv131)
  have u2209 : truth profile.values (Atom.bad 2 2 19) = false :=
    forceHead (sat_bad_own profile.values 2 2 19) (fun tail => stripKnown (tail) inv131)
  have u2210 : truth profile.values (Atom.bad 2 2 46) = false :=
    forceHead (sat_bad_own profile.values 2 2 46) (fun tail => stripKnown (tail) inv131)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 10 26 (by decide)) u139) (fun tail => tail)
  have u2077 : truth profile.values (Atom.bad 1 16 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 87) u1644) u1643) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2078) u2079) u2080)
  have u2081 : truth profile.values (Atom.bad 1 48 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 330) u1656) u1655) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2082) u2083) u2084)
  have u2099 : truth profile.values (Atom.bad 1 8 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 33) u1708) u1707) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2100) u2101) u2102)
  have u2103 : truth profile.values (Atom.bad 1 40 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 276) u1720) u1719) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2104) u2105) u2106)
  have u2625 : truth profile.values (Atom.bad 1 41 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 277) u2893) u2894) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2624) u2182) u2181)
  have u2629 : truth profile.values (Atom.bad 1 9 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 34) u2891) u2892) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2628) u2186) u2185)
  have u2649 : truth profile.values (Atom.bad 1 49 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 331) u2881) u2882) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2648) u2206) u2205)
  have u2653 : truth profile.values (Atom.bad 1 17 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 88) u2879) u2880) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2652) u2210) u2209)
  have u2265 : truth profile.values (Atom.bad 2 26 59) = false :=
    forceHead (sat_bad_own profile.values 2 26 59) (fun tail => stripKnown (tail) u155)
  have u2266 : truth profile.values (Atom.bad 2 26 30) = false :=
    forceHead (sat_bad_own profile.values 2 26 30) (fun tail => stripKnown (tail) u155)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 61) u2077) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 61) u2081) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 61) u2099) (fun tail => tail)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 40 61) u2103) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 61) u2625) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 9 61) u2629) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 49 61) u2649) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 17 61) u2653) (fun tail => tail)
  have u2564 : truth profile.values (Atom.bad 1 33 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 466) u2923) u2924) inv2565) (fun tail => stripKnown (stripKnown (tail) u2266) u2265)
  have u828 : truth profile.values (Atom.cut 1 16 43) = false :=
    forceHead (sat_cut_left profile.values 1 16 43) (fun tail => stripKnown (tail) u81)
  have u829 : truth profile.values (Atom.cut 1 11 48) = false :=
    forceHead (sat_cut_right profile.values 1 11 48) (fun tail => stripKnown (tail) u113)
  have u832 : truth profile.values (Atom.cut 1 8 51) = false :=
    forceHead (sat_cut_left profile.values 1 8 51) (fun tail => stripKnown (tail) u73)
  have u825 : truth profile.values (Atom.cut 1 19 40) = false :=
    forceHead (sat_cut_right profile.values 1 19 40) (fun tail => stripKnown (tail) u105)
  have u826 : truth profile.values (Atom.cut 1 18 41) = false :=
    forceHead (sat_cut_right profile.values 1 18 41) (fun tail => stripKnown (tail) u106)
  have u831 : truth profile.values (Atom.cut 1 9 50) = false :=
    forceHead (sat_cut_left profile.values 1 9 50) (fun tail => stripKnown (tail) u74)
  have u830 : truth profile.values (Atom.cut 1 10 49) = false :=
    forceHead (sat_cut_right profile.values 1 10 49) (fun tail => stripKnown (tail) u114)
  have u827 : truth profile.values (Atom.cut 1 17 42) = false :=
    forceHead (sat_cut_left profile.values 1 17 42) (fun tail => stripKnown (tail) u82)
  have u836 : truth profile.values (Atom.pool 1 59) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 33 59) u2564) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 59) u836) inv821) inv822) inv823) inv824) u825) u826) u827) u828) u829) u830) u831) u832) inv833) u834) inv835

theorem step7537 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 16), true), ((Atom.cut 2 2 49), true), ((Atom.cut 2 2 45), true), ((Atom.cut 2 2 37), true), ((Atom.bad 1 16 51), true), ((Atom.bad 1 0 43), true), ((Atom.bad 1 0 39), true), ((Atom.cut 2 19 32), true), ((Atom.cut 2 15 32), true), ((Atom.cut 2 7 32), true), ((Atom.value 2 1), true), ((Atom.value 0 4), false)] := by
  classical
  by_contra hfalse
  have inv81 : truth profile.values (Atom.value 1 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), true)) (List.Mem.head _) h)
  have inv1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 49), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 45), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 19 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 15 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv5 : truth profile.values (Atom.value 0 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) inv130)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) inv5) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) u6) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 20 (by decide)) inv5) (fun tail => tail)
  have u2696 : truth profile.values (Atom.bad 0 20 63) = false :=
    forceHead (sat_bad_own profile.values 0 20 63) (fun tail => stripKnown (tail) u21)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 12 (by decide)) inv5) (fun tail => tail)
  have u595 : truth profile.values (Atom.cut 1 4 16) = false :=
    forceHead (sat_cut_right profile.values 1 4 16) (fun tail => stripKnown (tail) inv81)
  have u613 : truth profile.values (Atom.cut 1 8 16) = false :=
    forceHead (sat_cut_right profile.values 1 8 16) (fun tail => stripKnown (tail) inv81)
  have u596 : truth profile.values (Atom.pool 1 20) = false :=
    forceHead (sat_pool profile.values 1 20) (fun tail => stripKnown (tail) u595)
  have u614 : truth profile.values (Atom.pool 1 24) = false :=
    forceHead (sat_pool profile.values 1 24) (fun tail => stripKnown (tail) u613)
  have u1539 : truth profile.values (Atom.bad 1 0 20) = false :=
    forceHead (sat_bad_pool profile.values 1 0 20) (fun tail => stripKnown (tail) u596)
  have u1363 : truth profile.values (Atom.bad 1 0 24) = false :=
    forceHead (sat_bad_pool profile.values 1 0 24) (fun tail => stripKnown (tail) u614)
  have u3214 : truth profile.values (Atom.bad 2 43 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 548) u2696) u1539) inv1538) (fun tail => tail)
  have u1364 : truth profile.values (Atom.bad 2 24 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 216) u1309) inv1362) u1363) (fun tail => tail)
  have u172 : truth profile.values (Atom.value 2 43) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 43 63) u3214) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 63) u1364) (fun tail => tail)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 43 (by decide)) (fun tail => stripKnown (tail) u172)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 35 43 (by decide)) (fun tail => stripKnown (tail) u172)
  have u170 : truth profile.values (Atom.value 2 41) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 41 43 (by decide)) (fun tail => stripKnown (tail) u172)
  have u171 : truth profile.values (Atom.value 2 42) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 42 43 (by decide)) (fun tail => stripKnown (tail) u172)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_right profile.values 2 4 43) (fun tail => stripKnown (tail) u172)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 24 (by decide)) (fun tail => stripKnown (tail) u153)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_right profile.values 2 4 35) (fun tail => stripKnown (tail) u164)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_right profile.values 2 12 35) (fun tail => stripKnown (tail) u164)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (sat_cut_right profile.values 2 16 35) (fun tail => stripKnown (tail) u164)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 41 (by decide)) (fun tail => stripKnown (tail) u170)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_right profile.values 2 6 41) (fun tail => stripKnown (tail) u170)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_right profile.values 2 5 42) (fun tail => stripKnown (tail) u171)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (sat_cut_left profile.values 2 3 48) (fun tail => stripKnown (tail) u132)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_right profile.values 2 14 33) (fun tail => stripKnown (tail) u162)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_right profile.values 2 13 34) (fun tail => stripKnown (tail) u163)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_right profile.values 2 7 40) (fun tail => stripKnown (tail) u169)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1043) u1044) u1045) u1046) u1047) inv1048) u1049)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1115) u1116) u1117) u1118) u1119) inv1120) u1121)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) inv1102) u1103)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    forceHead (sat_bad_pool profile.values 2 35 51) (fun tail => stripKnown (tail) u1122)
  have u3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    forceHead (sat_bad_pool profile.values 2 35 47) (fun tail => stripKnown (tail) u1104)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) u1309) (fun tail => stripKnown (stripKnown (tail) u1311) u1312)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = true :=
    forceHead (stripKnown (stripKnown (step7294 profile) u13) u3188) (fun tail => stripKnown (stripKnown (tail) inv1594) u3187)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 63) u1310) (fun tail => tail)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 16 28) u1595) (fun tail => tail)
  exact stripKnown (stripKnown (step7276 profile) u89) u634

theorem step7538 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 32), true), ((Atom.value 2 1), true), ((Atom.value 1 32), true), ((Atom.cut 2 2 33), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.head _) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv97 : truth profile.values (Atom.value 1 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u566 : truth profile.values (Atom.cut 1 2 9) = false :=
    forceHead (step7389 profile) (fun tail => tail)
  have u592 : truth profile.values (Atom.cut 1 2 17) = false :=
    forceHead (step7393 profile) (fun tail => tail)
  have u690 : truth profile.values (Atom.cut 1 2 37) = false :=
    forceHead (step7403 profile) (fun tail => tail)
  have u708 : truth profile.values (Atom.cut 1 2 41) = false :=
    forceHead (step7405 profile) (fun tail => tail)
  have u701 : truth profile.values (Atom.cut 1 2 40) = false :=
    forceHead (step7404 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (step7409 profile) (fun tail => tail)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u821 : truth profile.values (Atom.cut 1 27 32) = false :=
    forceHead (sat_cut_right profile.values 1 27 32) (fun tail => stripKnown (tail) inv97)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) inv97)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) inv97)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (sat_cut_right profile.values 1 11 32) (fun tail => stripKnown (tail) inv97)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (sat_cut_right profile.values 1 10 32) (fun tail => stripKnown (tail) inv97)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (sat_cut_right profile.values 1 7 32) (fun tail => stripKnown (tail) inv97)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (sat_cut_right profile.values 1 5 32) (fun tail => stripKnown (tail) inv97)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (step7521 profile) (fun tail => stripKnown (stripKnown (tail) inv992) inv141)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 12 (by decide)) u5) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 12 28 (by decide)) u13) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) u5) (fun tail => tail)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) inv992)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) inv141)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) inv161)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_right profile.values 2 7 32) (fun tail => stripKnown (tail) inv161)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (sat_cut_right profile.values 2 10 32) (fun tail => stripKnown (tail) inv161)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_right profile.values 2 15 32) (fun tail => stripKnown (tail) inv161)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (sat_cut_right profile.values 2 19 32) (fun tail => stripKnown (tail) inv161)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) inv1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) (fun tail => stripKnown (stripKnown (tail) u1434) u1433)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_right profile.values 1 4 35) (fun tail => stripKnown (tail) u100)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_right profile.values 1 8 35) (fun tail => stripKnown (tail) u100)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u824 : truth profile.values (Atom.cut 1 24 35) = false :=
    forceHead (sat_cut_right profile.values 1 24 35) (fun tail => stripKnown (tail) u100)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 3 (by decide)) (fun tail => stripKnown (tail) u68)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_left profile.values 1 3 8) (fun tail => stripKnown (tail) u68)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_left profile.values 1 3 16) (fun tail => stripKnown (tail) u68)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_left profile.values 1 3 36) (fun tail => stripKnown (tail) u68)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u833 : truth profile.values (Atom.cut 1 3 56) = false :=
    forceHead (sat_cut_left profile.values 1 3 56) (fun tail => stripKnown (tail) u68)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u822 : truth profile.values (Atom.cut 1 26 33) = false :=
    forceHead (sat_cut_right profile.values 1 26 33) (fun tail => stripKnown (tail) u98)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_right profile.values 1 8 34) (fun tail => stripKnown (tail) u99)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) u99)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u823 : truth profile.values (Atom.cut 1 25 34) = false :=
    forceHead (sat_cut_right profile.values 1 25 34) (fun tail => stripKnown (tail) u99)
  have u567 : truth profile.values (Atom.cut 1 1 10) = false :=
    forceHead (sat_cut_left profile.values 1 1 10) (fun tail => stripKnown (tail) u66)
  have u593 : truth profile.values (Atom.cut 1 1 18) = false :=
    forceHead (sat_cut_left profile.values 1 1 18) (fun tail => stripKnown (tail) u66)
  have u679 : truth profile.values (Atom.cut 1 1 36) = false :=
    forceHead (sat_cut_left profile.values 1 1 36) (fun tail => stripKnown (tail) u66)
  have u691 : truth profile.values (Atom.cut 1 1 38) = false :=
    forceHead (sat_cut_left profile.values 1 1 38) (fun tail => stripKnown (tail) u66)
  have u709 : truth profile.values (Atom.cut 1 1 42) = false :=
    forceHead (sat_cut_left profile.values 1 1 42) (fun tail => stripKnown (tail) u66)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) u66)
  have u835 : truth profile.values (Atom.cut 1 1 58) = false :=
    forceHead (sat_cut_left profile.values 1 1 58) (fun tail => stripKnown (tail) u66)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (sat_pool profile.values 1 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u565) u566) u567)
  have u594 : truth profile.values (Atom.pool 1 19) = false :=
    forceHead (sat_pool profile.values 1 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u591) u592) u593)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (sat_pool profile.values 1 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u685) u686) u687) u688) u689) u690) u691)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (sat_pool profile.values 1 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u703) u704) u705) u706) u707) u708) u709)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (sat_pool profile.values 1 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u677) u678) u679)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (sat_pool profile.values 1 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u699) u700) u701)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) u763)
  have u2628 : truth profile.values (Atom.bad 1 9 11) = false :=
    forceHead (sat_bad_pool profile.values 1 9 11) (fun tail => stripKnown (tail) u568)
  have u2652 : truth profile.values (Atom.bad 1 17 19) = false :=
    forceHead (sat_bad_pool profile.values 1 17 19) (fun tail => stripKnown (tail) u594)
  have u1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    forceHead (sat_bad_pool profile.values 1 0 39) (fun tail => stripKnown (tail) u692)
  have u1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    forceHead (sat_bad_pool profile.values 1 0 43) (fun tail => stripKnown (tail) u710)
  have u2624 : truth profile.values (Atom.bad 1 41 43) = false :=
    forceHead (sat_bad_pool profile.values 1 41 43) (fun tail => stripKnown (tail) u710)
  have u2565 : truth profile.values (Atom.bad 1 33 37) = false :=
    forceHead (sat_bad_pool profile.values 1 33 37) (fun tail => stripKnown (tail) u680)
  have u2104 : truth profile.values (Atom.bad 1 40 42) = false :=
    forceHead (sat_bad_pool profile.values 1 40 42) (fun tail => stripKnown (tail) u702)
  have u2082 : truth profile.values (Atom.bad 1 48 50) = false :=
    forceHead (sat_bad_pool profile.values 1 48 50) (fun tail => stripKnown (tail) u756)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u2648 : truth profile.values (Atom.bad 1 49 51) = false :=
    forceHead (sat_bad_pool profile.values 1 49 51) (fun tail => stripKnown (tail) u764)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (step7536 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2648) u2082) u2104) u2565) u2624) u2652) u2628) u835) u823) u822) u833) u824) u821) u5)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) u131)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) u131)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (step7537 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1120) u1102) u1048) u1594) u1538) u1362) u1115) u1089) u1043) inv130) u5)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 17 (by decide)) u81) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 18 (by decide)) u81) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (step7491 profile) u81) (fun tail => stripKnown (tail) inv141)
  have u84 : truth profile.values (Atom.value 1 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 19 (by decide)) u82) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 21 (by decide)) u82) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 18 50 (by decide)) u83) (fun tail => tail)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7532 profile) u36) (fun tail => tail)
  have u116 : truth profile.values (Atom.value 1 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 19 51 (by decide)) u84) (fun tail => tail)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = false :=
    forceHead (sat_bad_own profile.values 1 21 63) (fun tail => stripKnown (tail) u86)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (stripKnown (stripKnown (step7444 profile) u6) u115) (fun tail => tail)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = false :=
    forceHead (sat_bad_pool profile.values 0 0 51) (fun tail => stripKnown (tail) u406)
  have u2677 : truth profile.values (Atom.bad 1 51 63) = false :=
    forceHead (sat_bad_own profile.values 1 51 63) (fun tail => stripKnown (tail) u116)
  have u1058 : truth profile.values (Atom.cut 2 8 34) = false :=
    forceHead (sat_cut_left profile.values 2 8 34) (fun tail => stripKnown (tail) u137)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 400) u2863) (fun tail => stripKnown (stripKnown (tail) u2677) u1586)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (sat_pool profile.values 2 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1057) u1058) u1059)
  have u212 : truth profile.values (Atom.pool 0 12) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 12) u2864) (fun tail => tail)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u211 : truth profile.values (Atom.cut 0 4 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 12) u212) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 4 8) u211) (fun tail => tail)
  have u11 : truth profile.values (Atom.value 0 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 10 (by decide)) u9) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (step7367 profile) (fun tail => stripKnown (stripKnown (tail) u9) u115)
  have u43 : truth profile.values (Atom.value 0 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 10 42 (by decide)) u11) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (sat_cut_left profile.values 2 5 16) (fun tail => stripKnown (tail) u134)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    forceHead (sat_bad_own profile.values 0 42 63) (fun tail => stripKnown (tail) u43)
  have u956 : truth profile.values (Atom.cut 2 4 17) = false :=
    forceHead (sat_cut_left profile.values 2 4 17) (fun tail => stripKnown (tail) u133)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 91) u2474) u2475) u1668) (fun tail => tail)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (sat_pool profile.values 2 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u955) u956) u957)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 21) u1667) u958

end BinaryPMMS
