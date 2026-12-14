import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof03
import PMMS.Proof05
import PMMS.Proof06
import PMMS.Proof07
import PMMS.Proof12
import PMMS.Proof13
import PMMS.Proof14
import PMMS.Proof15
import PMMS.Proof16

namespace BinaryPMMS

theorem step8067 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 32), false), ((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv33 : truth profile.values (Atom.value 0 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), false)) (List.Mem.head _) h)
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7555 profile) (fun tail => stripKnown (tail) inv145)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) u97)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1284 : truth profile.values (Atom.bad 1 16 48) = false :=
    forceHead (sat_bad_pool profile.values 1 16 48) (fun tail => stripKnown (tail) u748)
  have u693 : truth profile.values (Atom.cut 1 8 32) = false :=
    forceHead (sat_cut_right profile.values 1 8 32) (fun tail => stripKnown (tail) u97)
  have u694 : truth profile.values (Atom.pool 1 40) = false :=
    forceHead (sat_pool profile.values 1 40) (fun tail => stripKnown (tail) u693)
  have u1306 : truth profile.values (Atom.bad 1 8 40) = false :=
    forceHead (sat_bad_pool profile.values 1 8 40) (fun tail => stripKnown (tail) u694)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step7787 profile) (fun tail => stripKnown (tail) u671)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 17 (by decide)) inv145) (fun tail => tail)
  have u148 : truth profile.values (Atom.value 2 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 19 (by decide)) u146) (fun tail => tail)
  have u152 : truth profile.values (Atom.value 2 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 19 23 (by decide)) u148) (fun tail => tail)
  have u3237 : truth profile.values (Atom.bad 2 23 55) = false :=
    forceHead (sat_bad_own profile.values 2 23 55) (fun tail => stripKnown (tail) u152)
  have u3236 : truth profile.values (Atom.bad 2 23 31) = false :=
    forceHead (sat_bad_own profile.values 2 23 31) (fun tail => stripKnown (tail) u152)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 20 (by decide)) inv145) (fun tail => tail)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 28 (by decide)) u149) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 24 (by decide)) inv145) (fun tail => tail)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    forceHead (sat_bad_own profile.values 2 24 59) (fun tail => stripKnown (tail) u153)
  have u34 : truth profile.values (Atom.value 0 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 33 (by decide)) inv33) (fun tail => tail)
  have u2798 : truth profile.values (Atom.bad 0 32 47) = false :=
    forceHead (sat_bad_own profile.values 0 32 47) (fun tail => stripKnown (tail) inv33)
  have u2799 : truth profile.values (Atom.bad 0 32 48) = false :=
    forceHead (sat_bad_own profile.values 0 32 48) (fun tail => stripKnown (tail) inv33)
  have u2809 : truth profile.values (Atom.bad 0 32 55) = false :=
    forceHead (sat_bad_own profile.values 0 32 55) (fun tail => stripKnown (tail) inv33)
  have u2810 : truth profile.values (Atom.bad 0 32 40) = false :=
    forceHead (sat_bad_own profile.values 0 32 40) (fun tail => stripKnown (tail) inv33)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 33 35 (by decide)) u34) (fun tail => tail)
  have u1283 : truth profile.values (Atom.bad 1 16 31) = true :=
    forceHead (step8003 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2798) u1284) u2799)
  have u1305 : truth profile.values (Atom.bad 1 8 31) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 215) u2810) u2809) u1306) (fun tail => stripKnown (stripKnown (tail) u3237) u3236)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step8049 profile) (fun tail => stripKnown (stripKnown (tail) u36) u1503)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 31) u1283) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 31) u1305) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) (fun tail => stripKnown (tail) u1608)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_left profile.values 1 4 24) (fun tail => stripKnown (tail) u69)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u632 : truth profile.values (Atom.cut 1 8 20) = false :=
    forceHead (sat_cut_left profile.values 1 8 20) (fun tail => stripKnown (tail) u73)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 28) u634) u631) u632) u633

theorem step8068 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 12), false), ((Atom.value 0 35), false), ((Atom.bad 2 16 51), true)] := by
  classical
  by_contra hfalse
  have inv77 : truth profile.values (Atom.value 1 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 12), false)) (List.Mem.head _) h)
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    forceHead (sat_bad_own profile.values 0 35 51) (fun tail => stripKnown (tail) inv36)
  have u1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    forceHead (sat_bad_own profile.values 0 35 47) (fun tail => stripKnown (tail) inv36)
  have u1447 : truth profile.values (Atom.bad 1 12 47) = false :=
    forceHead (sat_bad_own profile.values 1 12 47) (fun tail => stripKnown (tail) inv77)
  have u1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    forceHead (sat_bad_own profile.values 1 12 28) (fun tail => stripKnown (tail) inv77)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7856 profile) inv1449) u1445) u1446) u1448) u1447

theorem step8069 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), false), ((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.head _) h)
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7555 profile) (fun tail => stripKnown (tail) inv145)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step7787 profile) (fun tail => stripKnown (tail) u671)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 20 (by decide)) inv145) (fun tail => tail)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 28 (by decide)) u149) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    forceHead (sat_bad_own profile.values 2 16 51) (fun tail => stripKnown (tail) inv145)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) inv36)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) (fun tail => stripKnown (tail) u1608)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (step8068 profile) (fun tail => stripKnown (stripKnown (tail) inv36) u1449)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_left profile.values 1 12 16) (fun tail => stripKnown (tail) u77)
  exact stripKnown (stripKnown (stripKnown (step7518 profile) u77) u634) u631

theorem step8070 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 49), false), ((Atom.value 2 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv1110 : truth profile.values (Atom.pool 2 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 49), false)) (List.Mem.head _) h)
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1107 : truth profile.values (Atom.cut 2 17 32) = false :=
    forceHead (sat_cut_right profile.values 2 17 32) (fun tail => stripKnown (tail) inv161)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 51 (by decide)) u178) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (step7313 profile) (fun tail => stripKnown (tail) inv1110)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) u162) (fun tail => tail)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    forceHead (sat_bad_own profile.values 2 35 47) (fun tail => stripKnown (tail) u164)
  have u3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    forceHead (sat_bad_own profile.values 2 35 51) (fun tail => stripKnown (tail) u164)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (step8066 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u162) inv161) inv177)
  have u1109 : truth profile.values (Atom.cut 2 1 48) = false :=
    forceHead (sat_cut_left profile.values 2 1 48) (fun tail => stripKnown (tail) u130)
  have u1108 : truth profile.values (Atom.cut 2 16 33) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 2 49) inv1110) u1107) (fun tail => stripKnown (tail) u1109)
  have u145 : truth profile.values (Atom.value 2 16) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 16 33) u1108) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 20 (by decide)) u145) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (step7546 profile) (fun tail => stripKnown (tail) u145)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7555 profile) (fun tail => stripKnown (tail) u145)
  have u1540 : truth profile.values (Atom.bad 2 20 63) = false :=
    forceHead (sat_bad_own profile.values 2 20 63) (fun tail => stripKnown (tail) u149)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) u5)
  have u237 : truth profile.values (Atom.cut 0 4 16) = false :=
    forceHead (sat_cut_left profile.values 0 4 16) (fun tail => stripKnown (tail) u5)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u731 : truth profile.values (Atom.cut 1 15 32) = false :=
    forceHead (sat_cut_right profile.values 1 15 32) (fun tail => stripKnown (tail) u97)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u238 : truth profile.values (Atom.pool 0 20) = false :=
    forceHead (sat_pool profile.values 0 20) (fun tail => stripKnown (tail) u237)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step7787 profile) (fun tail => stripKnown (tail) u671)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u2852 : truth profile.values (Atom.bad 0 0 20) = false :=
    forceHead (sat_bad_pool profile.values 0 0 20) (fun tail => stripKnown (tail) u238)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8067 profile) (fun tail => stripKnown (tail) u145)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) u33)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (step8069 profile) (fun tail => stripKnown (tail) u145)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (sat_cut_right profile.values 0 8 35) (fun tail => stripKnown (tail) u36)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7532 profile) u36) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u349 : truth profile.values (Atom.cut 0 3 40) = false :=
    forceHead (sat_cut_left profile.values 0 3 40) (fun tail => stripKnown (tail) u4)
  have u346 : truth profile.values (Atom.cut 0 10 33) = false :=
    forceHead (sat_cut_right profile.values 0 10 33) (fun tail => stripKnown (tail) u34)
  have u347 : truth profile.values (Atom.cut 0 9 34) = false :=
    forceHead (sat_cut_right profile.values 0 9 34) (fun tail => stripKnown (tail) u35)
  have u2857 : truth profile.values (Atom.bad 0 16 51) = false :=
    forceHead (sat_bad_pool profile.values 0 16 51) (fun tail => stripKnown (tail) u406)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = false :=
    forceHead (sat_bad_pool profile.values 0 0 51) (fun tail => stripKnown (tail) u406)
  have u351 : truth profile.values (Atom.cut 0 1 42) = false :=
    forceHead (sat_cut_left profile.values 0 1 42) (fun tail => stripKnown (tail) u2)
  have u350 : truth profile.values (Atom.cut 0 2 41) = false :=
    forceHead (sat_cut_left profile.values 0 2 41) (fun tail => stripKnown (tail) u3)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 692) u2864) u2863) (fun tail => stripKnown (tail) u3192)
  have u352 : truth profile.values (Atom.pool 0 43) = false :=
    forceHead (sat_pool profile.values 0 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u345) u346) u347) u348) u349) u350) u351)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 63) u1418) (fun tail => tail)
  have u2851 : truth profile.values (Atom.bad 0 0 43) = false :=
    forceHead (sat_bad_pool profile.values 0 0 43) (fun tail => stripKnown (tail) u352)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_left profile.values 1 12 16) (fun tail => stripKnown (tail) u77)
  have u734 : truth profile.values (Atom.cut 1 12 35) = false :=
    forceHead (sat_cut_left profile.values 1 12 35) (fun tail => stripKnown (tail) u77)
  have u2697 : truth profile.values (Atom.bad 1 43 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 454) u2851) u2852) (fun tail => stripKnown (tail) u1540)
  have u742 : truth profile.values (Atom.cut 1 4 43) = false :=
    forceHead (sat_cut_left profile.values 1 4 43) (fun tail => stripKnown (tail) u69)
  have u738 : truth profile.values (Atom.cut 1 8 39) = false :=
    forceHead (sat_cut_left profile.values 1 8 39) (fun tail => stripKnown (tail) u73)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7518 profile) u77) (fun tail => stripKnown (tail) u631)
  have u108 : truth profile.values (Atom.value 1 43) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 43 63) u2697) (fun tail => tail)
  have u1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    forceHead (sat_bad_pool profile.values 1 12 28) (fun tail => stripKnown (tail) u634)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u76 : truth profile.values (Atom.value 1 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 11 43 (by decide)) (fun tail => stripKnown (tail) u108)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 35 43 (by decide)) (fun tail => stripKnown (tail) u108)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 41 43 (by decide)) (fun tail => stripKnown (tail) u108)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 42 43 (by decide)) (fun tail => stripKnown (tail) u108)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 494) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1607) u1606) u3182)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u735 : truth profile.values (Atom.cut 1 11 36) = false :=
    forceHead (sat_cut_left profile.values 1 11 36) (fun tail => stripKnown (tail) u76)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u740 : truth profile.values (Atom.cut 1 6 41) = false :=
    forceHead (sat_cut_right profile.values 1 6 41) (fun tail => stripKnown (tail) u106)
  have u741 : truth profile.values (Atom.cut 1 5 42) = false :=
    forceHead (sat_cut_right profile.values 1 5 42) (fun tail => stripKnown (tail) u107)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u743 : truth profile.values (Atom.cut 1 3 44) = false :=
    forceHead (sat_cut_left profile.values 1 3 44) (fun tail => stripKnown (tail) u68)
  have u737 : truth profile.values (Atom.cut 1 9 38) = false :=
    forceHead (sat_cut_left profile.values 1 9 38) (fun tail => stripKnown (tail) u74)
  have u736 : truth profile.values (Atom.cut 1 10 37) = false :=
    forceHead (sat_cut_left profile.values 1 10 37) (fun tail => stripKnown (tail) u75)
  have u732 : truth profile.values (Atom.cut 1 14 33) = false :=
    forceHead (sat_cut_right profile.values 1 14 33) (fun tail => stripKnown (tail) u98)
  have u733 : truth profile.values (Atom.cut 1 13 34) = false :=
    forceHead (sat_cut_right profile.values 1 13 34) (fun tail => stripKnown (tail) u99)
  have u739 : truth profile.values (Atom.cut 1 7 40) = false :=
    forceHead (sat_cut_right profile.values 1 7 40) (fun tail => stripKnown (tail) u105)
  have u746 : truth profile.values (Atom.pool 1 47) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7796 profile) u735) u740) u731) u733) u734) u732) u742) u736) u738) u737) u739) u741) (fun tail => stripKnown (tail) u743)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u1447 : truth profile.values (Atom.bad 1 12 47) = false :=
    forceHead (sat_bad_pool profile.values 1 12 47) (fun tail => stripKnown (tail) u746)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (stripKnown (step7450 profile) u21) (fun tail => tail)
  have u2858 : truth profile.values (Atom.bad 0 16 28) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 530) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2857) u1448) u1447) u3188) u3187)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 16 28) u2858) u276

theorem step8071 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 16), false), ((Atom.value 0 35), true), ((Atom.value 2 49), false)] := by
  classical
  by_contra hfalse
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.head _) h)
  have inv36 : truth profile.values (Atom.value 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv178 : truth profile.values (Atom.value 2 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 49), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u349 : truth profile.values (Atom.cut 0 3 40) = false :=
    forceHead (sat_cut_left profile.values 0 3 40) (fun tail => stripKnown (tail) u4)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u350 : truth profile.values (Atom.cut 0 2 41) = false :=
    forceHead (sat_cut_left profile.values 0 2 41) (fun tail => stripKnown (tail) u3)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (sat_cut_right profile.values 0 8 35) (fun tail => stripKnown (tail) inv36)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u347 : truth profile.values (Atom.cut 0 9 34) = false :=
    forceHead (sat_cut_right profile.values 0 9 34) (fun tail => stripKnown (tail) u35)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) u33)
  have u346 : truth profile.values (Atom.cut 0 10 33) = false :=
    forceHead (sat_cut_right profile.values 0 10 33) (fun tail => stripKnown (tail) u34)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u351 : truth profile.values (Atom.cut 0 1 42) = false :=
    forceHead (sat_cut_left profile.values 0 1 42) (fun tail => stripKnown (tail) u2)
  have u352 : truth profile.values (Atom.pool 0 43) = false :=
    forceHead (sat_pool profile.values 0 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u345) u346) u347) u348) u349) u350) u351)
  have u2851 : truth profile.values (Atom.bad 0 0 43) = false :=
    forceHead (sat_bad_pool profile.values 0 0 43) (fun tail => stripKnown (tail) u352)
  have u1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    forceHead (sat_bad_pool profile.values 0 35 43) (fun tail => stripKnown (tail) u352)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_left profile.values 0 3 36) (fun tail => stripKnown (tail) u4)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) u33)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (sat_cut_left profile.values 0 2 37) (fun tail => stripKnown (tail) u3)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_left profile.values 0 1 38) (fun tail => stripKnown (tail) u2)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_right profile.values 0 4 35) (fun tail => stripKnown (tail) inv36)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_right profile.values 0 6 33) (fun tail => stripKnown (tail) u34)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_pool profile.values 0 38 39) (fun tail => stripKnown (tail) u334)
  have u1749 : truth profile.values (Atom.bad 0 5 39) = false :=
    forceHead (sat_bad_pool profile.values 0 5 39) (fun tail => stripKnown (tail) u334)
  have u1743 : truth profile.values (Atom.bad 0 37 39) = false :=
    forceHead (sat_bad_pool profile.values 0 37 39) (fun tail => stripKnown (tail) u334)
  have u1318 : truth profile.values (Atom.bad 0 7 39) = false :=
    forceHead (sat_bad_pool profile.values 0 7 39) (fun tail => stripKnown (tail) u334)
  have u427 : truth profile.values (Atom.cut 0 23 32) = false :=
    forceHead (sat_cut_right profile.values 0 23 32) (fun tail => stripKnown (tail) u33)
  have u440 : truth profile.values (Atom.cut 0 2 53) = false :=
    forceHead (sat_cut_left profile.values 0 2 53) (fun tail => stripKnown (tail) u3)
  have u441 : truth profile.values (Atom.cut 0 1 54) = false :=
    forceHead (sat_cut_left profile.values 0 1 54) (fun tail => stripKnown (tail) u2)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7532 profile) inv36) (fun tail => tail)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = false :=
    forceHead (sat_bad_pool profile.values 0 0 51) (fun tail => stripKnown (tail) u406)
  have u429 : truth profile.values (Atom.cut 0 21 34) = false :=
    forceHead (sat_cut_right profile.values 0 21 34) (fun tail => stripKnown (tail) u35)
  have u428 : truth profile.values (Atom.cut 0 22 33) = false :=
    forceHead (sat_cut_right profile.values 0 22 33) (fun tail => stripKnown (tail) u34)
  have u439 : truth profile.values (Atom.cut 0 3 52) = false :=
    forceHead (sat_cut_left profile.values 0 3 52) (fun tail => stripKnown (tail) u4)
  have u430 : truth profile.values (Atom.cut 0 20 35) = false :=
    forceHead (sat_cut_right profile.values 0 20 35) (fun tail => stripKnown (tail) inv36)
  have u186 : truth profile.values (Atom.value 2 57) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 57 (by decide)) inv178) (fun tail => tail)
  have u3078 : truth profile.values (Atom.bad 2 57 63) = false :=
    forceHead (sat_bad_own profile.values 2 57 63) (fun tail => stripKnown (tail) u186)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 51 (by decide)) inv178) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 17 (by decide)) inv145) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 20 (by decide)) inv145) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 24 (by decide)) inv145) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (step7546 profile) (fun tail => stripKnown (tail) inv145)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7555 profile) (fun tail => stripKnown (tail) inv145)
  have u148 : truth profile.values (Atom.value 2 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 19 (by decide)) u146) (fun tail => tail)
  have u1540 : truth profile.values (Atom.bad 2 20 63) = false :=
    forceHead (sat_bad_own profile.values 2 20 63) (fun tail => stripKnown (tail) u149)
  have u1574 : truth profile.values (Atom.bad 2 20 55) = false :=
    forceHead (sat_bad_own profile.values 2 20 55) (fun tail => stripKnown (tail) u149)
  have u1367 : truth profile.values (Atom.bad 2 24 31) = false :=
    forceHead (sat_bad_own profile.values 2 24 31) (fun tail => stripKnown (tail) u153)
  have u1368 : truth profile.values (Atom.bad 2 24 56) = false :=
    forceHead (sat_bad_own profile.values 2 24 56) (fun tail => stripKnown (tail) u153)
  have u1747 : truth profile.values (Atom.bad 2 24 61) = false :=
    forceHead (sat_bad_own profile.values 2 24 61) (fun tail => stripKnown (tail) u153)
  have u1748 : truth profile.values (Atom.bad 2 24 26) = false :=
    forceHead (sat_bad_own profile.values 2 24 26) (fun tail => stripKnown (tail) u153)
  have u1753 : truth profile.values (Atom.bad 2 24 29) = false :=
    forceHead (sat_bad_own profile.values 2 24 29) (fun tail => stripKnown (tail) u153)
  have u1754 : truth profile.values (Atom.bad 2 24 58) = false :=
    forceHead (sat_bad_own profile.values 2 24 58) (fun tail => stripKnown (tail) u153)
  have u1898 : truth profile.values (Atom.bad 2 24 25) = false :=
    forceHead (sat_bad_own profile.values 2 24 25) (fun tail => stripKnown (tail) u153)
  have u1899 : truth profile.values (Atom.bad 2 24 62) = false :=
    forceHead (sat_bad_own profile.values 2 24 62) (fun tail => stripKnown (tail) u153)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) u5)
  have u237 : truth profile.values (Atom.cut 0 4 16) = false :=
    forceHead (sat_cut_left profile.values 0 4 16) (fun tail => stripKnown (tail) u5)
  have u438 : truth profile.values (Atom.cut 0 4 51) = false :=
    forceHead (sat_cut_left profile.values 0 4 51) (fun tail => stripKnown (tail) u5)
  have u675 : truth profile.values (Atom.cut 1 4 32) = false :=
    forceHead (sat_cut_right profile.values 1 4 32) (fun tail => stripKnown (tail) u97)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (sat_cut_right profile.values 1 7 32) (fun tail => stripKnown (tail) u97)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (sat_cut_right profile.values 1 11 32) (fun tail => stripKnown (tail) u97)
  have u731 : truth profile.values (Atom.cut 1 15 32) = false :=
    forceHead (sat_cut_right profile.values 1 15 32) (fun tail => stripKnown (tail) u97)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (sat_cut_right profile.values 1 24 32) (fun tail => stripKnown (tail) u97)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (sat_cut_right profile.values 1 25 32) (fun tail => stripKnown (tail) u97)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (sat_cut_right profile.values 1 26 32) (fun tail => stripKnown (tail) u97)
  have u156 : truth profile.values (Atom.value 2 27) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 19 27 (by decide)) u148) (fun tail => tail)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u238 : truth profile.values (Atom.pool 0 20) = false :=
    forceHead (sat_pool profile.values 0 20) (fun tail => stripKnown (tail) u237)
  have u676 : truth profile.values (Atom.pool 1 36) = false :=
    forceHead (sat_pool profile.values 1 36) (fun tail => stripKnown (tail) u675)
  have u3221 : truth profile.values (Atom.bad 2 27 63) = false :=
    forceHead (sat_bad_own profile.values 2 27 63) (fun tail => stripKnown (tail) u156)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u2852 : truth profile.values (Atom.bad 0 0 20) = false :=
    forceHead (sat_bad_pool profile.values 0 0 20) (fun tail => stripKnown (tail) u238)
  have u1524 : truth profile.values (Atom.bad 1 0 36) = false :=
    forceHead (sat_bad_pool profile.values 1 0 36) (fun tail => stripKnown (tail) u676)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 692) u2864) u2863) (fun tail => stripKnown (tail) u3192)
  have u2697 : truth profile.values (Atom.bad 1 43 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 454) u2851) u2852) (fun tail => stripKnown (tail) u1540)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 63) u1418) (fun tail => tail)
  have u108 : truth profile.values (Atom.value 1 43) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 43 63) u2697) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_left profile.values 1 12 16) (fun tail => stripKnown (tail) u77)
  have u734 : truth profile.values (Atom.cut 1 12 35) = false :=
    forceHead (sat_cut_left profile.values 1 12 35) (fun tail => stripKnown (tail) u77)
  have u76 : truth profile.values (Atom.value 1 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 11 43 (by decide)) (fun tail => stripKnown (tail) u108)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 35 43 (by decide)) (fun tail => stripKnown (tail) u108)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 41 43 (by decide)) (fun tail => stripKnown (tail) u108)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 42 43 (by decide)) (fun tail => stripKnown (tail) u108)
  have u742 : truth profile.values (Atom.cut 1 4 43) = false :=
    forceHead (sat_cut_right profile.values 1 4 43) (fun tail => stripKnown (tail) u108)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_left profile.values 1 8 35) (fun tail => stripKnown (tail) u73)
  have u738 : truth profile.values (Atom.cut 1 8 39) = false :=
    forceHead (sat_cut_left profile.values 1 8 39) (fun tail => stripKnown (tail) u73)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_left profile.values 1 8 48) (fun tail => stripKnown (tail) u73)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7518 profile) u77) (fun tail => stripKnown (tail) u631)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_left profile.values 1 11 16) (fun tail => stripKnown (tail) u76)
  have u735 : truth profile.values (Atom.cut 1 11 36) = false :=
    forceHead (sat_cut_left profile.values 1 11 36) (fun tail => stripKnown (tail) u76)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u740 : truth profile.values (Atom.cut 1 6 41) = false :=
    forceHead (sat_cut_right profile.values 1 6 41) (fun tail => stripKnown (tail) u106)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_right profile.values 1 16 41) (fun tail => stripKnown (tail) u106)
  have u741 : truth profile.values (Atom.cut 1 5 42) = false :=
    forceHead (sat_cut_right profile.values 1 5 42) (fun tail => stripKnown (tail) u107)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_right profile.values 1 16 42) (fun tail => stripKnown (tail) u107)
  have u1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    forceHead (sat_bad_pool profile.values 1 8 28) (fun tail => stripKnown (tail) u634)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_left profile.values 1 3 24) (fun tail => stripKnown (tail) u68)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_left profile.values 1 3 36) (fun tail => stripKnown (tail) u68)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u743 : truth profile.values (Atom.cut 1 3 44) = false :=
    forceHead (sat_cut_left profile.values 1 3 44) (fun tail => stripKnown (tail) u68)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_left profile.values 1 9 16) (fun tail => stripKnown (tail) u74)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_left profile.values 1 9 18) (fun tail => stripKnown (tail) u74)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_left profile.values 1 9 34) (fun tail => stripKnown (tail) u74)
  have u737 : truth profile.values (Atom.cut 1 9 38) = false :=
    forceHead (sat_cut_left profile.values 1 9 38) (fun tail => stripKnown (tail) u74)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_left profile.values 1 9 48) (fun tail => stripKnown (tail) u74)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_left profile.values 1 10 16) (fun tail => stripKnown (tail) u75)
  have u624 : truth profile.values (Atom.cut 1 10 17) = false :=
    forceHead (sat_cut_left profile.values 1 10 17) (fun tail => stripKnown (tail) u75)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_left profile.values 1 10 33) (fun tail => stripKnown (tail) u75)
  have u736 : truth profile.values (Atom.cut 1 10 37) = false :=
    forceHead (sat_cut_left profile.values 1 10 37) (fun tail => stripKnown (tail) u75)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_left profile.values 1 10 48) (fun tail => stripKnown (tail) u75)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u732 : truth profile.values (Atom.cut 1 14 33) = false :=
    forceHead (sat_cut_right profile.values 1 14 33) (fun tail => stripKnown (tail) u98)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_right profile.values 1 24 33) (fun tail => stripKnown (tail) u98)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u733 : truth profile.values (Atom.cut 1 13 34) = false :=
    forceHead (sat_cut_right profile.values 1 13 34) (fun tail => stripKnown (tail) u99)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_right profile.values 1 24 34) (fun tail => stripKnown (tail) u99)
  have u739 : truth profile.values (Atom.cut 1 7 40) = false :=
    forceHead (sat_cut_right profile.values 1 7 40) (fun tail => stripKnown (tail) u105)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_right profile.values 1 16 40) (fun tail => stripKnown (tail) u105)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_right profile.values 1 17 40) (fun tail => stripKnown (tail) u105)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_right profile.values 1 18 40) (fun tail => stripKnown (tail) u105)
  have u746 : truth profile.values (Atom.pool 1 47) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7796 profile) u735) u740) u731) u733) u734) u732) u742) u736) u738) u737) u739) u741) (fun tail => stripKnown (tail) u743)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (step7781 profile) (fun tail => stripKnown (stripKnown (tail) u615) u616)
  have u630 : truth profile.values (Atom.pool 1 27) = false :=
    forceHead (step7783 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u627) u625) u624) u626) u623)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (step7793 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u707) u706) u703) u704) u705)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) u808) u809) u810) u805)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7804 profile) u817) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u818) u814) u813) u815) u816)
  have u1287 : truth profile.values (Atom.bad 1 0 47) = false :=
    forceHead (sat_bad_pool profile.values 1 0 47) (fun tail => stripKnown (tail) u746)
  have u1365 : truth profile.values (Atom.bad 1 32 39) = false :=
    forceHead (sat_bad_pool profile.values 1 32 39) (fun tail => stripKnown (tail) u692)
  have u1745 : truth profile.values (Atom.bad 1 2 39) = false :=
    forceHead (sat_bad_pool profile.values 1 2 39) (fun tail => stripKnown (tail) u692)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (sat_bad_pool profile.values 1 34 39) (fun tail => stripKnown (tail) u692)
  have u2456 : truth profile.values (Atom.bad 1 1 39) = false :=
    forceHead (sat_bad_pool profile.values 1 1 39) (fun tail => stripKnown (tail) u692)
  have u2457 : truth profile.values (Atom.bad 1 1 25) = false :=
    forceHead (sat_bad_pool profile.values 1 1 25) (fun tail => stripKnown (tail) u618)
  have u1523 : truth profile.values (Atom.bad 1 0 27) = false :=
    forceHead (sat_bad_pool profile.values 1 0 27) (fun tail => stripKnown (tail) u630)
  have u1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    forceHead (sat_bad_pool profile.values 1 8 43) (fun tail => stripKnown (tail) u710)
  have u1746 : truth profile.values (Atom.bad 1 2 26) = false :=
    forceHead (sat_bad_pool profile.values 1 2 26) (fun tail => stripKnown (tail) u622)
  have u1366 : truth profile.values (Atom.bad 1 32 56) = false :=
    forceHead (sat_bad_pool profile.values 1 32 56) (fun tail => stripKnown (tail) u804)
  have u2275 : truth profile.values (Atom.bad 1 0 57) = false :=
    forceHead (sat_bad_pool profile.values 1 0 57) (fun tail => stripKnown (tail) u812)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    forceHead (sat_bad_pool profile.values 1 34 58) (fun tail => stripKnown (tail) u820)
  have u2788 : truth profile.values (Atom.bad 0 16 63) = true :=
    forceHead (stripKnown (step8002 profile) u1287) (fun tail => tail)
  have u1317 : truth profile.values (Atom.bad 0 7 31) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 459) u1318) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1365) u1366) u1367) u1368)
  have u1744 : truth profile.values (Atom.bad 0 37 61) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 219) u1743) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1745) u1746) u1747) u1748)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 217) u2454) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2456) u2457) u1899) u1898)
  have u2702 : truth profile.values (Atom.bad 0 36 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 224) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1524) u1523) u3221)
  have u1481 : truth profile.values (Atom.bad 0 35 55) = true :=
    forceHead (stripKnown (step7868 profile) u1574) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1573) u1572) u1482)
  have u2412 : truth profile.values (Atom.bad 0 6 63) = true :=
    forceHead (stripKnown (step7976 profile) u2275) (fun tail => stripKnown (tail) u3078)
  have u1750 : truth profile.values (Atom.bad 0 5 29) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 462) u1749) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1751) u1752) u1753) u1754)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 16 63) u2788) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 7 31) u1317) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 61) u1744) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 62) u2455) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 63) u2702) (fun tail => tail)
  have u442 : truth profile.values (Atom.pool 0 55) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 35 55) u1481) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 6 63) u2412) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 5 29) u1750) (fun tail => tail)
  have u434 : truth profile.values (Atom.cut 0 16 39) = false :=
    forceHead (sat_cut_left profile.values 0 16 39) (fun tail => stripKnown (tail) u17)
  have u435 : truth profile.values (Atom.cut 0 7 48) = false :=
    forceHead (sat_cut_left profile.values 0 7 48) (fun tail => stripKnown (tail) u8)
  have u432 : truth profile.values (Atom.cut 0 18 37) = false :=
    forceHead (sat_cut_right profile.values 0 18 37) (fun tail => stripKnown (tail) u38)
  have u433 : truth profile.values (Atom.cut 0 17 38) = false :=
    forceHead (sat_cut_right profile.values 0 17 38) (fun tail => stripKnown (tail) u39)
  have u431 : truth profile.values (Atom.cut 0 19 36) = false :=
    forceHead (sat_cut_right profile.values 0 19 36) (fun tail => stripKnown (tail) u37)
  have u436 : truth profile.values (Atom.cut 0 6 49) = false :=
    forceHead (sat_cut_left profile.values 0 6 49) (fun tail => stripKnown (tail) u7)
  have u437 : truth profile.values (Atom.cut 0 5 50) = false :=
    forceHead (sat_cut_left profile.values 0 5 50) (fun tail => stripKnown (tail) u6)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 55) u442) u427) u428) u429) u430) u431) u432) u433) u434) u435) u436) u437) u438) u439) u440) u441

theorem step8073 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 9), true), ((Atom.value 1 10), true), ((Atom.value 1 32), true), ((Atom.value 1 12), true), ((Atom.value 0 35), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv74 : truth profile.values (Atom.value 1 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 9), true)) (List.Mem.head _) h)
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv97 : truth profile.values (Atom.value 1 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv77 : truth profile.values (Atom.value 1 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv36 : truth profile.values (Atom.value 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u736 : truth profile.values (Atom.cut 1 10 37) = false :=
    forceHead (sat_cut_left profile.values 1 10 37) (fun tail => stripKnown (tail) inv75)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) inv75)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) inv97)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (sat_bad_pool profile.values 1 0 48) (fun tail => stripKnown (tail) u748)
  have u1290 : truth profile.values (Atom.bad 1 32 48) = false :=
    forceHead (sat_bad_pool profile.values 1 32 48) (fun tail => stripKnown (tail) u748)
  have u731 : truth profile.values (Atom.cut 1 15 32) = false :=
    forceHead (sat_cut_right profile.values 1 15 32) (fun tail => stripKnown (tail) inv97)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) inv77)
  have u738 : truth profile.values (Atom.cut 1 8 39) = false :=
    forceHead (sat_cut_left profile.values 1 8 39) (fun tail => stripKnown (tail) u73)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) inv77)
  have u742 : truth profile.values (Atom.cut 1 4 43) = false :=
    forceHead (sat_cut_left profile.values 1 4 43) (fun tail => stripKnown (tail) u69)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u734 : truth profile.values (Atom.cut 1 12 35) = false :=
    forceHead (sat_cut_left profile.values 1 12 35) (fun tail => stripKnown (tail) inv77)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_right profile.values 1 3 12) (fun tail => stripKnown (tail) inv77)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_right profile.values 0 16 32) (fun tail => stripKnown (tail) u33)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  have u2791 : truth profile.values (Atom.bad 0 16 48) = false :=
    forceHead (sat_bad_pool profile.values 0 16 48) (fun tail => stripKnown (tail) u390)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) u3)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) u33)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_right profile.values 0 16 34) (fun tail => stripKnown (tail) u35)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) u396) u397)
  have u2519 : truth profile.values (Atom.bad 0 2 50) = false :=
    forceHead (sat_bad_pool profile.values 0 2 50) (fun tail => stripKnown (tail) u398)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) u34)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u1847 : truth profile.values (Atom.bad 0 1 49) = false :=
    forceHead (sat_bad_pool profile.values 0 1 49) (fun tail => stripKnown (tail) u394)
  have u443 : truth profile.values (Atom.cut 0 24 32) = false :=
    forceHead (sat_cut_right profile.values 0 24 32) (fun tail => stripKnown (tail) u33)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_right profile.values 0 20 32) (fun tail => stripKnown (tail) u33)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (sat_cut_left profile.values 0 2 29) (fun tail => stripKnown (tail) u3)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_left profile.values 0 3 28) (fun tail => stripKnown (tail) u4)
  have u1851 : truth profile.values (Atom.bad 2 48 62) = false :=
    forceHead (sat_bad_own profile.values 2 48 62) (fun tail => stripKnown (tail) inv177)
  have u1850 : truth profile.values (Atom.bad 2 48 49) = false :=
    forceHead (sat_bad_own profile.values 2 48 49) (fun tail => stripKnown (tail) inv177)
  have u1660 : truth profile.values (Atom.bad 2 48 50) = false :=
    forceHead (sat_bad_own profile.values 2 48 50) (fun tail => stripKnown (tail) inv177)
  have u1659 : truth profile.values (Atom.bad 2 48 61) = false :=
    forceHead (sat_bad_own profile.values 2 48 61) (fun tail => stripKnown (tail) inv177)
  have u1416 : truth profile.values (Atom.bad 2 48 52) = false :=
    forceHead (sat_bad_own profile.values 2 48 52) (fun tail => stripKnown (tail) inv177)
  have u1415 : truth profile.values (Atom.bad 2 48 59) = false :=
    forceHead (sat_bad_own profile.values 2 48 59) (fun tail => stripKnown (tail) inv177)
  have u1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    forceHead (sat_bad_own profile.values 2 48 56) (fun tail => stripKnown (tail) inv177)
  have u1339 : truth profile.values (Atom.bad 2 48 55) = false :=
    forceHead (sat_bad_own profile.values 2 48 55) (fun tail => stripKnown (tail) inv177)
  have u1295 : truth profile.values (Atom.bad 2 48 63) = false :=
    forceHead (sat_bad_own profile.values 2 48 63) (fun tail => stripKnown (tail) inv177)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_right profile.values 1 6 9) (fun tail => stripKnown (tail) inv74)
  have u737 : truth profile.values (Atom.cut 1 9 38) = false :=
    forceHead (sat_cut_left profile.values 1 9 38) (fun tail => stripKnown (tail) inv74)
  have u586 : truth profile.values (Atom.pool 1 15) = false :=
    forceHead (step7776 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u582) u581) u579) u580) u583)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = false :=
    forceHead (sat_bad_pool profile.values 1 0 15) (fun tail => stripKnown (tail) u586)
  have u1848 : truth profile.values (Atom.bad 1 14 15) = false :=
    forceHead (sat_bad_pool profile.values 1 14 15) (fun tail => stripKnown (tail) u586)
  have u2520 : truth profile.values (Atom.bad 1 13 15) = false :=
    forceHead (sat_bad_pool profile.values 1 13 15) (fun tail => stripKnown (tail) u586)
  have u2720 : truth profile.values (Atom.bad 1 11 15) = false :=
    forceHead (sat_bad_pool profile.values 1 11 15) (fun tail => stripKnown (tail) u586)
  have u2784 : truth profile.values (Atom.bad 1 7 15) = false :=
    forceHead (sat_bad_pool profile.values 1 7 15) (fun tail => stripKnown (tail) u586)
  have u2786 : truth profile.values (Atom.bad 0 48 63) = true :=
    forceHead (step8000 profile) (fun tail => stripKnown (stripKnown (tail) u1293) u1294)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 648) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1293) u1294) u1295)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 48 63) u2786) (fun tail => tail)
  have u16 : truth profile.values (Atom.value 0 15) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 15 63) u1277) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 48 (by decide)) (fun tail => stripKnown (tail) u49)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_right profile.values 0 4 48) (fun tail => stripKnown (tail) u49)
  have u445 : truth profile.values (Atom.cut 0 8 48) = false :=
    forceHead (sat_cut_right profile.values 0 8 48) (fun tail => stripKnown (tail) u49)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 7 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u12 : truth profile.values (Atom.value 0 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 11 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 13 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 14 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (sat_cut_left profile.values 0 15 16) (fun tail => stripKnown (tail) u16)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (sat_cut_left profile.values 0 16 36) (fun tail => stripKnown (tail) u17)
  have u444 : truth profile.values (Atom.cut 0 16 40) = false :=
    forceHead (sat_cut_left profile.values 0 16 40) (fun tail => stripKnown (tail) u17)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (sat_cut_left profile.values 0 7 24) (fun tail => stripKnown (tail) u8)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 11 (by decide)) (fun tail => stripKnown (tail) u12)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 11 (by decide)) (fun tail => stripKnown (tail) u12)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_left profile.values 0 11 20) (fun tail => stripKnown (tail) u12)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (sat_cut_left profile.values 0 13 18) (fun tail => stripKnown (tail) u14)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_left profile.values 0 14 17) (fun tail => stripKnown (tail) u15)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (stripKnown (stripKnown (step7343 profile) u15) u13) (fun tail => tail)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (sat_pool profile.values 0 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u443) u444) u445)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (sat_cut_left profile.values 0 5 26) (fun tail => stripKnown (tail) u6)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_left profile.values 0 6 25) (fun tail => stripKnown (tail) u7)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (sat_cut_left profile.values 0 10 21) (fun tail => stripKnown (tail) u11)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u1846 : truth profile.values (Atom.bad 0 1 15) = false :=
    forceHead (sat_bad_pool profile.values 0 1 15) (fun tail => stripKnown (tail) u228)
  have u2518 : truth profile.values (Atom.bad 0 2 15) = false :=
    forceHead (sat_bad_pool profile.values 0 2 15) (fun tail => stripKnown (tail) u228)
  have u2718 : truth profile.values (Atom.bad 0 4 15) = false :=
    forceHead (sat_bad_pool profile.values 0 4 15) (fun tail => stripKnown (tail) u228)
  have u2782 : truth profile.values (Atom.bad 0 8 15) = false :=
    forceHead (sat_bad_pool profile.values 0 8 15) (fun tail => stripKnown (tail) u228)
  have u2719 : truth profile.values (Atom.bad 0 4 52) = false :=
    forceHead (sat_bad_pool profile.values 0 4 52) (fun tail => stripKnown (tail) u410)
  have u2783 : truth profile.values (Atom.bad 0 8 56) = false :=
    forceHead (sat_bad_pool profile.values 0 8 56) (fun tail => stripKnown (tail) u446)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (sat_cut_left profile.values 0 8 23) (fun tail => stripKnown (tail) u9)
  have u308 : truth profile.values (Atom.pool 0 31) = false :=
    forceHead (sat_pool profile.values 0 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307)
  have u1849 : truth profile.values (Atom.bad 1 14 62) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 687) u1846) u1847) u1848) (fun tail => stripKnown (stripKnown (tail) u1850) u1851)
  have u2521 : truth profile.values (Atom.bad 1 13 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 685) u2518) u2519) u2520) (fun tail => stripKnown (stripKnown (tail) u1660) u1659)
  have u2721 : truth profile.values (Atom.bad 1 11 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 679) u2718) u2719) u2720) (fun tail => stripKnown (stripKnown (tail) u1416) u1415)
  have u2785 : truth profile.values (Atom.bad 1 7 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 661) u2782) u2783) u2784) (fun tail => stripKnown (stripKnown (tail) u1340) u1339)
  have u2790 : truth profile.values (Atom.bad 0 16 31) = false :=
    forceHead (sat_bad_pool profile.values 0 16 31) (fun tail => stripKnown (tail) u308)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 62) u1849) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 13 61) u2521) (fun tail => tail)
  have u76 : truth profile.values (Atom.value 1 11) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 11 59) u2721) (fun tail => tail)
  have u72 : truth profile.values (Atom.value 1 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 7 55) u2785) (fun tail => tail)
  have u1289 : truth profile.values (Atom.bad 1 32 47) = true :=
    forceHead (stripKnown (step8001 profile) u2790) (fun tail => stripKnown (stripKnown (tail) u1290) u2791)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u732 : truth profile.values (Atom.cut 1 14 33) = false :=
    forceHead (sat_cut_left profile.values 1 14 33) (fun tail => stripKnown (tail) u79)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u733 : truth profile.values (Atom.cut 1 13 34) = false :=
    forceHead (sat_cut_left profile.values 1 13 34) (fun tail => stripKnown (tail) u78)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u735 : truth profile.values (Atom.cut 1 11 36) = false :=
    forceHead (sat_cut_left profile.values 1 11 36) (fun tail => stripKnown (tail) u76)
  have u739 : truth profile.values (Atom.cut 1 7 40) = false :=
    forceHead (sat_cut_left profile.values 1 7 40) (fun tail => stripKnown (tail) u72)
  have u746 : truth profile.values (Atom.pool 1 47) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 32 47) u1289) (fun tail => tail)
  have u740 : truth profile.values (Atom.cut 1 6 41) = false :=
    forceHead (sat_cut_left profile.values 1 6 41) (fun tail => stripKnown (tail) u71)
  have u741 : truth profile.values (Atom.cut 1 5 42) = false :=
    forceHead (sat_cut_left profile.values 1 5 42) (fun tail => stripKnown (tail) u70)
  have u743 : truth profile.values (Atom.cut 1 3 44) = false :=
    forceHead (sat_cut_left profile.values 1 3 44) (fun tail => stripKnown (tail) u68)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7796 profile) u735) u740) u731) u733) u734) u732) u742) u736) u738) u737) u739) u741) u746) u743

theorem step8074 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 4), true), ((Atom.pool 0 13), false), ((Atom.pool 0 52), false), ((Atom.bad 1 45 61), true), ((Atom.bad 1 45 47), true), ((Atom.bad 2 2 18), true), ((Atom.cut 2 16 34), true), ((Atom.bad 0 16 18), true), ((Atom.cut 0 20 32), true), ((Atom.cut 0 1 12), true), ((Atom.cut 2 18 32), true), ((Atom.bad 2 58 63), true)] := by
  classical
  by_contra hfalse
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.head _) h)
  have inv216 : truth profile.values (Atom.pool 0 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 13), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv410 : truth profile.values (Atom.pool 0 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 52), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2517 : truth profile.values (Atom.bad 1 45 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 45 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2516 : truth profile.values (Atom.bad 1 45 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 45 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2080 : truth profile.values (Atom.bad 2 2 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv2948 : truth profile.values (Atom.bad 0 16 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv407 : truth profile.values (Atom.cut 0 20 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 20 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv215 : truth profile.values (Atom.cut 0 1 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1111 : truth profile.values (Atom.cut 2 18 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 58 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) inv5)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) inv5)
  have u213 : truth profile.values (Atom.cut 0 5 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 13) inv216) (fun tail => stripKnown (stripKnown (tail) u214) inv215)
  have u408 : truth profile.values (Atom.cut 0 16 36) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 52) inv410) inv407) (fun tail => stripKnown (tail) u409)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 5 8) u213) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 16 36) u408) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = true :=
    forceHead (stripKnown (step7765 profile) u6) (fun tail => stripKnown (tail) inv2166)
  have u2947 : truth profile.values (Atom.bad 0 16 61) = false :=
    forceHead (sat_bad_own profile.values 0 16 61) (fun tail => stripKnown (tail) u17)
  have u1114 : truth profile.values (Atom.pool 2 50) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 50) u1636) (fun tail => tail)
  have u2079 : truth profile.values (Atom.bad 2 2 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 286) u2947) inv2948) inv2517) inv2516) inv2080) (fun tail => tail)
  have u1113 : truth profile.values (Atom.cut 2 2 48) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 50) u1114) inv1111) inv1112) (fun tail => tail)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 2 47) u2079) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 2 48) u1113) u131

theorem step8075 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 9), false), ((Atom.value 0 35), true), ((Atom.cut 2 18 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv74 : truth profile.values (Atom.value 1 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 9), false)) (List.Mem.head _) h)
  have inv36 : truth profile.values (Atom.value 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1111 : truth profile.values (Atom.cut 2 18 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8071 profile) (fun tail => stripKnown (stripKnown (tail) inv36) u178)
  have u947 : truth profile.values (Atom.cut 2 2 16) = false :=
    forceHead (sat_cut_right profile.values 2 2 16) (fun tail => stripKnown (tail) u145)
  have u948 : truth profile.values (Atom.pool 2 18) = false :=
    forceHead (sat_pool profile.values 2 18) (fun tail => stripKnown (tail) u947)
  have u2080 : truth profile.values (Atom.bad 2 2 18) = false :=
    forceHead (sat_bad_pool profile.values 2 2 18) (fun tail => stripKnown (tail) u948)
  have u1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    forceHead (sat_cut_left profile.values 2 16 34) (fun tail => stripKnown (tail) u145)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u231 : truth profile.values (Atom.cut 0 2 16) = false :=
    forceHead (sat_cut_left profile.values 0 2 16) (fun tail => stripKnown (tail) u3)
  have u232 : truth profile.values (Atom.pool 0 18) = false :=
    forceHead (sat_pool profile.values 0 18) (fun tail => stripKnown (tail) u231)
  have u2948 : truth profile.values (Atom.bad 0 16 18) = false :=
    forceHead (sat_bad_pool profile.values 0 16 18) (fun tail => stripKnown (tail) u232)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) u3)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) u33)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_right profile.values 0 16 34) (fun tail => stripKnown (tail) u35)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) u396) u397)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (sat_bad_pool profile.values 0 0 50) (fun tail => stripKnown (tail) u398)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (sat_cut_left profile.values 0 1 10) (fun tail => stripKnown (tail) u2)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (sat_cut_left profile.values 0 2 9) (fun tail => stripKnown (tail) u3)
  have u207 : truth profile.values (Atom.cut 0 3 8) = false :=
    forceHead (sat_cut_left profile.values 0 3 8) (fun tail => stripKnown (tail) u4)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (sat_pool profile.values 0 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u207) u208) u209)
  have u2853 : truth profile.values (Atom.bad 0 0 11) = false :=
    forceHead (sat_bad_pool profile.values 0 0 11) (fun tail => stripKnown (tail) u210)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_right profile.values 0 20 32) (fun tail => stripKnown (tail) u33)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 50 58 (by decide)) u179) (fun tail => tail)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    forceHead (sat_bad_own profile.values 2 52 63) (fun tail => stripKnown (tail) u181)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u1416 : truth profile.values (Atom.bad 2 48 52) = false :=
    forceHead (sat_bad_own profile.values 2 48 52) (fun tail => stripKnown (tail) inv177)
  have u1415 : truth profile.values (Atom.bad 2 48 59) = false :=
    forceHead (sat_bad_own profile.values 2 48 59) (fun tail => stripKnown (tail) inv177)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 11 (by decide)) inv74) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 13 (by decide)) inv74) (fun tail => tail)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = false :=
    forceHead (sat_bad_own profile.values 1 11 63) (fun tail => stripKnown (tail) u76)
  have u2720 : truth profile.values (Atom.bad 1 11 15) = false :=
    forceHead (sat_bad_own profile.values 1 11 15) (fun tail => stripKnown (tail) u76)
  have u2721 : truth profile.values (Atom.bad 1 11 59) = false :=
    forceHead (sat_bad_own profile.values 1 11 59) (fun tail => stripKnown (tail) u76)
  have u110 : truth profile.values (Atom.value 1 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 13 45 (by decide)) u78) (fun tail => tail)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = false :=
    forceHead (sat_bad_own profile.values 1 13 63) (fun tail => stripKnown (tail) u78)
  have u2854 : truth profile.values (Atom.bad 0 0 52) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 697) u2853) (fun tail => stripKnown (stripKnown (tail) u2695) u1547)
  have u2516 : truth profile.values (Atom.bad 1 45 47) = false :=
    forceHead (sat_bad_own profile.values 1 45 47) (fun tail => stripKnown (tail) u110)
  have u2517 : truth profile.values (Atom.bad 1 45 61) = false :=
    forceHead (sat_bad_own profile.values 1 45 61) (fun tail => stripKnown (tail) u110)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 691) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2961) u2495) u2098)
  have u410 : truth profile.values (Atom.pool 0 52) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 52) u2854) (fun tail => tail)
  have u216 : truth profile.values (Atom.pool 0 13) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 13) u2960) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (step8074 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u216) u410) u2517) u2516) u2080) u1112) u2948) u407) u215) inv1111) u2166)
  have u2718 : truth profile.values (Atom.bad 0 4 15) = false :=
    forceHead (sat_bad_own profile.values 0 4 15) (fun tail => stripKnown (tail) u5)
  have u2719 : truth profile.values (Atom.bad 0 4 52) = false :=
    forceHead (sat_bad_own profile.values 0 4 52) (fun tail => stripKnown (tail) u5)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 679) u2718) u2719) u2720) u2721) u1416) u1415

theorem step8076 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), false), ((Atom.value 0 35), true), ((Atom.bad 2 0 49), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), false)) (List.Mem.head _) h)
  have inv36 : truth profile.values (Atom.value 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (sat_cut_left profile.values 0 1 10) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (sat_cut_left profile.values 0 2 9) (fun tail => stripKnown (tail) u3)
  have u207 : truth profile.values (Atom.cut 0 3 8) = false :=
    forceHead (sat_cut_left profile.values 0 3 8) (fun tail => stripKnown (tail) u4)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (sat_pool profile.values 0 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u207) u208) u209)
  have u2853 : truth profile.values (Atom.bad 0 0 11) = false :=
    forceHead (sat_bad_pool profile.values 0 0 11) (fun tail => stripKnown (tail) u210)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_right profile.values 0 20 32) (fun tail => stripKnown (tail) u33)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    forceHead (sat_bad_own profile.values 2 52 63) (fun tail => stripKnown (tail) u181)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 11 (by decide)) inv75) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 14 (by decide)) inv75) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (stripKnown (step7527 profile) inv75) u178) (fun tail => tail)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = false :=
    forceHead (sat_bad_own profile.values 1 11 63) (fun tail => stripKnown (tail) u76)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = false :=
    forceHead (sat_bad_own profile.values 1 14 63) (fun tail => stripKnown (tail) u79)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u2854 : truth profile.values (Atom.bad 0 0 52) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 697) u2853) (fun tail => stripKnown (stripKnown (tail) u2695) u1547)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = true :=
    forceHead (stripKnown (stripKnown (step7881 profile) inv1809) u1808) (fun tail => tail)
  have u410 : truth profile.values (Atom.pool 0 52) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 52) u2854) (fun tail => tail)
  have u50 : truth profile.values (Atom.value 0 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 49 63) u1807) (fun tail => tail)
  have u408 : truth profile.values (Atom.cut 0 16 36) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 52) u410) u407) (fun tail => stripKnown (tail) u409)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u17 : truth profile.values (Atom.value 0 16) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 16 36) u408) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 16 17 (by decide)) u17) u18

theorem step8077 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), false), ((Atom.bad 2 0 49), true)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), false)) (List.Mem.head _) h)
  have inv1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 49), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u98 : truth profile.values (Atom.value 1 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 32 33 (by decide)) inv97) (fun tail => tail)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = true :=
    forceHead (stripKnown (step7344 profile) inv97) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 33 49 (by decide)) u98) (fun tail => tail)
  have u228 : truth profile.values (Atom.pool 0 15) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 15) u2801) (fun tail => tail)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = false :=
    forceHead (sat_bad_own profile.values 1 49 63) (fun tail => stripKnown (tail) u114)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = true :=
    forceHead (stripKnown (stripKnown (step7912 profile) inv1809) u2385) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 14 63) u2384) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) u15)
  exact stripKnown (stripKnown (stripKnown (step7343 profile) u15) u13) u228

theorem step8078 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), true), ((Atom.value 2 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), true)) (List.Mem.head _) h)
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1110 : truth profile.values (Atom.pool 2 49) = false :=
    forceHead (step8070 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (sat_bad_pool profile.values 2 0 49) (fun tail => stripKnown (tail) u1110)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8077 profile) (fun tail => stripKnown (tail) u1809)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) u97)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (sat_bad_pool profile.values 1 0 48) (fun tail => stripKnown (tail) u748)
  have u1111 : truth profile.values (Atom.cut 2 18 32) = false :=
    forceHead (sat_cut_right profile.values 2 18 32) (fun tail => stripKnown (tail) inv161)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 51 (by decide)) u178) (fun tail => tail)
  have u3210 : truth profile.values (Atom.bad 2 51 59) = false :=
    forceHead (sat_bad_own profile.values 2 51 59) (fun tail => stripKnown (tail) u180)
  have u3209 : truth profile.values (Atom.bad 2 51 55) = false :=
    forceHead (sat_bad_own profile.values 2 51 55) (fun tail => stripKnown (tail) u180)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u1583 : truth profile.values (Atom.bad 2 52 60) = false :=
    forceHead (sat_bad_own profile.values 2 52 60) (fun tail => stripKnown (tail) u181)
  have u1582 : truth profile.values (Atom.bad 2 52 55) = false :=
    forceHead (sat_bad_own profile.values 2 52 55) (fun tail => stripKnown (tail) u181)
  have u1295 : truth profile.values (Atom.bad 2 48 63) = false :=
    forceHead (sat_bad_own profile.values 2 48 63) (fun tail => stripKnown (tail) inv177)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7532 profile) inv36) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u207 : truth profile.values (Atom.cut 0 3 8) = false :=
    forceHead (sat_cut_left profile.values 0 3 8) (fun tail => stripKnown (tail) u4)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = false :=
    forceHead (sat_bad_pool profile.values 0 0 51) (fun tail => stripKnown (tail) u406)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (sat_cut_left profile.values 0 1 10) (fun tail => stripKnown (tail) u2)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (sat_cut_left profile.values 0 2 9) (fun tail => stripKnown (tail) u3)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (sat_pool profile.values 0 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u207) u208) u209)
  have u2836 : truth profile.values (Atom.bad 0 8 11) = false :=
    forceHead (sat_bad_pool profile.values 0 8 11) (fun tail => stripKnown (tail) u210)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (step8075 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv36) u1111) inv177)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_right profile.values 1 6 9) (fun tail => stripKnown (tail) u74)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step8076 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv36) u1809) inv177)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) u75)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step8073 profile) u74) u75) u97) (fun tail => stripKnown (stripKnown (tail) inv36) inv177)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_right profile.values 1 3 8) (fun tail => stripKnown (tail) u73)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_right profile.values 1 4 8) (fun tail => stripKnown (tail) u73)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = false :=
    forceHead (sat_bad_own profile.values 1 12 63) (fun tail => stripKnown (tail) u77)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (step7773 profile) (fun tail => stripKnown (tail) u565)
  have u570 : truth profile.values (Atom.pool 1 12) = false :=
    forceHead (sat_pool profile.values 1 12) (fun tail => stripKnown (tail) u569)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 692) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2863) u1418) u3192)
  have u2725 : truth profile.values (Atom.bad 1 3 11) = false :=
    forceHead (sat_bad_pool profile.values 1 3 11) (fun tail => stripKnown (tail) u568)
  have u1466 : truth profile.values (Atom.bad 1 4 12) = false :=
    forceHead (sat_bad_pool profile.values 1 4 12) (fun tail => stripKnown (tail) u570)
  have u212 : truth profile.values (Atom.pool 0 12) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 12) u2864) (fun tail => tail)
  have u211 : truth profile.values (Atom.cut 0 4 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 12) u212) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 4 8) u211) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 4 8) u211) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) u5) (fun tail => tail)
  have u2828 : truth profile.values (Atom.bad 0 8 59) = false :=
    forceHead (sat_bad_own profile.values 0 8 59) (fun tail => stripKnown (tail) u9)
  have u2829 : truth profile.values (Atom.bad 0 8 12) = false :=
    forceHead (sat_bad_own profile.values 0 8 12) (fun tail => stripKnown (tail) u9)
  have u2837 : truth profile.values (Atom.bad 0 8 60) = false :=
    forceHead (sat_bad_own profile.values 0 8 60) (fun tail => stripKnown (tail) u9)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) u6) (fun tail => tail)
  have u1465 : truth profile.values (Atom.bad 1 4 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 665) u2829) u2828) u1466) (fun tail => stripKnown (stripKnown (tail) u3210) u3209)
  have u2724 : truth profile.values (Atom.bad 1 3 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 670) u2836) u2837) u2725) (fun tail => stripKnown (stripKnown (tail) u1583) u1582)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 4 55) u1465) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 3 55) u2724) (fun tail => tail)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = false :=
    forceHead (sat_bad_own profile.values 0 15 63) (fun tail => stripKnown (tail) u16)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_left profile.values 1 3 12) (fun tail => stripKnown (tail) u68)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 648) u1277) (fun tail => stripKnown (stripKnown (tail) u1294) u1295)
  have u586 : truth profile.values (Atom.pool 1 15) = false :=
    forceHead (step7776 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u582) u581) u579) u580) u583)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 15) u1293) u586

theorem step8079 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 1), false), ((Atom.value 2 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.head _) h)
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 33 (by decide)) inv130) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (step8066 profile) inv130) u162) inv161) inv177

theorem step8080 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 12), false), ((Atom.cut 2 1 34), true), ((Atom.bad 0 35 63), true), ((Atom.bad 2 0 49), true), ((Atom.cut 2 3 32), true), ((Atom.bad 2 51 63), true)] := by
  classical
  by_contra hfalse
  have inv77 : truth profile.values (Atom.value 1 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 12), false)) (List.Mem.head _) h)
  have inv1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 51 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8077 profile) (fun tail => stripKnown (tail) inv1809)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_right profile.values 1 17 32) (fun tail => stripKnown (tail) u97)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 12 14 (by decide)) inv77) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 12 28 (by decide)) inv77) (fun tail => tail)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = false :=
    forceHead (sat_bad_own profile.values 1 12 63) (fun tail => stripKnown (tail) inv77)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = false :=
    forceHead (sat_bad_own profile.values 1 14 63) (fun tail => stripKnown (tail) u79)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = true :=
    forceHead (stripKnown (stripKnown (step7881 profile) inv1809) u1808) (fun tail => tail)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (step7855 profile) (fun tail => stripKnown (stripKnown (tail) u1432) inv1431)
  have u50 : truth profile.values (Atom.value 0 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 49 63) u1807) (fun tail => tail)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 2 35) u1032) inv1029) (fun tail => stripKnown (tail) inv1031)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7328 profile) u50) (fun tail => stripKnown (tail) u34)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (stripKnown (step7544 profile) u1030) u749) (fun tail => tail)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = false :=
    forceHead (sat_bad_pool profile.values 0 0 51) (fun tail => stripKnown (tail) u406)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) u5)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 692) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2863) u1418) inv3192)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 12) u2864) u212

theorem step8081 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 30 63), true), ((Atom.bad 0 0 30), true), ((Atom.bad 2 33 63), true), ((Atom.bad 2 0 30), true), ((Atom.bad 2 0 33), true)] := by
  classical
  by_contra hfalse
  have inv1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 30 63), true)) (List.Mem.head _) h)
  have inv3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 30), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 30), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 608) inv3031) (fun tail => stripKnown (stripKnown (tail) inv1822) inv3036)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv1822) inv1823) inv1824)
  have u310 : truth profile.values (Atom.pool 0 33) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 33) u3030) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u309 : truth profile.values (Atom.cut 0 1 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 33) u310) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 1 32) u309) u33

theorem step8082 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 33), false), ((Atom.value 2 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.head _) h)
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (step8078 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u1110 : truth profile.values (Atom.pool 2 49) = false :=
    forceHead (step8070 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (sat_bad_pool profile.values 2 0 49) (fun tail => stripKnown (tail) u1110)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8077 profile) (fun tail => stripKnown (tail) u1809)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step7787 profile) (fun tail => stripKnown (tail) u671)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 51 (by decide)) u178) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) inv161)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (step8079 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (step8080 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1031) u1431) u1809) u1029) u3192)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_left profile.values 1 12 16) (fun tail => stripKnown (tail) u77)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7518 profile) u77) (fun tail => stripKnown (tail) u631)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) u1607) (fun tail => tail)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 28 63) u1608) (fun tail => tail)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_right profile.values 2 2 28) (fun tail => stripKnown (tail) u157)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (stripKnown (step8069 profile) u36) (fun tail => tail)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_right profile.values 2 14 16) (fun tail => stripKnown (tail) u145)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_right profile.values 2 10 20) (fun tail => stripKnown (tail) u149)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_right profile.values 2 6 24) (fun tail => stripKnown (tail) u153)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (step7819 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1003) u1005) u1001) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u695 : truth profile.values (Atom.cut 1 9 32) = false :=
    forceHead (sat_cut_right profile.values 1 9 32) (fun tail => stripKnown (tail) u97)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u696 : truth profile.values (Atom.cut 1 8 33) = false :=
    forceHead (sat_cut_left profile.values 1 8 33) (fun tail => stripKnown (tail) u73)
  have u698 : truth profile.values (Atom.pool 1 41) = false :=
    forceHead (step7791 profile) (fun tail => stripKnown (stripKnown (tail) u695) u696)
  have u2331 : truth profile.values (Atom.bad 1 8 41) = false :=
    forceHead (sat_bad_pool profile.values 1 8 41) (fun tail => stripKnown (tail) u698)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (sat_cut_right profile.values 1 5 32) (fun tail => stripKnown (tail) u97)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) u69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2263 : truth profile.values (Atom.bad 1 4 37) = false :=
    forceHead (sat_bad_pool profile.values 1 4 37) (fun tail => stripKnown (tail) u680)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) u73)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_left profile.values 1 4 9) (fun tail => stripKnown (tail) u69)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (stripKnown (step7774 profile) u572) (fun tail => stripKnown (tail) u571)
  have u2235 : truth profile.values (Atom.bad 1 12 13) = false :=
    forceHead (sat_bad_pool profile.values 1 12 13) (fun tail => stripKnown (tail) u574)
  have u2199 : truth profile.values (Atom.bad 1 4 13) = false :=
    forceHead (sat_bad_pool profile.values 1 4 13) (fun tail => stripKnown (tail) u574)
  have u2131 : truth profile.values (Atom.bad 1 8 13) = false :=
    forceHead (sat_bad_pool profile.values 1 8 13) (fun tail => stripKnown (tail) u574)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u658 : truth profile.values (Atom.cut 1 8 23) = false :=
    forceHead (sat_cut_left profile.values 1 8 23) (fun tail => stripKnown (tail) u73)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) u69)
  have u782 : truth profile.values (Atom.cut 1 4 50) = false :=
    forceHead (sat_cut_left profile.values 1 4 50) (fun tail => stripKnown (tail) u69)
  have u662 : truth profile.values (Atom.cut 1 4 27) = false :=
    forceHead (sat_cut_left profile.values 1 4 27) (fun tail => stripKnown (tail) u69)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_left profile.values 1 12 48) (fun tail => stripKnown (tail) u77)
  have u654 : truth profile.values (Atom.cut 1 12 19) = false :=
    forceHead (sat_cut_left profile.values 1 12 19) (fun tail => stripKnown (tail) u77)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_right profile.values 1 3 12) (fun tail => stripKnown (tail) u77)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (sat_cut_right profile.values 2 9 32) (fun tail => stripKnown (tail) inv161)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) u130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u3052 : truth profile.values (Atom.bad 2 33 41) = false :=
    forceHead (sat_bad_pool profile.values 2 33 41) (fun tail => stripKnown (tail) u1056)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_right profile.values 2 5 32) (fun tail => stripKnown (tail) inv161)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u3084 : truth profile.values (Atom.bad 2 33 37) = false :=
    forceHead (sat_bad_pool profile.values 2 33 37) (fun tail => stripKnown (tail) u1038)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) u97)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (sat_bad_pool profile.values 1 0 48) (fun tail => stripKnown (tail) u748)
  have u1284 : truth profile.values (Atom.bad 1 16 48) = false :=
    forceHead (sat_bad_pool profile.values 1 16 48) (fun tail => stripKnown (tail) u748)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (sat_cut_right profile.values 1 28 32) (fun tail => stripKnown (tail) u97)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (sat_cut_right profile.values 1 26 32) (fun tail => stripKnown (tail) u97)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_right profile.values 2 1 32) (fun tail => stripKnown (tail) inv161)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 52 60 (by decide)) u181) (fun tail => tail)
  have u1615 : truth profile.values (Atom.bad 2 60 63) = false :=
    forceHead (sat_bad_own profile.values 2 60 63) (fun tail => stripKnown (tail) u189)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u2238 : truth profile.values (Atom.bad 2 50 62) = false :=
    forceHead (sat_bad_own profile.values 2 50 62) (fun tail => stripKnown (tail) u179)
  have u2237 : truth profile.values (Atom.bad 2 50 51) = false :=
    forceHead (sat_bad_own profile.values 2 50 51) (fun tail => stripKnown (tail) u179)
  have u2202 : truth profile.values (Atom.bad 2 50 54) = false :=
    forceHead (sat_bad_own profile.values 2 50 54) (fun tail => stripKnown (tail) u179)
  have u2201 : truth profile.values (Atom.bad 2 50 59) = false :=
    forceHead (sat_bad_own profile.values 2 50 59) (fun tail => stripKnown (tail) u179)
  have u2134 : truth profile.values (Atom.bad 2 50 58) = false :=
    forceHead (sat_bad_own profile.values 2 50 58) (fun tail => stripKnown (tail) u179)
  have u2133 : truth profile.values (Atom.bad 2 50 55) = false :=
    forceHead (sat_bad_own profile.values 2 50 55) (fun tail => stripKnown (tail) u179)
  have u1295 : truth profile.values (Atom.bad 2 48 63) = false :=
    forceHead (sat_bad_own profile.values 2 48 63) (fun tail => stripKnown (tail) inv177)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) inv162) (fun tail => tail)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) inv162)
  have u3051 : truth profile.values (Atom.bad 2 33 55) = false :=
    forceHead (sat_bad_own profile.values 2 33 55) (fun tail => stripKnown (tail) inv162)
  have u3083 : truth profile.values (Atom.bad 2 33 59) = false :=
    forceHead (sat_bad_own profile.values 2 33 59) (fun tail => stripKnown (tail) inv162)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 494) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1607) u1606) u3182)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (stripKnown (step7286 profile) u29) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_right profile.values 0 1 12) (fun tail => stripKnown (tail) u13)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_left profile.values 0 12 35) (fun tail => stripKnown (tail) u13)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u2435 : truth profile.values (Atom.bad 0 22 30) = false :=
    forceHead (sat_bad_pool profile.values 0 22 30) (fun tail => stripKnown (tail) u292)
  have u2563 : truth profile.values (Atom.bad 0 26 30) = false :=
    forceHead (sat_bad_pool profile.values 0 26 30) (fun tail => stripKnown (tail) u292)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (sat_bad_pool profile.values 0 0 30) (fun tail => stripKnown (tail) u292)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) u5)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_right profile.values 0 5 8) (fun tail => stripKnown (tail) u9)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (sat_cut_left profile.values 0 8 39) (fun tail => stripKnown (tail) u9)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_left profile.values 0 16 32) (fun tail => stripKnown (tail) u17)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  have u1732 : truth profile.values (Atom.bad 0 5 13) = false :=
    forceHead (sat_bad_pool profile.values 0 5 13) (fun tail => stripKnown (tail) u216)
  have u1931 : truth profile.values (Atom.bad 0 9 13) = false :=
    forceHead (sat_bad_pool profile.values 0 9 13) (fun tail => stripKnown (tail) u216)
  have u2039 : truth profile.values (Atom.bad 0 1 13) = false :=
    forceHead (sat_bad_pool profile.values 0 1 13) (fun tail => stripKnown (tail) u216)
  have u2799 : truth profile.values (Atom.bad 0 32 48) = false :=
    forceHead (sat_bad_pool profile.values 0 32 48) (fun tail => stripKnown (tail) u390)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = true :=
    forceHead (step8081 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u3031) u3036) u1824) u1823)
  have u95 : truth profile.values (Atom.value 1 30) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 30 63) u1822) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 14 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 22 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 26 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 28 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (step7246 profile) u95) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u652 : truth profile.values (Atom.cut 1 14 17) = false :=
    forceHead (sat_cut_left profile.values 1 14 17) (fun tail => stripKnown (tail) u79)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u657 : truth profile.values (Atom.cut 1 9 22) = false :=
    forceHead (sat_cut_right profile.values 1 9 22) (fun tail => stripKnown (tail) u87)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u661 : truth profile.values (Atom.cut 1 5 26) = false :=
    forceHead (sat_cut_right profile.values 1 5 26) (fun tail => stripKnown (tail) u91)
  have u650 : truth profile.values (Atom.pool 1 30) = false :=
    forceHead (step8008 profile) (fun tail => stripKnown (tail) u91)
  have u663 : truth profile.values (Atom.cut 1 3 28) = false :=
    forceHead (sat_cut_right profile.values 1 3 28) (fun tail => stripKnown (tail) u93)
  have u2236 : truth profile.values (Atom.bad 1 12 62) = false :=
    forceHead (sat_bad_pool profile.values 1 12 62) (fun tail => stripKnown (tail) u876)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_left profile.values 1 6 9) (fun tail => stripKnown (tail) u71)
  have u660 : truth profile.values (Atom.cut 1 6 25) = false :=
    forceHead (sat_cut_left profile.values 1 6 25) (fun tail => stripKnown (tail) u71)
  have u781 : truth profile.values (Atom.cut 1 6 48) = false :=
    forceHead (sat_cut_left profile.values 1 6 48) (fun tail => stripKnown (tail) u71)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) u75)
  have u656 : truth profile.values (Atom.cut 1 10 21) = false :=
    forceHead (sat_cut_left profile.values 1 10 21) (fun tail => stripKnown (tail) u75)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_left profile.values 1 10 48) (fun tail => stripKnown (tail) u75)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u653 : truth profile.values (Atom.cut 1 13 18) = false :=
    forceHead (sat_cut_right profile.values 1 13 18) (fun tail => stripKnown (tail) u83)
  have u779 : truth profile.values (Atom.cut 1 18 36) = false :=
    forceHead (sat_cut_left profile.values 1 18 36) (fun tail => stripKnown (tail) u83)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_left profile.values 1 18 40) (fun tail => stripKnown (tail) u83)
  have u655 : truth profile.values (Atom.cut 1 11 20) = false :=
    forceHead (sat_cut_right profile.values 1 11 20) (fun tail => stripKnown (tail) u85)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_left profile.values 1 20 34) (fun tail => stripKnown (tail) u85)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_left profile.values 1 20 40) (fun tail => stripKnown (tail) u85)
  have u659 : truth profile.values (Atom.cut 1 7 24) = false :=
    forceHead (sat_cut_right profile.values 1 7 24) (fun tail => stripKnown (tail) u89)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_left profile.values 1 24 34) (fun tail => stripKnown (tail) u89)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u2264 : truth profile.values (Atom.bad 1 4 30) = false :=
    forceHead (sat_bad_pool profile.values 1 4 30) (fun tail => stripKnown (tail) u650)
  have u2332 : truth profile.values (Atom.bad 1 8 30) = false :=
    forceHead (sat_bad_pool profile.values 1 8 30) (fun tail => stripKnown (tail) u650)
  have u2366 : truth profile.values (Atom.bad 1 0 30) = false :=
    forceHead (sat_bad_pool profile.values 1 0 30) (fun tail => stripKnown (tail) u650)
  have u2038 : truth profile.values (Atom.bad 0 1 51) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 690) u2039) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2235) u2236) u2237) u2238)
  have u586 : truth profile.values (Atom.pool 1 15) = false :=
    forceHead (step7776 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u582) u581) u579) u580) u583)
  have u651 : truth profile.values (Atom.cut 1 15 16) = false :=
    forceHead (sat_cut_right profile.values 1 15 16) (fun tail => stripKnown (tail) u81)
  have u780 : truth profile.values (Atom.cut 1 16 38) = false :=
    forceHead (sat_cut_left profile.values 1 16 38) (fun tail => stripKnown (tail) u81)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u2562 : truth profile.values (Atom.bad 0 26 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 497) u2563) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2264) u2263) u3083) u3084)
  have u2434 : truth profile.values (Atom.bad 0 22 55) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 515) u2435) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2332) u2331) u3051) u3052)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = true :=
    forceHead (stripKnown (step7970 profile) u2366) (fun tail => stripKnown (tail) u3036)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 1 51) u2038) (fun tail => tail)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = false :=
    forceHead (sat_bad_pool profile.values 1 0 15) (fun tail => stripKnown (tail) u586)
  have u666 : truth profile.values (Atom.pool 1 31) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7786 profile) u659) u660) u657) u651) u654) u656) u652) u653) u658) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u655) u663) u662) u661)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7801 profile) u779) u781) u782) u778) u777) (fun tail => stripKnown (tail) u780)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7804 profile) u817) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u818) u814) u813) u815) u816)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 26 59) u2562) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 22 55) u2434) (fun tail => tail)
  have u31 : truth profile.values (Atom.value 0 30) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 30 63) u2376) (fun tail => tail)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 648) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1293) u1294) u1295)
  have u1283 : truth profile.values (Atom.bad 1 16 31) = false :=
    forceHead (sat_bad_pool profile.values 1 16 31) (fun tail => stripKnown (tail) u666)
  have u2200 : truth profile.values (Atom.bad 1 4 54) = false :=
    forceHead (sat_bad_pool profile.values 1 4 54) (fun tail => stripKnown (tail) u784)
  have u2132 : truth profile.values (Atom.bad 1 8 58) = false :=
    forceHead (sat_bad_pool profile.values 1 8 58) (fun tail => stripKnown (tail) u820)
  have u1614 : truth profile.values (Atom.bad 1 0 60) = false :=
    forceHead (sat_bad_pool profile.values 1 0 60) (fun tail => stripKnown (tail) u844)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 26 (by decide)) (fun tail => stripKnown (tail) u27)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 22 (by decide)) (fun tail => stripKnown (tail) u23)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 14 30 (by decide)) (fun tail => stripKnown (tail) u31)
  have u16 : truth profile.values (Atom.value 0 15) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 15 63) u1277) (fun tail => tail)
  have u2798 : truth profile.values (Atom.bad 0 32 47) = true :=
    forceHead (stripKnown (step8003 profile) u1283) (fun tail => stripKnown (stripKnown (tail) u1284) u2799)
  have u1930 : truth profile.values (Atom.bad 0 9 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 663) u1931) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2199) u2200) u2201) u2202)
  have u1731 : truth profile.values (Atom.bad 0 5 55) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 681) u1732) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2131) u2132) u2133) u2134)
  have u1435 : truth profile.values (Atom.bad 0 3 63) = true :=
    forceHead (step7871 profile) (fun tail => stripKnown (stripKnown (tail) u1614) u1615)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 10 (by decide)) (fun tail => stripKnown (tail) u11)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (sat_cut_left profile.values 0 10 37) (fun tail => stripKnown (tail) u11)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) u7)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_left profile.values 0 14 33) (fun tail => stripKnown (tail) u15)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 7 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u12 : truth profile.values (Atom.value 0 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 11 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 13 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_left profile.values 0 15 32) (fun tail => stripKnown (tail) u16)
  have u388 : truth profile.values (Atom.pool 0 47) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 32 47) u2798) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 9 59) u1930) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 5 55) u1731) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 3 63) u1435) (fun tail => tail)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (sat_cut_left profile.values 0 2 45) (fun tail => stripKnown (tail) u3)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_left profile.values 0 7 40) (fun tail => stripKnown (tail) u8)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_left profile.values 0 11 36) (fun tail => stripKnown (tail) u12)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_left profile.values 0 13 34) (fun tail => stripKnown (tail) u14)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_left profile.values 0 9 38) (fun tail => stripKnown (tail) u10)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 47) u388) u373) u374) u375) u376) u377) u378) u379) u380) u381) u382) u383) u384) u385) u386) u387

theorem step8083 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 30), true), ((Atom.value 2 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv95 : truth profile.values (Atom.value 1 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 30), true)) (List.Mem.head _) h)
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 52 60 (by decide)) u181) (fun tail => tail)
  have u1615 : truth profile.values (Atom.bad 2 60 63) = false :=
    forceHead (sat_bad_own profile.values 2 60 63) (fun tail => stripKnown (tail) u189)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 51 (by decide)) u178) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) inv161)
  have u1110 : truth profile.values (Atom.pool 2 49) = false :=
    forceHead (step8070 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (sat_bad_pool profile.values 2 0 49) (fun tail => stripKnown (tail) u1110)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (step8078 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (step8079 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (step8080 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1031) u1431) u1809) u1029) u3192)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) u69)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (step8082 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_right profile.values 2 2 33) (fun tail => stripKnown (tail) u162)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = true :=
    forceHead (stripKnown (step7855 profile) u1433) (fun tail => stripKnown (tail) u1431)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 28 63) u1432) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8077 profile) (fun tail => stripKnown (tail) u1809)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (sat_cut_right profile.values 1 28 32) (fun tail => stripKnown (tail) u97)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_left profile.values 1 20 40) (fun tail => stripKnown (tail) u85)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_left profile.values 1 12 48) (fun tail => stripKnown (tail) u77)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 20 (by decide)) (fun tail => stripKnown (tail) u85)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u1614 : truth profile.values (Atom.bad 1 0 60) = false :=
    forceHead (sat_bad_pool profile.values 1 0 60) (fun tail => stripKnown (tail) u844)
  have u1435 : truth profile.values (Atom.bad 0 3 63) = true :=
    forceHead (step7871 profile) (fun tail => stripKnown (stripKnown (tail) u1614) u1615)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 3 63) u1435) (fun tail => tail)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2654 : truth profile.values (Atom.bad 0 34 35) = false :=
    forceHead (sat_bad_pool profile.values 0 34 35) (fun tail => stripKnown (tail) u316)
  have u3046 : truth profile.values (Atom.bad 2 49 63) = false :=
    forceHead (sat_bad_own profile.values 2 49 63) (fun tail => stripKnown (tail) u178)
  have u576 : truth profile.values (Atom.cut 1 4 10) = false :=
    forceHead (sat_cut_left profile.values 1 4 10) (fun tail => stripKnown (tail) u69)
  have u575 : truth profile.values (Atom.cut 1 6 8) = false :=
    forceHead (sat_cut_right profile.values 1 6 8) (fun tail => stripKnown (tail) u73)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (stripKnown (step7775 profile) u576) (fun tail => stripKnown (tail) u575)
  have u2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    forceHead (sat_bad_pool profile.values 1 0 14) (fun tail => stripKnown (tail) u578)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_right profile.values 1 17 32) (fun tail => stripKnown (tail) u97)
  have u750 : truth profile.values (Atom.cut 1 16 33) = false :=
    forceHead (sat_cut_left profile.values 1 16 33) (fun tail => stripKnown (tail) u81)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (step7797 profile) (fun tail => stripKnown (stripKnown (tail) u750) u749)
  have u2343 : truth profile.values (Atom.bad 1 0 49) = false :=
    forceHead (sat_bad_pool profile.values 1 0 49) (fun tail => stripKnown (tail) u752)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 650) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2344) u2343) u3046)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 14 63) u2384) (fun tail => tail)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 10 (by decide)) (fun tail => stripKnown (tail) u11)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) u73)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_left profile.values 1 4 9) (fun tail => stripKnown (tail) u69)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (stripKnown (step7774 profile) u572) (fun tail => stripKnown (tail) u571)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 654) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2096) u2097) u2098)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_left profile.values 0 13 16) (fun tail => stripKnown (tail) u14)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_left profile.values 0 5 24) (fun tail => stripKnown (tail) u6)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_left profile.values 0 9 20) (fun tail => stripKnown (tail) u10)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2877 : truth profile.values (Atom.bad 0 28 29) = false :=
    forceHead (sat_bad_pool profile.values 0 28 29) (fun tail => stripKnown (tail) u284)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (stripKnown (stripKnown (step7343 profile) u15) u13) (fun tail => tail)
  have u1846 : truth profile.values (Atom.bad 0 1 15) = false :=
    forceHead (sat_bad_pool profile.values 0 1 15) (fun tail => stripKnown (tail) u228)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_left profile.values 1 4 25) (fun tail => stripKnown (tail) u69)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_left profile.values 1 12 17) (fun tail => stripKnown (tail) u77)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_right profile.values 1 9 20) (fun tail => stripKnown (tail) u85)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (stripKnown (step7784 profile) u639) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u638) u637) u636) u640)
  have u2223 : truth profile.values (Atom.bad 1 28 29) = false :=
    forceHead (sat_bad_pool profile.values 1 28 29) (fun tail => stripKnown (tail) u642)
  have u3103 : truth profile.values (Atom.bad 2 1 35) = false :=
    forceHead (sat_bad_pool profile.values 2 1 35) (fun tail => stripKnown (tail) u1032)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step7787 profile) (fun tail => stripKnown (tail) u671)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_left profile.values 1 12 16) (fun tail => stripKnown (tail) u77)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7518 profile) u77) (fun tail => stripKnown (tail) u631)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) u1607) (fun tail => tail)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 28 63) u1608) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_right profile.values 2 9 20) (fun tail => stripKnown (tail) u149)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (stripKnown (step8069 profile) u36) (fun tail => tail)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_right profile.values 2 13 16) (fun tail => stripKnown (tail) u145)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_right profile.values 2 5 24) (fun tail => stripKnown (tail) u153)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) u995) u999) u993) u997) (fun tail => tail)
  have u3104 : truth profile.values (Atom.bad 2 1 29) = false :=
    forceHead (sat_bad_pool profile.values 2 1 29) (fun tail => stripKnown (tail) u1000)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_right profile.values 1 3 12) (fun tail => stripKnown (tail) u77)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (sat_bad_pool profile.values 1 34 35) (fun tail => stripKnown (tail) u674)
  have u1851 : truth profile.values (Atom.bad 2 48 62) = false :=
    forceHead (sat_bad_own profile.values 2 48 62) (fun tail => stripKnown (tail) inv177)
  have u1850 : truth profile.values (Atom.bad 2 48 49) = false :=
    forceHead (sat_bad_own profile.values 2 48 49) (fun tail => stripKnown (tail) inv177)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 14 30 (by decide)) (fun tail => stripKnown (tail) inv95)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (step7246 profile) inv95) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u1849 : truth profile.values (Atom.bad 1 14 62) = false :=
    forceHead (sat_bad_pool profile.values 1 14 62) (fun tail => stripKnown (tail) u876)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = false :=
    forceHead (sat_bad_pool profile.values 1 34 62) (fun tail => stripKnown (tail) u876)
  have u2224 : truth profile.values (Atom.bad 1 28 62) = false :=
    forceHead (sat_bad_pool profile.values 1 28 62) (fun tail => stripKnown (tail) u876)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_left profile.values 1 6 9) (fun tail => stripKnown (tail) u71)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) u75)
  have u2878 : truth profile.values (Atom.bad 0 28 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 248) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2877) u2059) u2058) u3104) u3103)
  have u2655 : truth profile.values (Atom.bad 0 34 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 119) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2654) u2224) u2223) u3103) u3104)
  have u586 : truth profile.values (Atom.pool 1 15) = false :=
    forceHead (step7776 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u582) u581) u579) u580) u583)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 62) u2878) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 62) u2655) (fun tail => tail)
  have u1848 : truth profile.values (Atom.bad 1 14 15) = false :=
    forceHead (sat_bad_pool profile.values 1 14 15) (fun tail => stripKnown (tail) u586)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u1847 : truth profile.values (Atom.bad 0 1 49) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 687) u1846) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1848) u1849) u1850) u1851)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u394 : truth profile.values (Atom.pool 0 49) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 1 49) u1847) (fun tail => tail)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_left profile.values 0 16 33) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 49) u394) u391) u392) u393

theorem step8084 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.head _) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 52 60 (by decide)) u181) (fun tail => tail)
  have u1615 : truth profile.values (Atom.bad 2 60 63) = false :=
    forceHead (sat_bad_own profile.values 2 60 63) (fun tail => stripKnown (tail) u189)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 51 (by decide)) u178) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u185 : truth profile.values (Atom.value 2 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 56 (by decide)) inv177) (fun tail => tail)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = false :=
    forceHead (sat_bad_own profile.values 2 56 63) (fun tail => stripKnown (tail) u185)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    forceHead (sat_bad_own profile.values 2 52 63) (fun tail => stripKnown (tail) u181)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u3046 : truth profile.values (Atom.bad 2 49 63) = false :=
    forceHead (sat_bad_own profile.values 2 49 63) (fun tail => stripKnown (tail) u178)
  have u1295 : truth profile.values (Atom.bad 2 48 63) = false :=
    forceHead (sat_bad_own profile.values 2 48 63) (fun tail => stripKnown (tail) inv177)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_right profile.values 2 1 32) (fun tail => stripKnown (tail) inv161)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) inv161)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u1110 : truth profile.values (Atom.pool 2 49) = false :=
    forceHead (step8070 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (sat_bad_pool profile.values 2 0 49) (fun tail => stripKnown (tail) u1110)
  have u1838 : truth profile.values (Atom.bad 2 16 49) = false :=
    forceHead (sat_bad_pool profile.values 2 16 49) (fun tail => stripKnown (tail) u1110)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8077 profile) (fun tail => stripKnown (tail) u1809)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) u97)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_right profile.values 1 17 32) (fun tail => stripKnown (tail) u97)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (sat_cut_right profile.values 1 20 32) (fun tail => stripKnown (tail) u97)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (sat_cut_right profile.values 1 24 32) (fun tail => stripKnown (tail) u97)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (sat_cut_right profile.values 1 28 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step7787 profile) (fun tail => stripKnown (tail) u671)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u1284 : truth profile.values (Atom.bad 1 16 48) = false :=
    forceHead (sat_bad_pool profile.values 1 16 48) (fun tail => stripKnown (tail) u748)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (step8078 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (stripKnown (step8069 profile) u36) (fun tail => tail)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_right profile.values 2 14 16) (fun tail => stripKnown (tail) u145)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (step8079 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (step8080 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1031) u1431) u1809) u1029) u3192)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_left profile.values 1 12 16) (fun tail => stripKnown (tail) u77)
  have u644 : truth profile.values (Atom.cut 1 12 18) = false :=
    forceHead (sat_cut_left profile.values 1 12 18) (fun tail => stripKnown (tail) u77)
  have u654 : truth profile.values (Atom.cut 1 12 19) = false :=
    forceHead (sat_cut_left profile.values 1 12 19) (fun tail => stripKnown (tail) u77)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_left profile.values 1 12 48) (fun tail => stripKnown (tail) u77)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7518 profile) u77) (fun tail => stripKnown (tail) u631)
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_right profile.values 1 3 4) (fun tail => stripKnown (tail) u69)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_left profile.values 1 4 9) (fun tail => stripKnown (tail) u69)
  have u576 : truth profile.values (Atom.cut 1 4 10) = false :=
    forceHead (sat_cut_left profile.values 1 4 10) (fun tail => stripKnown (tail) u69)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_left profile.values 1 4 26) (fun tail => stripKnown (tail) u69)
  have u662 : truth profile.values (Atom.cut 1 4 27) = false :=
    forceHead (sat_cut_left profile.values 1 4 27) (fun tail => stripKnown (tail) u69)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_left profile.values 1 4 48) (fun tail => stripKnown (tail) u69)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) u69)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_right profile.values 1 3 8) (fun tail => stripKnown (tail) u73)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) u73)
  have u575 : truth profile.values (Atom.cut 1 6 8) = false :=
    forceHead (sat_cut_right profile.values 1 6 8) (fun tail => stripKnown (tail) u73)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u658 : truth profile.values (Atom.cut 1 8 23) = false :=
    forceHead (sat_cut_left profile.values 1 8 23) (fun tail => stripKnown (tail) u73)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_left profile.values 1 8 48) (fun tail => stripKnown (tail) u73)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (step7772 profile) (fun tail => stripKnown (tail) u557)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (stripKnown (step7774 profile) u572) (fun tail => stripKnown (tail) u571)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (step7773 profile) (fun tail => stripKnown (tail) u565)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (stripKnown (step7775 profile) u576) (fun tail => stripKnown (tail) u575)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) u1607) (fun tail => tail)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    forceHead (sat_bad_pool profile.values 1 0 7) (fun tail => stripKnown (tail) u560)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    forceHead (sat_bad_pool profile.values 1 0 11) (fun tail => stripKnown (tail) u568)
  have u2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    forceHead (sat_bad_pool profile.values 1 0 14) (fun tail => stripKnown (tail) u578)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 28 63) u1608) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_right profile.values 2 2 28) (fun tail => stripKnown (tail) u157)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_right profile.values 2 10 20) (fun tail => stripKnown (tail) u149)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_right profile.values 2 6 24) (fun tail => stripKnown (tail) u153)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (step7819 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1003) u1005) u1001) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u1839 : truth profile.values (Atom.bad 2 16 30) = false :=
    forceHead (sat_bad_pool profile.values 2 16 30) (fun tail => stripKnown (tail) u1008)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (step8082 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_right profile.values 2 2 33) (fun tail => stripKnown (tail) u162)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = true :=
    forceHead (stripKnown (step7855 profile) u1433) (fun tail => stripKnown (tail) u1431)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 28 63) u1432) (fun tail => tail)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u663 : truth profile.values (Atom.cut 1 3 28) = false :=
    forceHead (sat_cut_right profile.values 1 3 28) (fun tail => stripKnown (tail) u93)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 20 (by decide)) (fun tail => stripKnown (tail) u85)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_right profile.values 1 10 20) (fun tail => stripKnown (tail) u85)
  have u655 : truth profile.values (Atom.cut 1 11 20) = false :=
    forceHead (sat_cut_right profile.values 1 11 20) (fun tail => stripKnown (tail) u85)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_left profile.values 1 20 40) (fun tail => stripKnown (tail) u85)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_right profile.values 1 6 24) (fun tail => stripKnown (tail) u89)
  have u659 : truth profile.values (Atom.cut 1 7 24) = false :=
    forceHead (sat_cut_right profile.values 1 7 24) (fun tail => stripKnown (tail) u89)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_right profile.values 1 14 16) (fun tail => stripKnown (tail) u81)
  have u651 : truth profile.values (Atom.cut 1 15 16) = false :=
    forceHead (sat_cut_right profile.values 1 15 16) (fun tail => stripKnown (tail) u81)
  have u750 : truth profile.values (Atom.cut 1 16 33) = false :=
    forceHead (sat_cut_left profile.values 1 16 33) (fun tail => stripKnown (tail) u81)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) u81)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) u81)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u650 : truth profile.values (Atom.pool 1 30) = false :=
    forceHead (step7785 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u647) u648) u646) u645) u644) u643)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (step7797 profile) (fun tail => stripKnown (stripKnown (tail) u750) u749)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u765) u766) u767)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u1837 : truth profile.values (Atom.bad 1 14 30) = false :=
    forceHead (sat_bad_pool profile.values 1 14 30) (fun tail => stripKnown (tail) u650)
  have u2343 : truth profile.values (Atom.bad 1 0 49) = false :=
    forceHead (sat_bad_pool profile.values 1 0 49) (fun tail => stripKnown (tail) u752)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u1546 : truth profile.values (Atom.bad 1 0 52) = false :=
    forceHead (sat_bad_pool profile.values 1 0 52) (fun tail => stripKnown (tail) u768)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = false :=
    forceHead (sat_bad_pool profile.values 1 0 56) (fun tail => stripKnown (tail) u804)
  have u1614 : truth profile.values (Atom.bad 1 0 60) = false :=
    forceHead (sat_bad_pool profile.values 1 0 60) (fun tail => stripKnown (tail) u844)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 650) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2344) u2343) u3046)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 654) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2096) u2097) u2098)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 666) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1545) u1546) u1547)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 702) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1369) u1370) u1371)
  have u1435 : truth profile.values (Atom.bad 0 3 63) = true :=
    forceHead (step7871 profile) (fun tail => stripKnown (stripKnown (tail) u1614) u1615)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 14 63) u2384) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 11 63) u1389) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 7 63) u1313) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 3 63) u1435) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_left profile.values 0 14 33) (fun tail => stripKnown (tail) u15)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (stripKnown (stripKnown (step7343 profile) u15) u13) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_left profile.values 0 13 34) (fun tail => stripKnown (tail) u14)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_left profile.values 0 11 36) (fun tail => stripKnown (tail) u12)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_left profile.values 0 7 40) (fun tail => stripKnown (tail) u8)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) u7)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 10 (by decide)) (fun tail => stripKnown (tail) u11)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (sat_cut_left profile.values 0 10 37) (fun tail => stripKnown (tail) u11)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_left profile.values 0 12 35) (fun tail => stripKnown (tail) u13)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_left profile.values 0 9 38) (fun tail => stripKnown (tail) u10)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (sat_cut_left profile.values 0 2 45) (fun tail => stripKnown (tail) u3)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) u5)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (sat_cut_left profile.values 0 8 39) (fun tail => stripKnown (tail) u9)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step8083 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv177)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) u1824)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) u34)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) u33)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_right profile.values 0 16 32) (fun tail => stripKnown (tail) u33)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u388 : truth profile.values (Atom.pool 0 47) = false :=
    forceHead (sat_pool profile.values 0 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u373) u374) u375) u376) u377) u378) u379) u380) u381) u382) u383) u384) u385) u386) u387)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u1834 : truth profile.values (Atom.bad 0 33 47) = false :=
    forceHead (sat_bad_pool profile.values 0 33 47) (fun tail => stripKnown (tail) u388)
  have u2798 : truth profile.values (Atom.bad 0 32 47) = false :=
    forceHead (sat_bad_pool profile.values 0 32 47) (fun tail => stripKnown (tail) u388)
  have u2799 : truth profile.values (Atom.bad 0 32 48) = false :=
    forceHead (sat_bad_pool profile.values 0 32 48) (fun tail => stripKnown (tail) u390)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (sat_bad_pool profile.values 0 0 48) (fun tail => stripKnown (tail) u390)
  have u1835 : truth profile.values (Atom.bad 0 33 49) = false :=
    forceHead (sat_bad_pool profile.values 0 33 49) (fun tail => stripKnown (tail) u394)
  have u1836 : truth profile.values (Atom.bad 1 14 47) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 201) u1834) u1835) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1837) u1838) u1839)
  have u1283 : truth profile.values (Atom.bad 1 16 31) = true :=
    forceHead (step8003 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2798) u1284) u2799)
  have u2787 : truth profile.values (Atom.bad 1 15 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 688) u2801) u2802) (fun tail => stripKnown (tail) u1295)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 47) u1836) (fun tail => tail)
  have u666 : truth profile.values (Atom.pool 1 31) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 16 31) u1283) (fun tail => tail)
  have u80 : truth profile.values (Atom.value 1 15) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 15 63) u2787) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u652 : truth profile.values (Atom.cut 1 14 17) = false :=
    forceHead (sat_cut_left profile.values 1 14 17) (fun tail => stripKnown (tail) u79)
  have u72 : truth profile.values (Atom.value 1 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 7 15 (by decide)) (fun tail => stripKnown (tail) u80)
  have u76 : truth profile.values (Atom.value 1 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 11 15 (by decide)) (fun tail => stripKnown (tail) u80)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 13 15 (by decide)) (fun tail => stripKnown (tail) u80)
  have u660 : truth profile.values (Atom.cut 1 6 25) = false :=
    forceHead (sat_cut_left profile.values 1 6 25) (fun tail => stripKnown (tail) u71)
  have u656 : truth profile.values (Atom.cut 1 10 21) = false :=
    forceHead (sat_cut_left profile.values 1 10 21) (fun tail => stripKnown (tail) u75)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 7 (by decide)) (fun tail => stripKnown (tail) u72)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u653 : truth profile.values (Atom.cut 1 13 18) = false :=
    forceHead (sat_cut_left profile.values 1 13 18) (fun tail => stripKnown (tail) u78)
  have u661 : truth profile.values (Atom.cut 1 5 26) = false :=
    forceHead (sat_cut_left profile.values 1 5 26) (fun tail => stripKnown (tail) u70)
  have u657 : truth profile.values (Atom.cut 1 9 22) = false :=
    forceHead (sat_cut_left profile.values 1 9 22) (fun tail => stripKnown (tail) u74)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7786 profile) u659) u660) u657) u651) u654) u656) u652) u653) u658) u666) u655) u663) u662) u661

theorem step8085 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 14), true), ((Atom.pool 0 31), false), ((Atom.value 2 32), false)] := by
  classical
  by_contra hfalse
  have inv79 : truth profile.values (Atom.value 1 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 14), true)) (List.Mem.head _) h)
  have inv308 : truth profile.values (Atom.pool 0 31) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 31), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 34 (by decide)) inv161) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 34 38 (by decide)) u163) (fun tail => tail)
  have u175 : truth profile.values (Atom.value 2 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 46 (by decide)) u167) (fun tail => tail)
  have u2352 : truth profile.values (Atom.bad 2 46 63) = false :=
    forceHead (sat_bad_own profile.values 2 46 63) (fun tail => stripKnown (tail) u175)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) inv161) (fun tail => tail)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) u162)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) inv79)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 14 (by decide)) (fun tail => stripKnown (tail) inv79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) inv79)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_left profile.values 1 14 16) (fun tail => stripKnown (tail) inv79)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (sat_cut_left profile.values 1 14 32) (fun tail => stripKnown (tail) inv79)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_left profile.values 1 6 24) (fun tail => stripKnown (tail) u71)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_left profile.values 1 10 20) (fun tail => stripKnown (tail) u75)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_left profile.values 1 10 36) (fun tail => stripKnown (tail) u75)
  have u644 : truth profile.values (Atom.cut 1 12 18) = false :=
    forceHead (sat_cut_left profile.values 1 12 18) (fun tail => stripKnown (tail) u77)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_left profile.values 1 12 34) (fun tail => stripKnown (tail) u77)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_left profile.values 1 4 26) (fun tail => stripKnown (tail) u69)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_left profile.values 1 8 38) (fun tail => stripKnown (tail) u73)
  have u650 : truth profile.values (Atom.pool 1 30) = false :=
    forceHead (step7785 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u647) u648) u646) u645) u644) u643)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (stripKnown (step7795 profile) u727) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u728) u724) u723) u726) u725)
  have u2366 : truth profile.values (Atom.bad 1 0 30) = false :=
    forceHead (sat_bad_pool profile.values 1 0 30) (fun tail => stripKnown (tail) u650)
  have u2351 : truth profile.values (Atom.bad 1 0 46) = false :=
    forceHead (sat_bad_pool profile.values 1 0 46) (fun tail => stripKnown (tail) u730)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = true :=
    forceHead (stripKnown (step7970 profile) u2366) (fun tail => stripKnown (tail) u3036)
  have u1811 : truth profile.values (Atom.bad 0 17 63) = true :=
    forceHead (stripKnown (stripKnown (step7907 profile) u2352) u2351) (fun tail => tail)
  have u31 : truth profile.values (Atom.value 0 30) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 30 63) u2376) (fun tail => tail)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 17 63) u1811) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 14 30 (by decide)) (fun tail => stripKnown (tail) u31)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 22 30 (by decide)) (fun tail => stripKnown (tail) u31)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 26 30 (by decide)) (fun tail => stripKnown (tail) u31)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 28 30 (by decide)) (fun tail => stripKnown (tail) u31)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_right profile.values 0 1 30) (fun tail => stripKnown (tail) u31)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 17 (by decide)) (fun tail => stripKnown (tail) u18)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_right profile.values 0 14 17) (fun tail => stripKnown (tail) u18)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 18 22 (by decide)) (fun tail => stripKnown (tail) u23)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 22 (by decide)) (fun tail => stripKnown (tail) u23)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_right profile.values 0 9 22) (fun tail => stripKnown (tail) u23)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 26 (by decide)) (fun tail => stripKnown (tail) u27)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (sat_cut_right profile.values 0 5 26) (fun tail => stripKnown (tail) u27)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_right profile.values 0 3 28) (fun tail => stripKnown (tail) u29)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (sat_cut_right profile.values 0 15 16) (fun tail => stripKnown (tail) u17)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_left profile.values 0 6 25) (fun tail => stripKnown (tail) u7)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 10 (by decide)) (fun tail => stripKnown (tail) u11)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (sat_cut_left profile.values 0 10 21) (fun tail => stripKnown (tail) u11)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (sat_cut_right profile.values 0 13 18) (fun tail => stripKnown (tail) u19)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_right profile.values 0 11 20) (fun tail => stripKnown (tail) u21)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (sat_cut_right profile.values 0 7 24) (fun tail => stripKnown (tail) u25)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (sat_cut_left profile.values 0 2 29) (fun tail => stripKnown (tail) u3)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (sat_cut_left profile.values 0 8 23) (fun tail => stripKnown (tail) u9)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 31) inv308) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307

theorem step8086 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 14), true), ((Atom.value 0 12), true), ((Atom.cut 0 2 28), true), ((Atom.cut 0 8 22), true), ((Atom.cut 0 4 26), true), ((Atom.value 1 30), false), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv15 : truth profile.values (Atom.value 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 14), true)) (List.Mem.head _) h)
  have inv13 : truth profile.values (Atom.value 0 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 12), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv291 : truth profile.values (Atom.cut 0 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv288 : truth profile.values (Atom.cut 0 8 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv290 : truth profile.values (Atom.cut 0 4 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv95 : truth profile.values (Atom.value 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 30), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u286 : truth profile.values (Atom.cut 0 12 18) = false :=
    forceHead (sat_cut_left profile.values 0 12 18) (fun tail => stripKnown (tail) inv13)
  have u161 : truth profile.values (Atom.value 2 32) = true :=
    forceHead (step8084 profile) (fun tail => stripKnown (tail) inv177)
  have u1273 : truth profile.values (Atom.bad 2 32 63) = false :=
    forceHead (sat_bad_own profile.values 2 32 63) (fun tail => stripKnown (tail) u161)
  have u96 : truth profile.values (Atom.value 1 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 30 31 (by decide)) inv95) (fun tail => tail)
  have u2795 : truth profile.values (Atom.bad 1 31 63) = false :=
    forceHead (sat_bad_own profile.values 1 31 63) (fun tail => stripKnown (tail) u96)
  have u2797 : truth profile.values (Atom.bad 0 0 31) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 607) (fun tail => stripKnown (stripKnown (tail) u2795) u1273)
  have u308 : truth profile.values (Atom.pool 0 31) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 31) u2797) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (step8085 profile) (fun tail => stripKnown (stripKnown (tail) u308) u161)
  have u1849 : truth profile.values (Atom.bad 1 14 62) = false :=
    forceHead (sat_bad_own profile.values 1 14 62) (fun tail => stripKnown (tail) u79)
  have u1848 : truth profile.values (Atom.bad 1 14 15) = false :=
    forceHead (sat_bad_own profile.values 1 14 15) (fun tail => stripKnown (tail) u79)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) inv95)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) u161) (fun tail => tail)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) u162)
  have u1851 : truth profile.values (Atom.bad 2 48 62) = false :=
    forceHead (sat_bad_own profile.values 2 48 62) (fun tail => stripKnown (tail) inv177)
  have u1850 : truth profile.values (Atom.bad 2 48 49) = false :=
    forceHead (sat_bad_own profile.values 2 48 49) (fun tail => stripKnown (tail) inv177)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u285 : truth profile.values (Atom.cut 0 14 16) = false :=
    forceHead (sat_cut_left profile.values 0 14 16) (fun tail => stripKnown (tail) inv15)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (stripKnown (stripKnown (step7343 profile) inv15) inv13) (fun tail => tail)
  have u289 : truth profile.values (Atom.cut 0 6 24) = false :=
    forceHead (sat_cut_left profile.values 0 6 24) (fun tail => stripKnown (tail) u7)
  have u287 : truth profile.values (Atom.cut 0 10 20) = false :=
    forceHead (sat_cut_left profile.values 0 10 20) (fun tail => stripKnown (tail) u11)
  have u1846 : truth profile.values (Atom.bad 0 1 15) = false :=
    forceHead (sat_bad_pool profile.values 0 1 15) (fun tail => stripKnown (tail) u228)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (sat_pool profile.values 0 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u285) u286) u287) inv288) u289) inv290) inv291)
  have u1847 : truth profile.values (Atom.bad 0 1 49) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 687) u1846) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1848) u1849) u1850) u1851)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (sat_bad_pool profile.values 0 0 30) (fun tail => stripKnown (tail) u292)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 1 49) u1847) (fun tail => tail)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 608) u3031) (fun tail => stripKnown (stripKnown (tail) u1822) u3036)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) u2)
  have u310 : truth profile.values (Atom.pool 0 33) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 33) u3030) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 0 33) u310) u309

theorem step8087 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 5), false), ((Atom.value 1 26), false), ((Atom.value 2 32), false)] := by
  classical
  by_contra hfalse
  have inv6 : truth profile.values (Atom.value 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 5), false)) (List.Mem.head _) h)
  have inv91 : truth profile.values (Atom.value 1 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 26), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1686 : truth profile.values (Atom.bad 1 26 58) = false :=
    forceHead (sat_bad_own profile.values 1 26 58) (fun tail => stripKnown (tail) inv91)
  have u1685 : truth profile.values (Atom.bad 1 26 31) = false :=
    forceHead (sat_bad_own profile.values 1 26 31) (fun tail => stripKnown (tail) inv91)
  have u1688 : truth profile.values (Atom.bad 2 32 58) = false :=
    forceHead (sat_bad_own profile.values 2 32 58) (fun tail => stripKnown (tail) inv161)
  have u1687 : truth profile.values (Atom.bad 2 32 37) = false :=
    forceHead (sat_bad_own profile.values 2 32 37) (fun tail => stripKnown (tail) inv161)
  have u1683 : truth profile.values (Atom.bad 0 5 31) = false :=
    forceHead (sat_bad_own profile.values 0 5 31) (fun tail => stripKnown (tail) inv6)
  have u1684 : truth profile.values (Atom.bad 0 5 37) = false :=
    forceHead (sat_bad_own profile.values 0 5 37) (fun tail => stripKnown (tail) inv6)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 597) u1683) u1684) u1685) u1686) u1687) u1688

theorem step8088 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), true), ((Atom.pool 1 49), false), ((Atom.bad 0 15 47), true), ((Atom.bad 0 15 31), true), ((Atom.value 2 32), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), true)) (List.Mem.head _) h)
  have inv752 : truth profile.values (Atom.pool 1 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 49), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1282 : truth profile.values (Atom.bad 0 15 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 15 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1281 : truth profile.values (Atom.bad 0 15 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 15 31), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1286 : truth profile.values (Atom.bad 2 32 48) = false :=
    forceHead (sat_bad_own profile.values 2 32 48) (fun tail => stripKnown (tail) inv161)
  have u1285 : truth profile.values (Atom.bad 2 32 47) = false :=
    forceHead (sat_bad_own profile.values 2 32 47) (fun tail => stripKnown (tail) inv161)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) inv97)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_right profile.values 1 17 32) (fun tail => stripKnown (tail) inv97)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u750 : truth profile.values (Atom.cut 1 16 33) = true :=
    forceHead (stripKnown (step7797 profile) inv752) (fun tail => stripKnown (tail) u749)
  have u1284 : truth profile.values (Atom.bad 1 16 48) = false :=
    forceHead (sat_bad_pool profile.values 1 16 48) (fun tail => stripKnown (tail) u748)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 16 33) u750) (fun tail => tail)
  have u1283 : truth profile.values (Atom.bad 1 16 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 567) inv1281) inv1282) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1284) u1285) u1286)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 16 31) u1283) u81

theorem step8089 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 14), false), ((Atom.cut 0 2 24), true), ((Atom.cut 0 8 18), true), ((Atom.cut 0 4 33), true), ((Atom.bad 1 0 14), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv15 : truth profile.values (Atom.value 0 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 14), false)) (List.Mem.head _) h)
  have inv263 : truth profile.values (Atom.cut 0 2 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv262 : truth profile.values (Atom.cut 0 8 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv320 : truth profile.values (Atom.cut 0 4 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u161 : truth profile.values (Atom.value 2 32) = true :=
    forceHead (step8084 profile) (fun tail => stripKnown (tail) inv177)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) u161) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 37 (by decide)) u162) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    forceHead (sat_bad_own profile.values 2 37 63) (fun tail => stripKnown (tail) u166)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) u162)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u3046 : truth profile.values (Atom.bad 2 49 63) = false :=
    forceHead (sat_bad_own profile.values 2 49 63) (fun tail => stripKnown (tail) u178)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 14 15 (by decide)) inv15) (fun tail => tail)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 14 30 (by decide)) inv15) (fun tail => tail)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    forceHead (sat_bad_own profile.values 0 14 63) (fun tail => stripKnown (tail) inv15)
  have u1281 : truth profile.values (Atom.bad 0 15 31) = false :=
    forceHead (sat_bad_own profile.values 0 15 31) (fun tail => stripKnown (tail) u16)
  have u1282 : truth profile.values (Atom.bad 0 15 47) = false :=
    forceHead (sat_bad_own profile.values 0 15 47) (fun tail => stripKnown (tail) u16)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2343 : truth profile.values (Atom.bad 1 0 49) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 650) u2384) inv2344) (fun tail => stripKnown (tail) u3046)
  have u2366 : truth profile.values (Atom.bad 1 0 30) = true :=
    forceHead (step7970 profile) (fun tail => stripKnown (stripKnown (tail) u2376) u3036)
  have u752 : truth profile.values (Atom.pool 1 49) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 49) u2343) (fun tail => tail)
  have u650 : truth profile.values (Atom.pool 1 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 30) u2366) (fun tail => tail)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (step8008 profile) u650) (fun tail => tail)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step8087 profile) (fun tail => stripKnown (stripKnown (tail) u91) u161)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_left profile.values 0 5 32) (fun tail => stripKnown (tail) u6)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) inv320) u321)
  have u2976 : truth profile.values (Atom.bad 0 0 37) = false :=
    forceHead (sat_bad_pool profile.values 0 0 37) (fun tail => stripKnown (tail) u322)
  have u2977 : truth profile.values (Atom.bad 0 0 26) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 617) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2976) u1676) u3136)
  have u264 : truth profile.values (Atom.pool 0 26) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 26) u2977) (fun tail => tail)
  have u261 : truth profile.values (Atom.cut 0 10 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 26) u264) (fun tail => stripKnown (stripKnown (tail) inv262) inv263)
  have u17 : truth profile.values (Atom.value 0 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 10 16) u261) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = true :=
    forceHead (step8088 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u752) u1282) u1281) u161)
  exact stripKnown (stripKnown (step7342 profile) u17) u97

theorem step8090 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), true), ((Atom.value 0 8), true), ((Atom.value 0 4), true), ((Atom.bad 1 0 14), true), ((Atom.value 1 30), false), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), true)) (List.Mem.head _) h)
  have inv9 : truth profile.values (Atom.value 0 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 8), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv95 : truth profile.values (Atom.value 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 30), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u288 : truth profile.values (Atom.cut 0 8 22) = false :=
    forceHead (sat_cut_left profile.values 0 8 22) (fun tail => stripKnown (tail) inv9)
  have u262 : truth profile.values (Atom.cut 0 8 18) = false :=
    forceHead (sat_cut_left profile.values 0 8 18) (fun tail => stripKnown (tail) inv9)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_left profile.values 0 4 33) (fun tail => stripKnown (tail) inv5)
  have u290 : truth profile.values (Atom.cut 0 4 26) = false :=
    forceHead (sat_cut_left profile.values 0 4 26) (fun tail => stripKnown (tail) inv5)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) inv3)
  have u291 : truth profile.values (Atom.cut 0 2 28) = false :=
    forceHead (sat_cut_left profile.values 0 2 28) (fun tail => stripKnown (tail) inv3)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (step8089 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u263) u262) u320) inv2344) inv177)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) u15)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step8086 profile) u15) u13) u291) u288) u290) inv95) inv177

theorem step8091 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), false), ((Atom.value 2 32), false)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), false)) (List.Mem.head _) h)
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 34 (by decide)) inv161) (fun tail => tail)
  have u2076 : truth profile.values (Atom.bad 2 34 63) = false :=
    forceHead (sat_bad_own profile.values 2 34 63) (fun tail => stripKnown (tail) u163)
  have u1628 : truth profile.values (Atom.bad 2 32 34) = false :=
    forceHead (sat_bad_own profile.values 2 32 34) (fun tail => stripKnown (tail) inv161)
  have u1627 : truth profile.values (Atom.bad 2 32 61) = false :=
    forceHead (sat_bad_own profile.values 2 32 61) (fun tail => stripKnown (tail) inv161)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) inv161) (fun tail => tail)
  have u2506 : truth profile.values (Atom.bad 0 2 31) = false :=
    forceHead (sat_bad_own profile.values 0 2 31) (fun tail => stripKnown (tail) inv3)
  have u2507 : truth profile.values (Atom.bad 0 2 34) = false :=
    forceHead (sat_bad_own profile.values 0 2 34) (fun tail => stripKnown (tail) inv3)
  have u2658 : truth profile.values (Atom.bad 0 2 35) = false :=
    forceHead (sat_bad_own profile.values 0 2 35) (fun tail => stripKnown (tail) inv3)
  have u94 : truth profile.values (Atom.value 1 29) = true :=
    forceHead (step7757 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2658) u2076) u162)
  have u2508 : truth profile.values (Atom.bad 1 29 31) = false :=
    forceHead (sat_bad_own profile.values 1 29 31) (fun tail => stripKnown (tail) u94)
  have u2509 : truth profile.values (Atom.bad 1 29 61) = false :=
    forceHead (sat_bad_own profile.values 1 29 61) (fun tail => stripKnown (tail) u94)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 604) u2506) u2507) u2508) u2509) u1628) u1627

theorem step8092 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 8), false), ((Atom.bad 1 0 38), true), ((Atom.value 1 8), true), ((Atom.value 2 32), false)] := by
  classical
  by_contra hfalse
  have inv9 : truth profile.values (Atom.value 0 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 8), false)) (List.Mem.head _) h)
  have inv2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 38), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u613 : truth profile.values (Atom.cut 1 8 16) = false :=
    forceHead (sat_cut_left profile.values 1 8 16) (fun tail => stripKnown (tail) inv73)
  have u614 : truth profile.values (Atom.pool 1 24) = false :=
    forceHead (sat_pool profile.values 1 24) (fun tail => stripKnown (tail) u613)
  have u1351 : truth profile.values (Atom.bad 1 16 24) = false :=
    forceHead (sat_bad_pool profile.values 1 16 24) (fun tail => stripKnown (tail) u614)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) inv73)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) inv161) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) u162) (fun tail => tail)
  have u168 : truth profile.values (Atom.value 2 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 35 39 (by decide)) u164) (fun tail => tail)
  have u3234 : truth profile.values (Atom.bad 2 39 55) = false :=
    forceHead (sat_bad_own profile.values 2 39 55) (fun tail => stripKnown (tail) u168)
  have u3233 : truth profile.values (Atom.bad 2 39 47) = false :=
    forceHead (sat_bad_own profile.values 2 39 47) (fun tail => stripKnown (tail) u168)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 34 (by decide)) inv161) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 34 38 (by decide)) u163) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u10 : truth profile.values (Atom.value 0 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 9 (by decide)) inv9) (fun tail => tail)
  have u2778 : truth profile.values (Atom.bad 0 8 47) = false :=
    forceHead (sat_bad_own profile.values 0 8 47) (fun tail => stripKnown (tail) inv9)
  have u2779 : truth profile.values (Atom.bad 0 8 24) = false :=
    forceHead (sat_bad_own profile.values 0 8 24) (fun tail => stripKnown (tail) inv9)
  have u26 : truth profile.values (Atom.value 0 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 25 (by decide)) u10) (fun tail => tail)
  have u1350 : truth profile.values (Atom.bad 1 16 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 593) u2779) u2778) u1351) (fun tail => stripKnown (stripKnown (tail) u3233) u3234)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = false :=
    forceHead (sat_bad_own profile.values 0 25 63) (fun tail => stripKnown (tail) u26)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 55) u1350) (fun tail => tail)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 510) u1765) (fun tail => stripKnown (stripKnown (tail) inv2283) u2284)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u618 : truth profile.values (Atom.pool 1 25) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 25) u2282) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7781 profile) u618) u615) u616

theorem step8093 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 6), true), ((Atom.value 1 10), true), ((Atom.value 1 30), false), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv71 : truth profile.values (Atom.value 1 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 6), true)) (List.Mem.head _) h)
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv95 : truth profile.values (Atom.value 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 30), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (stripKnown (step7549 profile) inv75) (fun tail => tail)
  have u2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    forceHead (sat_bad_pool profile.values 1 0 14) (fun tail => stripKnown (tail) u578)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) inv75)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_left profile.values 1 10 48) (fun tail => stripKnown (tail) inv75)
  have u161 : truth profile.values (Atom.value 2 32) = true :=
    forceHead (step8084 profile) (fun tail => stripKnown (tail) inv177)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8091 profile) (fun tail => stripKnown (tail) u161)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) u161) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) u162) (fun tail => tail)
  have u172 : truth profile.values (Atom.value 2 43) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 35 43 (by decide)) u164) (fun tail => tail)
  have u3220 : truth profile.values (Atom.bad 2 43 59) = false :=
    forceHead (sat_bad_own profile.values 2 43 59) (fun tail => stripKnown (tail) u172)
  have u3219 : truth profile.values (Atom.bad 2 43 47) = false :=
    forceHead (sat_bad_own profile.values 2 43 47) (fun tail => stripKnown (tail) u172)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 50 58 (by decide)) u179) (fun tail => tail)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) inv71)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_left profile.values 1 6 32) (fun tail => stripKnown (tail) inv71)
  have u595 : truth profile.values (Atom.cut 1 4 16) = false :=
    forceHead (sat_cut_left profile.values 1 4 16) (fun tail => stripKnown (tail) u69)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u596 : truth profile.values (Atom.pool 1 20) = false :=
    forceHead (sat_pool profile.values 1 20) (fun tail => stripKnown (tail) u595)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u1527 : truth profile.values (Atom.bad 1 16 20) = false :=
    forceHead (sat_bad_pool profile.values 1 16 20) (fun tail => stripKnown (tail) u596)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8092 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2283) u73) u161)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (stripKnown (stripKnown (step8090 profile) u3) u9) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2344) inv95) inv177)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) u5) (fun tail => tail)
  have u2714 : truth profile.values (Atom.bad 0 4 47) = false :=
    forceHead (sat_bad_own profile.values 0 4 47) (fun tail => stripKnown (tail) u5)
  have u2715 : truth profile.values (Atom.bad 0 4 20) = false :=
    forceHead (sat_bad_own profile.values 0 4 20) (fun tail => stripKnown (tail) u5)
  have u1679 : truth profile.values (Atom.bad 0 5 63) = false :=
    forceHead (sat_bad_own profile.values 0 5 63) (fun tail => stripKnown (tail) u6)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (stripKnown (step8087 profile) u6) (fun tail => stripKnown (tail) u161)
  have u1526 : truth profile.values (Atom.bad 1 16 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 629) u2715) u2714) u1527) (fun tail => stripKnown (stripKnown (tail) u3219) u3220)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = true :=
    forceHead (step7897 profile) (fun tail => stripKnown (stripKnown (tail) u1679) u2166)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (sat_cut_left profile.values 1 26 32) (fun tail => stripKnown (tail) u91)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 59) u1526) (fun tail => tail)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 58) u2165) (fun tail => tail)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_left profile.values 1 18 40) (fun tail => stripKnown (tail) u83)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_left profile.values 1 24 34) (fun tail => stripKnown (tail) u89)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7804 profile) u817) u820) u818) u814) u813) u815) u816

theorem step8094 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 5), false), ((Atom.value 1 10), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv6 : truth profile.values (Atom.value 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 5), false)) (List.Mem.head _) h)
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) inv75)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_left profile.values 1 10 48) (fun tail => stripKnown (tail) inv75)
  have u161 : truth profile.values (Atom.value 2 32) = true :=
    forceHead (step8084 profile) (fun tail => stripKnown (tail) inv177)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 50 58 (by decide)) u179) (fun tail => tail)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u1679 : truth profile.values (Atom.bad 0 5 63) = false :=
    forceHead (sat_bad_own profile.values 0 5 63) (fun tail => stripKnown (tail) inv6)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (stripKnown (step8087 profile) inv6) (fun tail => stripKnown (tail) u161)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = true :=
    forceHead (step7897 profile) (fun tail => stripKnown (stripKnown (tail) u1679) u2166)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (sat_cut_left profile.values 1 26 32) (fun tail => stripKnown (tail) u91)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 58) u2165) (fun tail => tail)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_left profile.values 1 18 40) (fun tail => stripKnown (tail) u83)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_left profile.values 1 24 34) (fun tail => stripKnown (tail) u89)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7804 profile) u817) u820) u818) u814) u813) u815) u816

theorem step8095 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), true), ((Atom.value 1 30), false), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.head _) h)
  have inv95 : truth profile.values (Atom.value 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 30), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u161 : truth profile.values (Atom.value 2 32) = true :=
    forceHead (step8084 profile) (fun tail => stripKnown (tail) inv177)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8091 profile) (fun tail => stripKnown (tail) u161)
  have u1307 : truth profile.values (Atom.bad 2 32 55) = false :=
    forceHead (sat_bad_own profile.values 2 32 55) (fun tail => stripKnown (tail) u161)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (stripKnown (step7549 profile) inv75) (fun tail => tail)
  have u2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    forceHead (sat_bad_pool profile.values 1 0 14) (fun tail => stripKnown (tail) u578)
  have u71 : truth profile.values (Atom.value 1 6) = true :=
    forceHead (step8093 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv75) inv95) inv177)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 7 (by decide)) u71) (fun tail => tail)
  have u88 : truth profile.values (Atom.value 1 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 7 23 (by decide)) u72) (fun tail => tail)
  have u2772 : truth profile.values (Atom.bad 1 23 31) = false :=
    forceHead (sat_bad_own profile.values 1 23 31) (fun tail => stripKnown (tail) u88)
  have u2773 : truth profile.values (Atom.bad 1 23 55) = false :=
    forceHead (sat_bad_own profile.values 1 23 55) (fun tail => stripKnown (tail) u88)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step8094 profile) (fun tail => stripKnown (stripKnown (tail) inv75) inv177)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (step8090 profile) u3) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u5) u2344) inv95) inv177)
  have u2770 : truth profile.values (Atom.bad 0 8 31) = false :=
    forceHead (sat_bad_own profile.values 0 8 31) (fun tail => stripKnown (tail) u9)
  have u2771 : truth profile.values (Atom.bad 0 8 40) = false :=
    forceHead (sat_bad_own profile.values 0 8 40) (fun tail => stripKnown (tail) u9)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7946 profile) u1307) u2770) u2772) u2771) u2773

theorem step8096 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), false), ((Atom.bad 2 0 37), true), ((Atom.bad 0 26 63), true), ((Atom.value 0 3), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), false)) (List.Mem.head _) h)
  have inv1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 37), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 26 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) inv4) (fun tail => tail)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (stripKnown (step8069 profile) u36) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_right profile.values 2 10 16) (fun tail => stripKnown (tail) u145)
  have u98 : truth profile.values (Atom.value 1 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 32 33 (by decide)) inv97) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 32 36 (by decide)) inv97) (fun tail => tail)
  have u102 : truth profile.values (Atom.value 1 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 33 37 (by decide)) u98) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (stripKnown (step7490 profile) u101) inv4) (fun tail => tail)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = false :=
    forceHead (sat_bad_own profile.values 1 37 63) (fun tail => stripKnown (tail) u102)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_right profile.values 2 2 24) (fun tail => stripKnown (tail) u153)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) inv2468) u2469) (fun tail => stripKnown (tail) inv1677)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 26) u1678) u980

theorem step8097 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), false), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), false)) (List.Mem.head _) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u161 : truth profile.values (Atom.value 2 32) = true :=
    forceHead (step8084 profile) (fun tail => stripKnown (tail) inv177)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8091 profile) (fun tail => stripKnown (tail) u161)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) u3)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (sat_cut_left profile.values 0 2 9) (fun tail => stripKnown (tail) u3)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) u161) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 37 (by decide)) u162) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    forceHead (sat_bad_own profile.values 2 37 63) (fun tail => stripKnown (tail) u166)
  have u3042 : truth profile.values (Atom.bad 2 33 49) = false :=
    forceHead (sat_bad_own profile.values 2 33 49) (fun tail => stripKnown (tail) u162)
  have u3041 : truth profile.values (Atom.bad 2 33 47) = false :=
    forceHead (sat_bad_own profile.values 2 33 47) (fun tail => stripKnown (tail) u162)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 49 (by decide)) inv177) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 49 51 (by decide)) u178) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    forceHead (sat_bad_own profile.values 2 52 63) (fun tail => stripKnown (tail) u181)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    forceHead (sat_bad_own profile.values 2 48 56) (fun tail => stripKnown (tail) inv177)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 11 (by decide)) inv75) (fun tail => tail)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 26 (by decide)) inv75) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (stripKnown (step7527 profile) inv75) u178) (fun tail => tail)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = false :=
    forceHead (sat_bad_own profile.values 1 11 63) (fun tail => stripKnown (tail) u76)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (stripKnown (step7372 profile) u161) (fun tail => stripKnown (tail) u76)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step8087 profile) (fun tail => stripKnown (stripKnown (tail) u91) u161)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_left profile.values 0 4 33) (fun tail => stripKnown (tail) u5)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_left profile.values 0 20 32) (fun tail => stripKnown (tail) u21)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_left profile.values 0 5 32) (fun tail => stripKnown (tail) u6)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (sat_cut_right profile.values 0 10 16) (fun tail => stripKnown (tail) u17)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (sat_cut_left profile.values 0 16 36) (fun tail => stripKnown (tail) u17)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (sat_cut_left profile.values 0 1 10) (fun tail => stripKnown (tail) u2)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2854 : truth profile.values (Atom.bad 0 0 52) = false :=
    forceHead (sat_bad_pool profile.values 0 0 52) (fun tail => stripKnown (tail) u410)
  have u2976 : truth profile.values (Atom.bad 0 0 37) = false :=
    forceHead (sat_bad_pool profile.values 0 0 37) (fun tail => stripKnown (tail) u322)
  have u2853 : truth profile.values (Atom.bad 0 0 11) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 697) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2854) u2695) u1547)
  have u2977 : truth profile.values (Atom.bad 0 0 26) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 617) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2976) u1676) u3136)
  have u210 : truth profile.values (Atom.pool 0 11) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 11) u2853) (fun tail => tail)
  have u264 : truth profile.values (Atom.pool 0 26) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 26) u2977) (fun tail => tail)
  have u207 : truth profile.values (Atom.cut 0 3 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 11) u210) (fun tail => stripKnown (stripKnown (tail) u208) u209)
  have u262 : truth profile.values (Atom.cut 0 8 18) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 26) u264) u261) (fun tail => stripKnown (tail) u263)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 3 8) u207) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 3 8) u207) (fun tail => tail)
  have u19 : truth profile.values (Atom.value 0 18) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 8 18) u262) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 9 (by decide)) u9) (fun tail => tail)
  have u11 : truth profile.values (Atom.value 0 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 10 (by decide)) u9) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 12 (by decide)) u9) (fun tail => tail)
  have u2782 : truth profile.values (Atom.bad 0 8 15) = false :=
    forceHead (sat_bad_own profile.values 0 8 15) (fun tail => stripKnown (tail) u9)
  have u2783 : truth profile.values (Atom.bad 0 8 56) = false :=
    forceHead (sat_bad_own profile.values 0 8 56) (fun tail => stripKnown (tail) u9)
  have u27 : truth profile.values (Atom.value 0 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 18 26 (by decide)) u19) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 18 50 (by decide)) u19) (fun tail => tail)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (stripKnown (step8069 profile) u36) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 13 (by decide)) u10) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 10 14 (by decide)) u11) (fun tail => tail)
  have u2676 : truth profile.values (Atom.bad 0 12 63) = false :=
    forceHead (sat_bad_own profile.values 0 12 63) (fun tail => stripKnown (tail) u13)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) u27)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    forceHead (sat_bad_own profile.values 0 50 63) (fun tail => stripKnown (tail) u51)
  have u1281 : truth profile.values (Atom.bad 0 15 31) = false :=
    forceHead (sat_bad_own profile.values 0 15 31) (fun tail => stripKnown (tail) u16)
  have u1282 : truth profile.values (Atom.bad 0 15 47) = false :=
    forceHead (sat_bad_own profile.values 0 15 47) (fun tail => stripKnown (tail) u16)
  have u1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    forceHead (sat_cut_left profile.values 2 16 34) (fun tail => stripKnown (tail) u145)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = false :=
    forceHead (sat_bad_own profile.values 0 13 63) (fun tail => stripKnown (tail) u14)
  have u2394 : truth profile.values (Atom.bad 0 14 47) = false :=
    forceHead (sat_bad_own profile.values 0 14 47) (fun tail => stripKnown (tail) u15)
  have u2395 : truth profile.values (Atom.bad 0 14 30) = false :=
    forceHead (sat_bad_own profile.values 0 14 30) (fun tail => stripKnown (tail) u15)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (step8042 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1112) u2783) u2782) u2494) u1340)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_left profile.values 1 5 8) (fun tail => stripKnown (tail) u70)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_left profile.values 1 4 8) (fun tail => stripKnown (tail) u69)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_left profile.values 1 4 9) (fun tail => stripKnown (tail) u69)
  have u570 : truth profile.values (Atom.pool 1 12) = false :=
    forceHead (sat_pool profile.values 1 12) (fun tail => stripKnown (tail) u569)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (stripKnown (step7774 profile) u572) (fun tail => stripKnown (tail) u571)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = false :=
    forceHead (sat_bad_pool profile.values 1 0 12) (fun tail => stripKnown (tail) u570)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u1584 : truth profile.values (Atom.bad 1 0 51) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 656) u2676) u1585) (fun tail => stripKnown (tail) u3192)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 654) u1633) u2096) (fun tail => stripKnown (tail) u2098)
  have u764 : truth profile.values (Atom.pool 1 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 51) u1584) (fun tail => tail)
  have u756 : truth profile.values (Atom.pool 1 50) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 50) u2097) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7526 profile) (fun tail => stripKnown (tail) u764)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (step7367 profile) (fun tail => stripKnown (stripKnown (tail) u9) u115)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_left profile.values 2 5 32) (fun tail => stripKnown (tail) u134)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8096 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1677) u2468) u4)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (stripKnown (step8088 profile) u97) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1282) u1281) u161)
  have u754 : truth profile.values (Atom.cut 1 16 34) = true :=
    forceHead (stripKnown (stripKnown (step7798 profile) u756) u753) (fun tail => tail)
  have u2353 : truth profile.values (Atom.bad 1 16 49) = false :=
    forceHead (sat_bad_pool profile.values 1 16 49) (fun tail => stripKnown (tail) u752)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 16 34) u754) (fun tail => tail)
  have u2354 : truth profile.values (Atom.bad 1 16 30) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 569) u2395) u2394) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2353) u3041) u3042)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 16 30) u2354) u81

theorem step8098 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = true :=
    forceHead (step8084 profile) (fun tail => stripKnown (tail) inv177)
  have u1832 : truth profile.values (Atom.bad 2 32 33) = false :=
    forceHead (sat_bad_own profile.values 2 32 33) (fun tail => stripKnown (tail) u161)
  have u1833 : truth profile.values (Atom.bad 2 32 62) = false :=
    forceHead (sat_bad_own profile.values 2 32 62) (fun tail => stripKnown (tail) u161)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step8097 profile) (fun tail => stripKnown (tail) inv177)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u656 : truth profile.values (Atom.cut 1 10 21) = false :=
    forceHead (sat_cut_left profile.values 1 10 21) (fun tail => stripKnown (tail) u75)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step8094 profile) (fun tail => stripKnown (stripKnown (tail) u75) inv177)
  have u95 : truth profile.values (Atom.value 1 30) = false :=
    forceHead (stripKnown (step8095 profile) u75) (fun tail => stripKnown (tail) inv177)
  have u658 : truth profile.values (Atom.cut 1 8 23) = false :=
    forceHead (sat_cut_left profile.values 1 8 23) (fun tail => stripKnown (tail) u73)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 14 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 22 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 26 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 28 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (step7246 profile) u95) (fun tail => tail)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) u2)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u652 : truth profile.values (Atom.cut 1 14 17) = false :=
    forceHead (sat_cut_left profile.values 1 14 17) (fun tail => stripKnown (tail) u79)
  have u308 : truth profile.values (Atom.pool 0 31) = false :=
    forceHead (stripKnown (step8085 profile) u79) (fun tail => stripKnown (tail) u161)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u657 : truth profile.values (Atom.cut 1 9 22) = false :=
    forceHead (sat_cut_right profile.values 1 9 22) (fun tail => stripKnown (tail) u87)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u661 : truth profile.values (Atom.cut 1 5 26) = false :=
    forceHead (sat_cut_right profile.values 1 5 26) (fun tail => stripKnown (tail) u91)
  have u663 : truth profile.values (Atom.cut 1 3 28) = false :=
    forceHead (sat_cut_right profile.values 1 3 28) (fun tail => stripKnown (tail) u93)
  have u1831 : truth profile.values (Atom.bad 1 30 62) = false :=
    forceHead (sat_bad_pool profile.values 1 30 62) (fun tail => stripKnown (tail) u876)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u660 : truth profile.values (Atom.cut 1 6 25) = false :=
    forceHead (sat_cut_left profile.values 1 6 25) (fun tail => stripKnown (tail) u71)
  have u654 : truth profile.values (Atom.cut 1 12 19) = false :=
    forceHead (sat_cut_left profile.values 1 12 19) (fun tail => stripKnown (tail) u77)
  have u1828 : truth profile.values (Atom.bad 0 1 31) = false :=
    forceHead (sat_bad_pool profile.values 0 1 31) (fun tail => stripKnown (tail) u308)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u653 : truth profile.values (Atom.cut 1 13 18) = false :=
    forceHead (sat_cut_right profile.values 1 13 18) (fun tail => stripKnown (tail) u83)
  have u655 : truth profile.values (Atom.cut 1 11 20) = false :=
    forceHead (sat_cut_right profile.values 1 11 20) (fun tail => stripKnown (tail) u85)
  have u659 : truth profile.values (Atom.cut 1 7 24) = false :=
    forceHead (sat_cut_right profile.values 1 7 24) (fun tail => stripKnown (tail) u89)
  have u1829 : truth profile.values (Atom.bad 0 1 33) = false :=
    forceHead (sat_bad_pool profile.values 0 1 33) (fun tail => stripKnown (tail) u310)
  have u662 : truth profile.values (Atom.cut 1 4 27) = false :=
    forceHead (sat_cut_left profile.values 1 4 27) (fun tail => stripKnown (tail) u69)
  have u651 : truth profile.values (Atom.cut 1 15 16) = false :=
    forceHead (sat_cut_right profile.values 1 15 16) (fun tail => stripKnown (tail) u81)
  have u1830 : truth profile.values (Atom.bad 1 30 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 606) u1828) u1829) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1831) u1832) u1833)
  have u666 : truth profile.values (Atom.pool 1 31) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7786 profile) u659) u660) u657) u651) u654) u656) u652) u653) u658) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u655) u663) u662) u661)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 30 31) u1830) u666

theorem step8099 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 2 16 48 (by decide)) inv145) u177

end BinaryPMMS
