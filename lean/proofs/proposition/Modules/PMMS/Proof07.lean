import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof03
import PMMS.Proof04
import PMMS.Proof05
import PMMS.Proof06

namespace BinaryPMMS

theorem step7539 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 1), true), ((Atom.value 1 32), true), ((Atom.cut 2 2 33), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.head _) h)
  have inv97 : truth profile.values (Atom.value 1 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u584 : truth profile.values (Atom.cut 1 2 13) = false :=
    forceHead (step7391 profile) (fun tail => tail)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) inv97)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (sat_bad_pool profile.values 1 0 48) (fun tail => stripKnown (tail) u748)
  have u693 : truth profile.values (Atom.cut 1 8 32) = false :=
    forceHead (sat_cut_right profile.values 1 8 32) (fun tail => stripKnown (tail) inv97)
  have u694 : truth profile.values (Atom.pool 1 40) = false :=
    forceHead (sat_pool profile.values 1 40) (fun tail => stripKnown (tail) u693)
  have u1306 : truth profile.values (Atom.bad 1 8 40) = false :=
    forceHead (sat_bad_pool profile.values 1 8 40) (fun tail => stripKnown (tail) u694)
  have u667 : truth profile.values (Atom.cut 1 1 32) = false :=
    forceHead (sat_cut_right profile.values 1 1 32) (fun tail => stripKnown (tail) inv97)
  have u668 : truth profile.values (Atom.pool 1 33) = false :=
    forceHead (sat_pool profile.values 1 33) (fun tail => stripKnown (tail) u667)
  have u2381 : truth profile.values (Atom.bad 1 1 33) = false :=
    forceHead (sat_bad_pool profile.values 1 1 33) (fun tail => stripKnown (tail) u668)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (step7521 profile) (fun tail => stripKnown (stripKnown (tail) inv992) inv141)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 6 (by decide)) u5) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 14 (by decide)) u7) (fun tail => tail)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 14 30 (by decide)) u15) (fun tail => tail)
  have u2379 : truth profile.values (Atom.bad 0 30 62) = false :=
    forceHead (sat_bad_own profile.values 0 30 62) (fun tail => stripKnown (tail) u31)
  have u2378 : truth profile.values (Atom.bad 0 30 31) = false :=
    forceHead (sat_bad_own profile.values 0 30 31) (fun tail => stripKnown (tail) u31)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) u5) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) u6) (fun tail => tail)
  have u24 : truth profile.values (Atom.value 0 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 23 (by decide)) u8) (fun tail => tail)
  have u1304 : truth profile.values (Atom.bad 0 23 55) = false :=
    forceHead (sat_bad_own profile.values 0 23 55) (fun tail => stripKnown (tail) u24)
  have u1303 : truth profile.values (Atom.bad 0 23 31) = false :=
    forceHead (sat_bad_own profile.values 0 23 31) (fun tail => stripKnown (tail) u24)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = false :=
    forceHead (sat_bad_own profile.values 0 15 63) (fun tail => stripKnown (tail) u16)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 20 (by decide)) u5) (fun tail => tail)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) inv130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1832 : truth profile.values (Atom.bad 2 32 33) = false :=
    forceHead (sat_bad_pool profile.values 2 32 33) (fun tail => stripKnown (tail) u1026)
  have u161 : truth profile.values (Atom.value 2 32) = true :=
    forceHead (step7538 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv130) inv97) inv1030) inv992) inv141)
  have u177 : truth profile.values (Atom.value 2 48) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 48 (by decide)) u161) (fun tail => tail)
  have u1307 : truth profile.values (Atom.bad 2 32 55) = false :=
    forceHead (sat_bad_own profile.values 2 32 55) (fun tail => stripKnown (tail) u161)
  have u1308 : truth profile.values (Atom.bad 2 32 40) = false :=
    forceHead (sat_bad_own profile.values 2 32 40) (fun tail => stripKnown (tail) u161)
  have u1833 : truth profile.values (Atom.bad 2 32 62) = false :=
    forceHead (sat_bad_own profile.values 2 32 62) (fun tail => stripKnown (tail) u161)
  have u76 : truth profile.values (Atom.value 1 11) = false :=
    forceHead (stripKnown (stripKnown (step7372 profile) u161) u21) (fun tail => tail)
  have u1295 : truth profile.values (Atom.bad 2 48 63) = false :=
    forceHead (sat_bad_own profile.values 2 48 63) (fun tail => stripKnown (tail) u177)
  have u1305 : truth profile.values (Atom.bad 1 8 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 513) u1303) u1304) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1306) u1307) u1308)
  have u2380 : truth profile.values (Atom.bad 1 1 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 487) u2378) u2379) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2381) u1833) u1832)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_right profile.values 1 4 11) (fun tail => stripKnown (tail) u76)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 648) u1277) (fun tail => stripKnown (stripKnown (tail) u1294) u1295)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 31) u1305) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 1 31) u2380) (fun tail => tail)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_left profile.values 1 3 12) (fun tail => stripKnown (tail) u68)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_right profile.values 1 6 9) (fun tail => stripKnown (tail) u74)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) u75)
  have u586 : truth profile.values (Atom.pool 1 15) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 15) u1293) (fun tail => tail)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u585 : truth profile.values (Atom.cut 1 1 14) = false :=
    forceHead (sat_cut_left profile.values 1 1 14) (fun tail => stripKnown (tail) u66)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 15) u586) u579) u580) u581) u582) u583) u584) u585

theorem step7540 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), true), ((Atom.cut 2 2 33), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), true)) (List.Mem.head _) h)
  have inv1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 33), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) inv992)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (step7521 profile) (fun tail => stripKnown (stripKnown (tail) inv992) inv141)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 20 (by decide)) u5) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 12 (by decide)) u5) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 12 28 (by decide)) u13) (fun tail => tail)
  have u61 : truth profile.values (Atom.value 0 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 60 (by decide)) u29) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (step7534 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2668) u61) u21) u1434)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 6 (by decide)) u5) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 38 (by decide)) u7) (fun tail => tail)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = false :=
    forceHead (sat_bad_own profile.values 0 38 62) (fun tail => stripKnown (tail) u39)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_own profile.values 0 38 39) (fun tail => stripKnown (tail) u39)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) inv97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (step7539 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv97) inv1030) inv992) inv141)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 3 (by decide)) u130) (fun tail => tail)
  have u3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    forceHead (sat_bad_own profile.values 2 1 39) (fun tail => stripKnown (tail) u130)
  have u3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    forceHead (sat_bad_own profile.values 2 1 25) (fun tail => stripKnown (tail) u130)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 35 (by decide)) u132) (fun tail => tail)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 110) u2455) u2454) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2327) u3053) u3054)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 62) u2328) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) u2668) (fun tail => stripKnown (stripKnown (tail) u1606) u3182)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) u634

theorem step7541 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 33), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 33), true)) (List.Mem.head _) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (step7521 profile) (fun tail => stripKnown (stripKnown (tail) inv992) inv141)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 12 (by decide)) u5) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 12 28 (by decide)) u13) (fun tail => tail)
  have u2671 : truth profile.values (Atom.bad 0 28 60) = false :=
    forceHead (sat_bad_own profile.values 0 28 60) (fun tail => stripKnown (tail) u29)
  have u2670 : truth profile.values (Atom.bad 0 28 31) = false :=
    forceHead (sat_bad_own profile.values 0 28 31) (fun tail => stripKnown (tail) u29)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 20 (by decide)) u5) (fun tail => tail)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) inv992)
  have u97 : truth profile.values (Atom.value 1 32) = true :=
    forceHead (step7540 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv1030) inv992) inv141)
  have u98 : truth profile.values (Atom.value 1 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 32 33 (by decide)) u97) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 32 34 (by decide)) u97) (fun tail => tail)
  have u1609 : truth profile.values (Atom.bad 1 32 35) = false :=
    forceHead (sat_bad_own profile.values 1 32 35) (fun tail => stripKnown (tail) u97)
  have u1610 : truth profile.values (Atom.bad 1 32 60) = false :=
    forceHead (sat_bad_own profile.values 1 32 60) (fun tail => stripKnown (tail) u97)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 33 35 (by decide)) u98) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (step7369 profile) (fun tail => stripKnown (stripKnown (tail) u21) u99)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) u2669) u1434) (fun tail => tail)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 35) u1032) (fun tail => stripKnown (stripKnown (tail) inv1030) u1031)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 3 32) u1029) (fun tail => tail)
  have u3180 : truth profile.values (Atom.bad 2 3 31) = false :=
    forceHead (sat_bad_own profile.values 2 3 31) (fun tail => stripKnown (tail) u132)
  have u3181 : truth profile.values (Atom.bad 2 3 35) = false :=
    forceHead (sat_bad_own profile.values 2 3 35) (fun tail => stripKnown (tail) u132)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 251) u2671) u2670) u1610) u1609) u3180) u3181

theorem step7542 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.head _) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u2071 : truth profile.values (Atom.bad 1 32 34) = false :=
    forceHead (step7434 profile) (fun tail => tail)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) inv992)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (step7521 profile) (fun tail => stripKnown (stripKnown (tail) inv992) inv141)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) u5) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 6 (by decide)) u5) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 12 (by decide)) u5) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 20 (by decide)) u5) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 13 (by decide)) u6) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 14 (by decide)) u7) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 12 28 (by decide)) u13) (fun tail => tail)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 13 29 (by decide)) u14) (fun tail => tail)
  have u2398 : truth profile.values (Atom.bad 0 14 15) = false :=
    forceHead (sat_bad_own profile.values 0 14 15) (fun tail => stripKnown (tail) u15)
  have u2399 : truth profile.values (Atom.bad 0 14 62) = false :=
    forceHead (sat_bad_own profile.values 0 14 62) (fun tail => stripKnown (tail) u15)
  have u61 : truth profile.values (Atom.value 0 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 60 (by decide)) u29) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u1623 : truth profile.values (Atom.bad 0 29 31) = false :=
    forceHead (sat_bad_own profile.values 0 29 31) (fun tail => stripKnown (tail) u30)
  have u1624 : truth profile.values (Atom.bad 0 29 61) = false :=
    forceHead (sat_bad_own profile.values 0 29 61) (fun tail => stripKnown (tail) u30)
  have u751 : truth profile.values (Atom.cut 1 1 48) = false :=
    forceHead (step7529 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2668) u61) u2399) u2398) u21) u1434)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = true :=
    forceHead (step7541 profile) (fun tail => stripKnown (stripKnown (tail) inv992) inv141)
  have u131 : truth profile.values (Atom.value 2 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 2 33) u1030) (fun tail => tail)
  have u749 : truth profile.values (Atom.cut 1 17 32) = true :=
    forceHead (stripKnown (step7535 profile) u1030) (fun tail => stripKnown (stripKnown (tail) u751) u5)
  have u2072 : truth profile.values (Atom.bad 2 2 31) = false :=
    forceHead (sat_bad_own profile.values 2 2 31) (fun tail => stripKnown (tail) u131)
  have u2073 : truth profile.values (Atom.bad 2 2 34) = false :=
    forceHead (sat_bad_own profile.values 2 2 34) (fun tail => stripKnown (tail) u131)
  have u97 : truth profile.values (Atom.value 1 32) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 17 32) u749) (fun tail => tail)
  have u2070 : truth profile.values (Atom.bad 1 32 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 249) u1624) u1623) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2071) u2072) u2073)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 32 61) u2070) u97

theorem step7543 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), false), ((Atom.value 0 15), false), ((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), false)) (List.Mem.head _) h)
  have inv16 : truth profile.values (Atom.value 0 15) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 15), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1282 : truth profile.values (Atom.bad 0 15 47) = false :=
    forceHead (sat_bad_own profile.values 0 15 47) (fun tail => stripKnown (tail) inv16)
  have u1281 : truth profile.values (Atom.bad 0 15 31) = false :=
    forceHead (sat_bad_own profile.values 0 15 31) (fun tail => stripKnown (tail) inv16)
  have u1292 : truth profile.values (Atom.bad 2 16 48) = false :=
    forceHead (sat_bad_own profile.values 2 16 48) (fun tail => stripKnown (tail) inv145)
  have u1291 : truth profile.values (Atom.bad 2 16 31) = false :=
    forceHead (sat_bad_own profile.values 2 16 31) (fun tail => stripKnown (tail) inv145)
  have u1289 : truth profile.values (Atom.bad 1 32 47) = false :=
    forceHead (sat_bad_own profile.values 1 32 47) (fun tail => stripKnown (tail) inv97)
  have u1290 : truth profile.values (Atom.bad 1 32 48) = false :=
    forceHead (sat_bad_own profile.values 1 32 48) (fun tail => stripKnown (tail) inv97)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 405) u1282) u1281) u1289) u1290) u1291) u1292

theorem step7544 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 33), false), ((Atom.cut 1 17 32), true), ((Atom.value 0 4), false)] := by
  classical
  by_contra hfalse
  have inv1030 : truth profile.values (Atom.cut 2 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 33), false)) (List.Mem.head _) h)
  have inv749 : truth profile.values (Atom.cut 1 17 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv5 : truth profile.values (Atom.value 0 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2664 : truth profile.values (Atom.bad 1 1 3) = false :=
    forceHead (step7423 profile) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 12 (by decide)) inv5) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 12 28 (by decide)) u13) (fun tail => tail)
  have u61 : truth profile.values (Atom.value 0 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 60 (by decide)) u29) (fun tail => tail)
  have u2874 : truth profile.values (Atom.bad 0 60 62) = false :=
    forceHead (sat_bad_own profile.values 0 60 62) (fun tail => stripKnown (tail) u61)
  have u2873 : truth profile.values (Atom.bad 0 60 61) = false :=
    forceHead (sat_bad_own profile.values 0 60 61) (fun tail => stripKnown (tail) u61)
  have u131 : truth profile.values (Atom.value 2 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 2 33) inv1030) (fun tail => tail)
  have u751 : truth profile.values (Atom.cut 1 1 48) = true :=
    forceHead (stripKnown (stripKnown (step7535 profile) inv1030) inv749) (fun tail => stripKnown (tail) inv5)
  have u2221 : truth profile.values (Atom.bad 2 2 3) = false :=
    forceHead (sat_bad_own profile.values 2 2 3) (fun tail => stripKnown (tail) u131)
  have u2222 : truth profile.values (Atom.bad 2 2 62) = false :=
    forceHead (sat_bad_own profile.values 2 2 62) (fun tail => stripKnown (tail) u131)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 1 48) u751) (fun tail => tail)
  have u2665 : truth profile.values (Atom.bad 1 1 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 7) u2873) u2874) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2664) u2222) u2221)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 1 61) u2665) u66

theorem step7545 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 1), false), ((Atom.value 0 46), false), ((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.head _) h)
  have inv47 : truth profile.values (Atom.value 0 46) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 46), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2391 : truth profile.values (Atom.bad 0 46 62) = false :=
    forceHead (sat_bad_own profile.values 0 46 62) (fun tail => stripKnown (tail) inv47)
  have u2390 : truth profile.values (Atom.bad 0 46 47) = false :=
    forceHead (sat_bad_own profile.values 0 46 47) (fun tail => stripKnown (tail) inv47)
  have u1845 : truth profile.values (Atom.bad 2 16 62) = false :=
    forceHead (sat_bad_own profile.values 2 16 62) (fun tail => stripKnown (tail) inv145)
  have u1844 : truth profile.values (Atom.bad 2 16 17) = false :=
    forceHead (sat_bad_own profile.values 2 16 17) (fun tail => stripKnown (tail) inv145)
  have u2392 : truth profile.values (Atom.bad 1 1 47) = false :=
    forceHead (sat_bad_own profile.values 1 1 47) (fun tail => stripKnown (tail) inv66)
  have u2393 : truth profile.values (Atom.bad 1 1 17) = false :=
    forceHead (sat_bad_own profile.values 1 1 17) (fun tail => stripKnown (tail) inv66)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 163) u2390) u2391) u2392) u2393) u1845) u1844

theorem step7546 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 4), false), ((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv5 : truth profile.values (Atom.value 0 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), false)) (List.Mem.head _) h)
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u621 : truth profile.values (Atom.cut 1 2 24) = false :=
    forceHead (step7396 profile) (fun tail => tail)
  have u147 : truth profile.values (Atom.value 2 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 18 (by decide)) inv145) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 18 26 (by decide)) u147) (fun tail => tail)
  have u2159 : truth profile.values (Atom.bad 2 26 63) = false :=
    forceHead (sat_bad_own profile.values 2 26 63) (fun tail => stripKnown (tail) u155)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 17 (by decide)) inv145) (fun tail => tail)
  have u148 : truth profile.values (Atom.value 2 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 19 (by decide)) u146) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 19 51 (by decide)) u148) (fun tail => tail)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 49 (by decide)) u146) (fun tail => tail)
  have u1839 : truth profile.values (Atom.bad 2 16 30) = false :=
    forceHead (sat_bad_own profile.values 2 16 30) (fun tail => stripKnown (tail) inv145)
  have u1838 : truth profile.values (Atom.bad 2 16 49) = false :=
    forceHead (sat_bad_own profile.values 2 16 49) (fun tail => stripKnown (tail) inv145)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) inv5) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 6 (by decide)) inv5) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step7527 profile) (fun tail => stripKnown (stripKnown (tail) u178) inv5)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (step7525 profile) (fun tail => stripKnown (stripKnown (tail) u180) inv5)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) u6) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 37 (by decide)) u6) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 14 (by decide)) u7) (fun tail => tail)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_left profile.values 1 10 16) (fun tail => stripKnown (tail) u75)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = false :=
    forceHead (sat_bad_own profile.values 0 37 63) (fun tail => stripKnown (tail) u38)
  have u47 : truth profile.values (Atom.value 0 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 14 46 (by decide)) u15) (fun tail => tail)
  have u2394 : truth profile.values (Atom.bad 0 14 47) = false :=
    forceHead (sat_bad_own profile.values 0 14 47) (fun tail => stripKnown (tail) u15)
  have u2395 : truth profile.values (Atom.bad 0 14 30) = false :=
    forceHead (sat_bad_own profile.values 0 14 30) (fun tail => stripKnown (tail) u15)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (sat_pool profile.values 1 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u619) u620) u621)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 222) u1675) (fun tail => stripKnown (stripKnown (tail) u2158) u2159)
  have u680 : truth profile.values (Atom.pool 1 37) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 37) u2157) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7543 profile) (fun tail => stripKnown (stripKnown (tail) u16) inv145)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (sat_cut_right profile.values 1 5 32) (fun tail => stripKnown (tail) u97)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7545 profile) (fun tail => stripKnown (stripKnown (tail) u47) inv145)
  have u679 : truth profile.values (Atom.cut 1 1 36) = false :=
    forceHead (sat_cut_left profile.values 1 1 36) (fun tail => stripKnown (tail) u66)
  have u678 : truth profile.values (Atom.cut 1 4 33) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 1 37) u680) u677) (fun tail => stripKnown (tail) u679)
  have u98 : truth profile.values (Atom.value 1 33) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 4 33) u678) (fun tail => tail)
  have u2396 : truth profile.values (Atom.bad 1 33 47) = false :=
    forceHead (sat_bad_own profile.values 1 33 47) (fun tail => stripKnown (tail) u98)
  have u2397 : truth profile.values (Atom.bad 1 33 49) = false :=
    forceHead (sat_bad_own profile.values 1 33 49) (fun tail => stripKnown (tail) u98)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 406) u2394) u2395) u2396) u2397) u1839) u1838

theorem step7547 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 33), false), ((Atom.value 0 14), false), ((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv98 : truth profile.values (Atom.value 1 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 33), false)) (List.Mem.head _) h)
  have inv15 : truth profile.values (Atom.value 0 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 14), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2395 : truth profile.values (Atom.bad 0 14 30) = false :=
    forceHead (sat_bad_own profile.values 0 14 30) (fun tail => stripKnown (tail) inv15)
  have u2394 : truth profile.values (Atom.bad 0 14 47) = false :=
    forceHead (sat_bad_own profile.values 0 14 47) (fun tail => stripKnown (tail) inv15)
  have u1839 : truth profile.values (Atom.bad 2 16 30) = false :=
    forceHead (sat_bad_own profile.values 2 16 30) (fun tail => stripKnown (tail) inv145)
  have u1838 : truth profile.values (Atom.bad 2 16 49) = false :=
    forceHead (sat_bad_own profile.values 2 16 49) (fun tail => stripKnown (tail) inv145)
  have u2396 : truth profile.values (Atom.bad 1 33 47) = false :=
    forceHead (sat_bad_own profile.values 1 33 47) (fun tail => stripKnown (tail) inv98)
  have u2397 : truth profile.values (Atom.bad 1 33 49) = false :=
    forceHead (sat_bad_own profile.values 1 33 49) (fun tail => stripKnown (tail) inv98)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 406) u2394) u2395) u2396) u2397) u1839) u1838

theorem step7548 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), false), ((Atom.value 0 37), false), ((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), false)) (List.Mem.head _) h)
  have inv38 : truth profile.values (Atom.value 0 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 37), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1690 : truth profile.values (Atom.bad 0 37 53) = false :=
    forceHead (sat_bad_own profile.values 0 37 53) (fun tail => stripKnown (tail) inv38)
  have u1689 : truth profile.values (Atom.bad 0 37 47) = false :=
    forceHead (sat_bad_own profile.values 0 37 47) (fun tail => stripKnown (tail) inv38)
  have u1694 : truth profile.values (Atom.bad 2 16 26) = false :=
    forceHead (sat_bad_own profile.values 2 16 26) (fun tail => stripKnown (tail) inv145)
  have u1693 : truth profile.values (Atom.bad 2 16 53) = false :=
    forceHead (sat_bad_own profile.values 2 16 53) (fun tail => stripKnown (tail) inv145)
  have u1691 : truth profile.values (Atom.bad 1 10 47) = false :=
    forceHead (sat_bad_own profile.values 1 10 47) (fun tail => stripKnown (tail) inv75)
  have u1692 : truth profile.values (Atom.bad 1 10 26) = false :=
    forceHead (sat_bad_own profile.values 1 10 26) (fun tail => stripKnown (tail) inv75)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 192) u1689) u1690) u1691) u1692) u1693) u1694

theorem step7549 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), true), ((Atom.pool 1 14), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.head _) h)
  have inv578 : truth profile.values (Atom.pool 1 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 14), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u577 : truth profile.values (Atom.cut 1 2 12) = false :=
    forceHead (step7390 profile) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) inv75)
  have u576 : truth profile.values (Atom.cut 1 4 10) = false :=
    forceHead (sat_cut_right profile.values 1 4 10) (fun tail => stripKnown (tail) inv75)
  have u575 : truth profile.values (Atom.cut 1 6 8) = false :=
    forceHead (sat_cut_right profile.values 1 6 8) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 14) inv578) u575) u576) u577

theorem step7550 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), false)) (List.Mem.head _) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (step7487 profile) (fun tail => stripKnown (tail) inv141)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (step7458 profile) (fun tail => stripKnown (tail) inv141)
  have u992 : truth profile.values (Atom.pool 2 28) = true :=
    forceHead (step7542 profile) (fun tail => stripKnown (tail) inv141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 28) u992) (fun tail => stripKnown (stripKnown (tail) u990) u991)
  have u145 : truth profile.values (Atom.value 2 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 12 16) u989) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (step7546 profile) (fun tail => stripKnown (tail) u145)
  have u197 : truth profile.values (Atom.cut 0 2 4) = false :=
    forceHead (sat_cut_right profile.values 0 2 4) (fun tail => stripKnown (tail) u5)
  have u198 : truth profile.values (Atom.pool 0 6) = false :=
    forceHead (sat_pool profile.values 0 6) (fun tail => stripKnown (tail) u197)
  have u2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    forceHead (sat_bad_pool profile.values 0 2 6) (fun tail => stripKnown (tail) u198)
  have u416 : truth profile.values (Atom.cut 0 4 49) = false :=
    forceHead (sat_cut_left profile.values 0 4 49) (fun tail => stripKnown (tail) u5)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 17 (by decide)) u145) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 21 (by decide)) u146) (fun tail => tail)
  have u182 : truth profile.values (Atom.value 2 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 21 53 (by decide)) u150) (fun tail => tail)
  have u3146 : truth profile.values (Atom.bad 2 53 63) = false :=
    forceHead (sat_bad_own profile.values 2 53 63) (fun tail => stripKnown (tail) u182)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 24 (by decide)) u145) (fun tail => tail)
  have u1662 : truth profile.values (Atom.bad 1 10 63) = false :=
    forceHead (sat_bad_own profile.values 1 10 63) (fun tail => stripKnown (tail) inv75)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (step7548 profile) inv75) (fun tail => stripKnown (tail) u145)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u414 : truth profile.values (Atom.cut 0 16 37) = false :=
    forceHead (sat_cut_right profile.values 0 16 37) (fun tail => stripKnown (tail) u38)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u415 : truth profile.values (Atom.cut 0 5 48) = false :=
    forceHead (sat_cut_left profile.values 0 5 48) (fun tail => stripKnown (tail) u6)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u412 : truth profile.values (Atom.cut 0 20 33) = false :=
    forceHead (sat_cut_right profile.values 0 20 33) (fun tail => stripKnown (tail) u34)
  have u413 : truth profile.values (Atom.cut 0 17 36) = false :=
    forceHead (sat_cut_right profile.values 0 17 36) (fun tail => stripKnown (tail) u37)
  have u193 : truth profile.values (Atom.cut 0 1 2) = false :=
    forceHead (sat_cut_left profile.values 0 1 2) (fun tail => stripKnown (tail) u2)
  have u417 : truth profile.values (Atom.cut 0 1 52) = false :=
    forceHead (sat_cut_left profile.values 0 1 52) (fun tail => stripKnown (tail) u2)
  have u411 : truth profile.values (Atom.cut 0 21 32) = false :=
    forceHead (sat_cut_right profile.values 0 21 32) (fun tail => stripKnown (tail) u33)
  have u418 : truth profile.values (Atom.pool 0 53) = false :=
    forceHead (sat_pool profile.values 0 53) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u411) u412) u413) u414) u415) u416) u417)
  have u194 : truth profile.values (Atom.pool 0 3) = false :=
    forceHead (sat_pool profile.values 0 3) (fun tail => stripKnown (tail) u193)
  have u2970 : truth profile.values (Atom.bad 0 0 53) = false :=
    forceHead (sat_bad_pool profile.values 0 0 53) (fun tail => stripKnown (tail) u418)
  have u2662 : truth profile.values (Atom.bad 0 2 3) = false :=
    forceHead (sat_bad_pool profile.values 0 2 3) (fun tail => stripKnown (tail) u194)
  have u2971 : truth profile.values (Atom.bad 0 0 10) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 698) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2970) u1662) u3146)
  have u206 : truth profile.values (Atom.pool 0 10) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 10) u2971) (fun tail => tail)
  have u205 : truth profile.values (Atom.cut 0 2 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 10) u206) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 2 8) u205) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 3 (by decide)) u3) (fun tail => tail)
  have u2515 : truth profile.values (Atom.bad 0 2 18) = false :=
    forceHead (sat_bad_own profile.values 0 2 18) (fun tail => stripKnown (tail) u3)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = true :=
    forceHead (stripKnown (stripKnown (step7488 profile) u3) u2515) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2662) u153) u2611) inv141)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 0 7 63) u1313) u8

theorem step7551 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), false), ((Atom.bad 1 0 35), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.head _) h)
  have inv1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 35), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step7550 profile) (fun tail => stripKnown (tail) inv141)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u632 : truth profile.values (Atom.cut 1 8 20) = false :=
    forceHead (sat_cut_left profile.values 1 8 20) (fun tail => stripKnown (tail) u73)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (step7487 profile) (fun tail => stripKnown (tail) inv141)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (step7458 profile) (fun tail => stripKnown (tail) inv141)
  have u992 : truth profile.values (Atom.pool 2 28) = true :=
    forceHead (step7542 profile) (fun tail => stripKnown (tail) inv141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 28) u992) (fun tail => stripKnown (stripKnown (tail) u990) u991)
  have u145 : truth profile.values (Atom.value 2 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 12 16) u989) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 24 (by decide)) u145) (fun tail => tail)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_own profile.values 2 24 28) (fun tail => stripKnown (tail) u153)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    forceHead (sat_bad_own profile.values 2 24 59) (fun tail => stripKnown (tail) u153)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) inv36)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step7491 profile) (fun tail => stripKnown (stripKnown (tail) inv36) inv141)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step7489 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv36) u1503) u1504)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) inv1606) (fun tail => stripKnown (tail) u1608)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_left profile.values 1 4 24) (fun tail => stripKnown (tail) u69)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 28) u634) u631) u632) u633

theorem step7552 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 15), false), ((Atom.value 0 37), true), ((Atom.value 1 1), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv16 : truth profile.values (Atom.value 0 15) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 15), false)) (List.Mem.head _) h)
  have inv38 : truth profile.values (Atom.value 0 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 37), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv66 : truth profile.values (Atom.value 1 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u584 : truth profile.values (Atom.cut 1 2 13) = false :=
    forceHead (step7391 profile) (fun tail => tail)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (step7487 profile) (fun tail => stripKnown (tail) inv141)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (step7458 profile) (fun tail => stripKnown (tail) inv141)
  have u992 : truth profile.values (Atom.pool 2 28) = true :=
    forceHead (step7542 profile) (fun tail => stripKnown (tail) inv141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 28) u992) (fun tail => stripKnown (stripKnown (tail) u990) u991)
  have u145 : truth profile.values (Atom.value 2 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 12 16) u989) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (step7546 profile) (fun tail => stripKnown (tail) u145)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 37 (by decide)) (fun tail => stripKnown (tail) inv38)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_left profile.values 0 5 8) (fun tail => stripKnown (tail) u6)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 37 (by decide)) (fun tail => stripKnown (tail) inv38)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) u33)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_left profile.values 1 1 34) (fun tail => stripKnown (tail) inv66)
  have u585 : truth profile.values (Atom.cut 1 1 14) = false :=
    forceHead (sat_cut_left profile.values 1 1 14) (fun tail => stripKnown (tail) inv66)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step7550 profile) (fun tail => stripKnown (tail) inv141)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) u75)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) u5)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 17 (by decide)) u145) (fun tail => tail)
  have u148 : truth profile.values (Atom.value 2 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 19 (by decide)) u146) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 19 51 (by decide)) u148) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u147 : truth profile.values (Atom.value 2 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 18 (by decide)) u145) (fun tail => tail)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 18 50 (by decide)) u147) (fun tail => tail)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u177 : truth profile.values (Atom.value 2 48) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 48 (by decide)) u145) (fun tail => tail)
  have u1295 : truth profile.values (Atom.bad 2 48 63) = false :=
    forceHead (sat_bad_own profile.values 2 48 63) (fun tail => stripKnown (tail) u177)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = false :=
    forceHead (sat_bad_own profile.values 0 15 63) (fun tail => stripKnown (tail) inv16)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7543 profile) (fun tail => stripKnown (stripKnown (tail) inv16) u145)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (sat_bad_pool profile.values 1 0 48) (fun tail => stripKnown (tail) u748)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 648) u1277) (fun tail => stripKnown (stripKnown (tail) u1294) u1295)
  have u586 : truth profile.values (Atom.pool 1 15) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 15) u1293) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (step7551 profile) (fun tail => stripKnown (stripKnown (tail) u1606) inv141)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7532 profile) u36) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_right profile.values 0 16 34) (fun tail => stripKnown (tail) u35)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = false :=
    forceHead (sat_bad_pool profile.values 0 0 51) (fun tail => stripKnown (tail) u406)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) u3)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) u396) u397)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 692) u2864) u2863) (fun tail => stripKnown (tail) u3192)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (sat_bad_pool profile.values 0 0 50) (fun tail => stripKnown (tail) u398)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 63) u1418) (fun tail => tail)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 691) u2960) u2961) (fun tail => stripKnown (tail) u2098)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_right profile.values 1 3 12) (fun tail => stripKnown (tail) u77)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 13 63) u2495) (fun tail => tail)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u580 : truth profile.values (Atom.cut 1 6 9) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 1 15) u586) u579) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u581) u582) u583) u584) u585)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 13 (by decide)) (fun tail => stripKnown (tail) u78)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 6 9) u580) u74

theorem step7553 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 37), true), ((Atom.value 1 1), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv38 : truth profile.values (Atom.value 0 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 37), true)) (List.Mem.head _) h)
  have inv66 : truth profile.values (Atom.value 1 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u701 : truth profile.values (Atom.cut 1 2 40) = false :=
    forceHead (step7404 profile) (fun tail => tail)
  have u3239 : truth profile.values (Atom.bad 2 15 63) = false :=
    forceHead (step7311 profile) (fun tail => tail)
  have u775 : truth profile.values (Atom.cut 1 1 52) = false :=
    forceHead (sat_cut_left profile.values 1 1 52) (fun tail => stripKnown (tail) inv66)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step7550 profile) (fun tail => stripKnown (tail) inv141)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (sat_cut_left profile.values 1 10 32) (fun tail => stripKnown (tail) u75)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_left profile.values 1 8 34) (fun tail => stripKnown (tail) u73)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (sat_pool profile.values 1 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u699) u700) u701)
  have u2139 : truth profile.values (Atom.bad 1 32 42) = false :=
    forceHead (sat_bad_pool profile.values 1 32 42) (fun tail => stripKnown (tail) u702)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (step7487 profile) (fun tail => stripKnown (tail) inv141)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (step7458 profile) (fun tail => stripKnown (tail) inv141)
  have u992 : truth profile.values (Atom.pool 2 28) = true :=
    forceHead (step7542 profile) (fun tail => stripKnown (tail) inv141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 28) u992) (fun tail => stripKnown (stripKnown (tail) u990) u991)
  have u145 : truth profile.values (Atom.value 2 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 12 16) u989) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (step7546 profile) (fun tail => stripKnown (tail) u145)
  have u317 : truth profile.values (Atom.cut 0 4 32) = false :=
    forceHead (sat_cut_left profile.values 0 4 32) (fun tail => stripKnown (tail) u5)
  have u318 : truth profile.values (Atom.pool 0 36) = false :=
    forceHead (sat_pool profile.values 0 36) (fun tail => stripKnown (tail) u317)
  have u2848 : truth profile.values (Atom.bad 0 0 36) = false :=
    forceHead (sat_bad_pool profile.values 0 0 36) (fun tail => stripKnown (tail) u318)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u290 : truth profile.values (Atom.cut 0 4 26) = false :=
    forceHead (sat_cut_left profile.values 0 4 26) (fun tail => stripKnown (tail) u5)
  have u218 : truth profile.values (Atom.cut 0 4 10) = false :=
    forceHead (sat_cut_left profile.values 0 4 10) (fun tail => stripKnown (tail) u5)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 17 (by decide)) u145) (fun tail => tail)
  have u148 : truth profile.values (Atom.value 2 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 19 (by decide)) u146) (fun tail => tail)
  have u156 : truth profile.values (Atom.value 2 27) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 19 27 (by decide)) u148) (fun tail => tail)
  have u3221 : truth profile.values (Atom.bad 2 27 63) = false :=
    forceHead (sat_bad_own profile.values 2 27 63) (fun tail => stripKnown (tail) u156)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 21 (by decide)) u146) (fun tail => tail)
  have u3145 : truth profile.values (Atom.bad 2 21 53) = false :=
    forceHead (sat_bad_own profile.values 2 21 53) (fun tail => stripKnown (tail) u150)
  have u3144 : truth profile.values (Atom.bad 2 21 31) = false :=
    forceHead (sat_bad_own profile.values 2 21 31) (fun tail => stripKnown (tail) u150)
  have u143 : truth profile.values (Atom.value 2 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 14 (by decide)) inv141) (fun tail => tail)
  have u159 : truth profile.values (Atom.value 2 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 30 (by decide)) u143) (fun tail => tail)
  have u2367 : truth profile.values (Atom.bad 2 30 63) = false :=
    forceHead (sat_bad_own profile.values 2 30 63) (fun tail => stripKnown (tail) u159)
  have u2345 : truth profile.values (Atom.bad 2 14 63) = false :=
    forceHead (sat_bad_own profile.values 2 14 63) (fun tail => stripKnown (tail) u143)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 37 (by decide)) (fun tail => stripKnown (tail) inv38)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 37 (by decide)) (fun tail => stripKnown (tail) inv38)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (sat_cut_left profile.values 0 5 26) (fun tail => stripKnown (tail) u6)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) u34)
  have u271 : truth profile.values (Atom.cut 0 1 26) = false :=
    forceHead (sat_cut_left profile.values 0 1 26) (fun tail => stripKnown (tail) u2)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) u2)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) u33)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_right profile.values 0 16 32) (fun tail => stripKnown (tail) u33)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    forceHead (sat_bad_pool profile.values 0 0 33) (fun tail => stripKnown (tail) u310)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (sat_bad_pool profile.values 0 0 48) (fun tail => stripKnown (tail) u390)
  have u3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    forceHead (sat_bad_pool profile.values 0 0 49) (fun tail => stripKnown (tail) u394)
  have u16 : truth profile.values (Atom.value 0 15) = false :=
    forceHead (step7552 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv38) inv66) inv141)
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
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (sat_cut_left profile.values 0 7 24) (fun tail => stripKnown (tail) u8)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 11 (by decide)) (fun tail => stripKnown (tail) u12)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 11 (by decide)) (fun tail => stripKnown (tail) u12)
  have u265 : truth profile.values (Atom.cut 0 11 16) = false :=
    forceHead (sat_cut_left profile.values 0 11 16) (fun tail => stripKnown (tail) u12)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_left profile.values 0 11 20) (fun tail => stripKnown (tail) u12)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (sat_cut_left profile.values 0 13 18) (fun tail => stripKnown (tail) u14)
  have u285 : truth profile.values (Atom.cut 0 14 16) = false :=
    forceHead (sat_cut_left profile.values 0 14 16) (fun tail => stripKnown (tail) u15)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_left profile.values 0 14 17) (fun tail => stripKnown (tail) u15)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (stripKnown (stripKnown (step7343 profile) u15) u13) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u269 : truth profile.values (Atom.cut 0 3 24) = false :=
    forceHead (sat_cut_left profile.values 0 3 24) (fun tail => stripKnown (tail) u4)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_left profile.values 0 3 28) (fun tail => stripKnown (tail) u4)
  have u217 : truth profile.values (Atom.cut 0 6 8) = false :=
    forceHead (sat_cut_left profile.values 0 6 8) (fun tail => stripKnown (tail) u7)
  have u289 : truth profile.values (Atom.cut 0 6 24) = false :=
    forceHead (sat_cut_left profile.values 0 6 24) (fun tail => stripKnown (tail) u7)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_left profile.values 0 6 25) (fun tail => stripKnown (tail) u7)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u267 : truth profile.values (Atom.cut 0 9 18) = false :=
    forceHead (sat_cut_left profile.values 0 9 18) (fun tail => stripKnown (tail) u10)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u266 : truth profile.values (Atom.cut 0 10 17) = false :=
    forceHead (sat_cut_left profile.values 0 10 17) (fun tail => stripKnown (tail) u11)
  have u287 : truth profile.values (Atom.cut 0 10 20) = false :=
    forceHead (sat_cut_left profile.values 0 10 20) (fun tail => stripKnown (tail) u11)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (sat_cut_left profile.values 0 10 21) (fun tail => stripKnown (tail) u11)
  have u219 : truth profile.values (Atom.cut 0 2 12) = false :=
    forceHead (sat_cut_right profile.values 0 2 12) (fun tail => stripKnown (tail) u13)
  have u286 : truth profile.values (Atom.cut 0 12 18) = false :=
    forceHead (sat_cut_left profile.values 0 12 18) (fun tail => stripKnown (tail) u13)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u270 : truth profile.values (Atom.cut 0 2 25) = false :=
    forceHead (sat_cut_left profile.values 0 2 25) (fun tail => stripKnown (tail) u3)
  have u291 : truth profile.values (Atom.cut 0 2 28) = false :=
    forceHead (sat_cut_left profile.values 0 2 28) (fun tail => stripKnown (tail) u3)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (sat_cut_left profile.values 0 2 29) (fun tail => stripKnown (tail) u3)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_left profile.values 0 2 40) (fun tail => stripKnown (tail) u3)
  have u220 : truth profile.values (Atom.pool 0 14) = false :=
    forceHead (sat_pool profile.values 0 14) (fun tail => stripKnown (stripKnown (stripKnown (tail) u217) u218) u219)
  have u268 : truth profile.values (Atom.cut 0 8 19) = false :=
    forceHead (sat_cut_left profile.values 0 8 19) (fun tail => stripKnown (tail) u9)
  have u288 : truth profile.values (Atom.cut 0 8 22) = false :=
    forceHead (sat_cut_left profile.values 0 8 22) (fun tail => stripKnown (tail) u9)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (sat_cut_left profile.values 0 8 23) (fun tail => stripKnown (tail) u9)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_left profile.values 0 8 34) (fun tail => stripKnown (tail) u9)
  have u272 : truth profile.values (Atom.pool 0 27) = false :=
    forceHead (sat_pool profile.values 0 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u265) u266) u267) u268) u269) u270) u271)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (sat_pool profile.values 0 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u285) u286) u287) u288) u289) u290) u291)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7344 profile) (fun tail => stripKnown (tail) u2801)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 404) u2802) u2801) (fun tail => stripKnown (tail) u3239)
  have u308 : truth profile.values (Atom.pool 0 31) = false :=
    forceHead (sat_pool profile.values 0 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u3025 : truth profile.values (Atom.bad 0 0 14) = false :=
    forceHead (sat_bad_pool profile.values 0 0 14) (fun tail => stripKnown (tail) u220)
  have u2847 : truth profile.values (Atom.bad 0 0 27) = false :=
    forceHead (sat_bad_pool profile.values 0 0 27) (fun tail => stripKnown (tail) u272)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (sat_bad_pool profile.values 0 0 30) (fun tail => stripKnown (tail) u292)
  have u769 : truth profile.values (Atom.cut 1 21 32) = false :=
    forceHead (sat_cut_right profile.values 1 21 32) (fun tail => stripKnown (tail) u97)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u2478 : truth profile.values (Atom.bad 0 10 31) = false :=
    forceHead (sat_bad_pool profile.values 0 10 31) (fun tail => stripKnown (tail) u308)
  have u2479 : truth profile.values (Atom.bad 0 10 42) = false :=
    forceHead (sat_bad_pool profile.values 0 10 42) (fun tail => stripKnown (tail) u344)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 403) u3024) u3025) (fun tail => stripKnown (tail) u2345)
  have u1376 : truth profile.values (Atom.bad 1 36 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 476) u2848) u2847) (fun tail => stripKnown (tail) u3221)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 484) u3030) u3031) (fun tail => stripKnown (tail) u2367)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 48 (by decide)) (fun tail => stripKnown (tail) u113)
  have u773 : truth profile.values (Atom.cut 1 5 48) = false :=
    forceHead (sat_cut_right profile.values 1 5 48) (fun tail => stripKnown (tail) u113)
  have u2138 : truth profile.values (Atom.bad 1 32 53) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 425) u2479) u2478) u2139) (fun tail => stripKnown (stripKnown (tail) u3144) u3145)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 49 63) u2385) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 36 63) u1376) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u772 : truth profile.values (Atom.cut 1 16 37) = false :=
    forceHead (sat_cut_left profile.values 1 16 37) (fun tail => stripKnown (tail) u81)
  have u776 : truth profile.values (Atom.pool 1 53) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 32 53) u2138) (fun tail => tail)
  have u774 : truth profile.values (Atom.cut 1 4 49) = false :=
    forceHead (sat_cut_right profile.values 1 4 49) (fun tail => stripKnown (tail) u114)
  have u771 : truth profile.values (Atom.cut 1 17 36) = false :=
    forceHead (sat_cut_right profile.values 1 17 36) (fun tail => stripKnown (tail) u101)
  have u770 : truth profile.values (Atom.cut 1 20 33) = false :=
    forceHead (sat_cut_right profile.values 1 20 33) (fun tail => stripKnown (tail) u98)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 53) u776) u769) u770) u771) u772) u773) u774) u775

theorem step7554 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), true), ((Atom.value 1 1), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), true)) (List.Mem.head _) h)
  have inv66 : truth profile.values (Atom.value 1 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u621 : truth profile.values (Atom.cut 1 2 24) = false :=
    forceHead (step7396 profile) (fun tail => tail)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (step7487 profile) (fun tail => stripKnown (tail) inv141)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (step7458 profile) (fun tail => stripKnown (tail) inv141)
  have u992 : truth profile.values (Atom.pool 2 28) = true :=
    forceHead (step7542 profile) (fun tail => stripKnown (tail) inv141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 28) u992) (fun tail => stripKnown (stripKnown (tail) u990) u991)
  have u145 : truth profile.values (Atom.value 2 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 12 16) u989) (fun tail => tail)
  have u147 : truth profile.values (Atom.value 2 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 18 (by decide)) u145) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 18 26 (by decide)) u147) (fun tail => tail)
  have u2159 : truth profile.values (Atom.bad 2 26 63) = false :=
    forceHead (sat_bad_own profile.values 2 26 63) (fun tail => stripKnown (tail) u155)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step7550 profile) (fun tail => stripKnown (tail) inv141)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_left profile.values 1 10 16) (fun tail => stripKnown (tail) u75)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (sat_pool profile.values 1 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u619) u620) u621)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u38 : truth profile.values (Atom.value 0 37) = true :=
    forceHead (step7553 profile) (fun tail => stripKnown (stripKnown (tail) inv66) inv141)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = false :=
    forceHead (sat_bad_own profile.values 0 37 63) (fun tail => stripKnown (tail) u38)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 222) u1675) (fun tail => stripKnown (stripKnown (tail) u2158) u2159)
  have u680 : truth profile.values (Atom.pool 1 37) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 37) u2157) (fun tail => tail)
  have u679 : truth profile.values (Atom.cut 1 1 36) = false :=
    forceHead (sat_cut_left profile.values 1 1 36) (fun tail => stripKnown (tail) inv66)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_left profile.values 1 1 34) (fun tail => stripKnown (tail) inv66)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (step7546 profile) (fun tail => stripKnown (tail) u145)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_left profile.values 0 4 8) (fun tail => stripKnown (tail) u5)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 17 (by decide)) u145) (fun tail => tail)
  have u148 : truth profile.values (Atom.value 2 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 19 (by decide)) u146) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 19 51 (by decide)) u148) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) inv97)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (sat_cut_right profile.values 1 5 32) (fun tail => stripKnown (tail) inv97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u678 : truth profile.values (Atom.cut 1 4 33) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 1 37) u680) u677) (fun tail => stripKnown (tail) u679)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u69 : truth profile.values (Atom.value 1 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 4 33) u678) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (step7551 profile) (fun tail => stripKnown (stripKnown (tail) u1606) inv141)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 12 (by decide)) u69) (fun tail => tail)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7532 profile) u36) (fun tail => tail)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = false :=
    forceHead (sat_bad_own profile.values 1 12 63) (fun tail => stripKnown (tail) u77)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = false :=
    forceHead (sat_bad_pool profile.values 0 0 51) (fun tail => stripKnown (tail) u406)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 692) u2864) u2863) u1418) u3192

theorem step7555 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), false), ((Atom.value 2 16), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), false)) (List.Mem.head _) h)
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u98 : truth profile.values (Atom.value 1 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 32 33 (by decide)) inv97) (fun tail => tail)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = true :=
    forceHead (stripKnown (step7344 profile) inv97) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (step7547 profile) u98) (fun tail => stripKnown (tail) inv145)
  have u228 : truth profile.values (Atom.pool 0 15) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 15) u2801) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) u15)
  exact stripKnown (stripKnown (stripKnown (step7343 profile) u15) u13) u228

theorem step7556 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.head _) h)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (step7458 profile) (fun tail => stripKnown (tail) inv141)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (step7487 profile) (fun tail => stripKnown (tail) inv141)
  have u992 : truth profile.values (Atom.pool 2 28) = true :=
    forceHead (step7542 profile) (fun tail => stripKnown (tail) inv141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 28) u992) (fun tail => stripKnown (stripKnown (tail) u990) u991)
  have u145 : truth profile.values (Atom.value 2 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 12 16) u989) (fun tail => tail)
  have u147 : truth profile.values (Atom.value 2 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 18 (by decide)) u145) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 18 26 (by decide)) u147) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 26 58 (by decide)) u155) (fun tail => tail)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (step7546 profile) (fun tail => stripKnown (tail) u145)
  have u195 : truth profile.values (Atom.cut 0 1 4) = false :=
    forceHead (sat_cut_right profile.values 0 1 4) (fun tail => stripKnown (tail) u5)
  have u196 : truth profile.values (Atom.pool 0 5) = false :=
    forceHead (sat_pool profile.values 0 5) (fun tail => stripKnown (tail) u195)
  have u2978 : truth profile.values (Atom.bad 0 0 5) = false :=
    forceHead (sat_bad_pool profile.values 0 0 5) (fun tail => stripKnown (tail) u196)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step7555 profile) (fun tail => stripKnown (tail) u145)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (step7554 profile) u97) (fun tail => stripKnown (tail) inv141)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 3 (by decide)) u66) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 5 (by decide)) u66) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 33 (by decide)) u66) (fun tail => tail)
  have u47 : truth profile.values (Atom.value 0 46) = false :=
    forceHead (stripKnown (step7545 profile) u66) (fun tail => stripKnown (tail) u145)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 7 (by decide)) u68) (fun tail => tail)
  have u2467 : truth profile.values (Atom.bad 1 5 63) = false :=
    forceHead (sat_bad_own profile.values 1 5 63) (fun tail => stripKnown (tail) u70)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (step7547 profile) u98) (fun tail => stripKnown (tail) u145)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 38 46 (by decide)) (fun tail => stripKnown (tail) u47)
  have u43 : truth profile.values (Atom.value 0 42) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 42 46 (by decide)) (fun tail => stripKnown (tail) u47)
  have u104 : truth profile.values (Atom.value 1 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 7 39 (by decide)) u72) (fun tail => tail)
  have u2979 : truth profile.values (Atom.bad 0 0 58) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 718) u2978) (fun tail => stripKnown (stripKnown (tail) u2467) u2166)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 42 (by decide)) (fun tail => stripKnown (tail) u43)
  have u458 : truth profile.values (Atom.cut 0 16 42) = false :=
    forceHead (sat_cut_right profile.values 0 16 42) (fun tail => stripKnown (tail) u43)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (step7368 profile) u145) (fun tail => stripKnown (tail) u104)
  have u462 : truth profile.values (Atom.pool 0 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 58) u2979) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u459 : truth profile.values (Atom.cut 0 10 48) = false :=
    forceHead (sat_cut_left profile.values 0 10 48) (fun tail => stripKnown (tail) u11)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u456 : truth profile.values (Atom.cut 0 24 34) = false :=
    forceHead (sat_cut_right profile.values 0 24 34) (fun tail => stripKnown (tail) u35)
  have u457 : truth profile.values (Atom.cut 0 18 40) = false :=
    forceHead (sat_cut_right profile.values 0 18 40) (fun tail => stripKnown (tail) u41)
  have u460 : truth profile.values (Atom.cut 0 8 50) = false :=
    forceHead (sat_cut_left profile.values 0 8 50) (fun tail => stripKnown (tail) u9)
  have u461 : truth profile.values (Atom.cut 0 2 56) = false :=
    forceHead (sat_cut_left profile.values 0 2 56) (fun tail => stripKnown (tail) u3)
  have u455 : truth profile.values (Atom.cut 0 26 32) = false :=
    forceHead (sat_cut_right profile.values 0 26 32) (fun tail => stripKnown (tail) u33)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 58) u462) u455) u456) u457) u458) u459) u460) u461

theorem step7557 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 4), false)] := by
  classical
  by_contra hfalse
  have inv133 : truth profile.values (Atom.value 2 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 4), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 2 4 12 (by decide)) inv133) u141

theorem step7558 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 8), false)] := by
  classical
  by_contra hfalse
  have inv137 : truth profile.values (Atom.value 2 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 8), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 2 8 12 (by decide)) inv137) u141

theorem step7559 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 1 12), false)] := by
  classical
  by_contra hfalse
  have inv931 : truth profile.values (Atom.cut 2 1 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 12), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 1 12) inv931) u141

theorem step7560 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 12), false)] := by
  classical
  by_contra hfalse
  have inv935 : truth profile.values (Atom.cut 2 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 12), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 2 12) inv935) u141

theorem step7561 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 3 12), false)] := by
  classical
  by_contra hfalse
  have inv941 : truth profile.values (Atom.cut 2 3 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 12), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 3 12) inv941) u141

theorem step7562 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 16), false)] := by
  classical
  by_contra hfalse
  have inv989 : truth profile.values (Atom.cut 2 12 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 16), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 16) inv989) u141

theorem step7563 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 17), false)] := by
  classical
  by_contra hfalse
  have inv994 : truth profile.values (Atom.cut 2 12 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 17), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 17) inv994) u141

theorem step7564 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 18), false)] := by
  classical
  by_contra hfalse
  have inv1002 : truth profile.values (Atom.cut 2 12 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 18), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 18) inv1002) u141

theorem step7565 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 19), false)] := by
  classical
  by_contra hfalse
  have inv1012 : truth profile.values (Atom.cut 2 12 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 19), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 19) inv1012) u141

theorem step7566 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 32), false)] := by
  classical
  by_contra hfalse
  have inv1069 : truth profile.values (Atom.cut 2 12 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 32), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 32) inv1069) u141

theorem step7567 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 33), false)] := by
  classical
  by_contra hfalse
  have inv1074 : truth profile.values (Atom.cut 2 12 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 33), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 33) inv1074) u141

theorem step7568 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 34), false)] := by
  classical
  by_contra hfalse
  have inv1082 : truth profile.values (Atom.cut 2 12 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 34), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 34) inv1082) u141

theorem step7569 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 35), false)] := by
  classical
  by_contra hfalse
  have inv1092 : truth profile.values (Atom.cut 2 12 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 35), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 35) inv1092) u141

theorem step7570 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 48), false)] := by
  classical
  by_contra hfalse
  have inv1199 : truth profile.values (Atom.cut 2 12 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 48), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 48) inv1199) u141

end BinaryPMMS
