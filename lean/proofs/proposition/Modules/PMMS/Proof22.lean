import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof03
import PMMS.Proof05
import PMMS.Proof12
import PMMS.Proof13
import PMMS.Proof14
import PMMS.Proof15
import PMMS.Proof16
import PMMS.Proof18
import PMMS.Proof19
import PMMS.Proof20
import PMMS.Proof21

namespace BinaryPMMS

theorem step8286 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 22 63), true), ((Atom.bad 1 16 58), true), ((Atom.cut 1 7 40), true), ((Atom.bad 0 16 50), true), ((Atom.cut 1 9 38), true), ((Atom.bad 1 16 51), true), ((Atom.bad 2 35 51), true), ((Atom.cut 1 3 44), true), ((Atom.cut 2 24 34), true), ((Atom.cut 2 13 34), true), ((Atom.cut 2 3 44), true), ((Atom.cut 1 12 35), true), ((Atom.cut 1 13 34), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv2404 : truth profile.values (Atom.bad 0 22 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 22 63), true)) (List.Mem.head _) h)
  have inv2154 : truth profile.values (Atom.bad 1 16 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 58), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv739 : truth profile.values (Atom.cut 1 7 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2950 : truth profile.values (Atom.bad 0 16 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv737 : truth profile.values (Atom.cut 1 9 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 35 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv743 : truth profile.values (Atom.cut 1 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv734 : truth profile.values (Atom.cut 1 12 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv733 : truth profile.values (Atom.cut 1 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u695 : truth profile.values (Atom.cut 1 9 32) = false :=
    forceHead (step8227 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u731 : truth profile.values (Atom.cut 1 15 32) = false :=
    forceHead (step8233 profile) (fun tail => tail)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (step8152 profile) (fun tail => tail)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    forceHead (step8162 profile) (fun tail => tail)
  have u1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    forceHead (step8108 profile) (fun tail => tail)
  have u1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    forceHead (step8135 profile) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (stripKnown (step7378 profile) u21) (fun tail => tail)
  have u1696 : truth profile.values (Atom.bad 0 5 21) = false :=
    forceHead (sat_bad_pool profile.values 0 5 21) (fun tail => stripKnown (tail) u242)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_right profile.values 2 11 36) (fun tail => stripKnown (tail) u165)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_right profile.values 2 14 33) (fun tail => stripKnown (tail) u162)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_right profile.values 2 10 37) (fun tail => stripKnown (tail) u166)
  have u601 : truth profile.values (Atom.cut 1 6 16) = false :=
    forceHead (sat_cut_right profile.values 1 6 16) (fun tail => stripKnown (tail) u81)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u602 : truth profile.values (Atom.cut 1 4 18) = false :=
    forceHead (sat_cut_left profile.values 1 4 18) (fun tail => stripKnown (tail) u69)
  have u604 : truth profile.values (Atom.pool 1 22) = false :=
    forceHead (step7779 profile) (fun tail => stripKnown (stripKnown (tail) u602) u601)
  have u2298 : truth profile.values (Atom.bad 1 0 22) = false :=
    forceHead (sat_bad_pool profile.values 1 0 22) (fun tail => stripKnown (tail) u604)
  have u597 : truth profile.values (Atom.cut 1 5 16) = false :=
    forceHead (sat_cut_right profile.values 1 5 16) (fun tail => stripKnown (tail) u81)
  have u598 : truth profile.values (Atom.cut 1 4 17) = false :=
    forceHead (sat_cut_left profile.values 1 4 17) (fun tail => stripKnown (tail) u69)
  have u600 : truth profile.values (Atom.pool 1 21) = false :=
    forceHead (stripKnown (step7778 profile) u597) (fun tail => stripKnown (tail) u598)
  have u2153 : truth profile.values (Atom.bad 1 16 21) = false :=
    forceHead (sat_bad_pool profile.values 1 16 21) (fun tail => stripKnown (tail) u600)
  have u742 : truth profile.values (Atom.cut 1 4 43) = false :=
    forceHead (sat_cut_left profile.values 1 4 43) (fun tail => stripKnown (tail) u69)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u735 : truth profile.values (Atom.cut 1 11 36) = false :=
    forceHead (sat_cut_right profile.values 1 11 36) (fun tail => stripKnown (tail) u101)
  have u732 : truth profile.values (Atom.cut 1 14 33) = false :=
    forceHead (sat_cut_right profile.values 1 14 33) (fun tail => stripKnown (tail) u98)
  have u741 : truth profile.values (Atom.cut 1 5 42) = false :=
    forceHead (sat_cut_left profile.values 1 5 42) (fun tail => stripKnown (tail) u70)
  have u736 : truth profile.values (Atom.cut 1 10 37) = false :=
    forceHead (sat_cut_right profile.values 1 10 37) (fun tail => stripKnown (tail) u102)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_left profile.values 2 2 20) (fun tail => stripKnown (tail) inv131)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (step7813 profile) (fun tail => stripKnown (stripKnown (tail) u959) u961)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    forceHead (sat_cut_left profile.values 2 2 56) (fun tail => stripKnown (tail) inv131)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) inv131)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) inv130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) inv130)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u696 : truth profile.values (Atom.cut 1 8 33) = false :=
    forceHead (sat_cut_left profile.values 1 8 33) (fun tail => stripKnown (tail) u73)
  have u698 : truth profile.values (Atom.pool 1 41) = false :=
    forceHead (step7791 profile) (fun tail => stripKnown (stripKnown (tail) u695) u696)
  have u2297 : truth profile.values (Atom.bad 1 0 41) = false :=
    forceHead (sat_bad_pool profile.values 1 0 41) (fun tail => stripKnown (tail) u698)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u738 : truth profile.values (Atom.cut 1 8 39) = false :=
    forceHead (sat_cut_left profile.values 1 8 39) (fun tail => stripKnown (tail) u73)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u1652 : truth profile.values (Atom.bad 1 34 50) = false :=
    forceHead (sat_bad_pool profile.values 1 34 50) (fun tail => stripKnown (tail) u756)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 271) inv2404) (fun tail => stripKnown (stripKnown (tail) u1778) u1777)
  have u3068 : truth profile.values (Atom.bad 2 41 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 542) inv2404) u2298) u2297) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 63) u2405) (fun tail => tail)
  have u170 : truth profile.values (Atom.value 2 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 41 63) u3068) (fun tail => tail)
  have u740 : truth profile.values (Atom.cut 1 6 41) = false :=
    forceHead (sat_cut_right profile.values 1 6 41) (fun tail => stripKnown (tail) u106)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 41 (by decide)) (fun tail => stripKnown (tail) u170)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 41 (by decide)) (fun tail => stripKnown (tail) u170)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_right profile.values 2 6 41) (fun tail => stripKnown (tail) u170)
  have u746 : truth profile.values (Atom.pool 1 47) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7796 profile) u735) u740) u731) inv733) inv734) u732) u742) u736) u738) inv737) inv739) u741) (fun tail => stripKnown (tail) inv743)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_right profile.values 2 7 40) (fun tail => stripKnown (tail) u169)
  have u1173 : truth profile.values (Atom.cut 2 18 40) = false :=
    forceHead (sat_cut_right profile.values 2 18 40) (fun tail => stripKnown (tail) u169)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (stripKnown (step7829 profile) u1097) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1094) u1089) u1102) u1103) inv1101) u1090) u1093) u1095) inv1091) u1099) u1098)
  have u1651 : truth profile.values (Atom.bad 1 34 47) = false :=
    forceHead (sat_bad_pool profile.values 1 34 47) (fun tail => stripKnown (tail) u746)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) u995) u999) u993) u997) (fun tail => tail)
  have u1178 : truth profile.values (Atom.pool 2 58) = false :=
    forceHead (stripKnown (step7836 profile) u1173) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1172) u1174) u1177) u1175) u1171)
  have u2155 : truth profile.values (Atom.bad 2 42 47) = false :=
    forceHead (sat_bad_pool profile.values 2 42 47) (fun tail => stripKnown (tail) u1104)
  have u3169 : truth profile.values (Atom.bad 2 13 47) = false :=
    forceHead (sat_bad_pool profile.values 2 13 47) (fun tail => stripKnown (tail) u1104)
  have u3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    forceHead (sat_bad_pool profile.values 2 35 47) (fun tail => stripKnown (tail) u1104)
  have u3170 : truth profile.values (Atom.bad 2 13 29) = false :=
    forceHead (sat_bad_pool profile.values 2 13 29) (fun tail => stripKnown (tail) u1000)
  have u2156 : truth profile.values (Atom.bad 2 42 58) = false :=
    forceHead (sat_bad_pool profile.values 2 42 58) (fun tail => stripKnown (tail) u1178)
  have u1695 : truth profile.values (Atom.bad 0 5 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 627) u1696) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2153) inv2154) u2155) u2156)
  have u2949 : truth profile.values (Atom.bad 0 16 29) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 320) inv2950) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1652) u1651) u3170) u3169)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (step7294 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv3188) u1595) inv1594) u3187)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 5 47) u1695) (fun tail => tail)
  have u284 : truth profile.values (Atom.pool 0 29) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 16 29) u2949) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_left profile.values 0 5 24) (fun tail => stripKnown (tail) u6)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 29) u284) u277) u278) u279) u280) u281) u282) u283

theorem step8287 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 10), true), ((Atom.pool 0 27), false), ((Atom.cut 0 9 18), true), ((Atom.cut 0 11 16), true), ((Atom.value 0 3), true)] := by
  classical
  by_contra hfalse
  have inv11 : truth profile.values (Atom.value 0 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 10), true)) (List.Mem.head _) h)
  have inv272 : truth profile.values (Atom.pool 0 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 27), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv267 : truth profile.values (Atom.cut 0 9 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv265 : truth profile.values (Atom.cut 0 11 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 11 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv4 : truth profile.values (Atom.value 0 3) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) inv4)
  have u270 : truth profile.values (Atom.cut 0 2 25) = false :=
    forceHead (sat_cut_left profile.values 0 2 25) (fun tail => stripKnown (tail) u3)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) inv4)
  have u271 : truth profile.values (Atom.cut 0 1 26) = false :=
    forceHead (sat_cut_left profile.values 0 1 26) (fun tail => stripKnown (tail) u2)
  have u269 : truth profile.values (Atom.cut 0 3 24) = false :=
    forceHead (sat_cut_left profile.values 0 3 24) (fun tail => stripKnown (tail) inv4)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 10 (by decide)) (fun tail => stripKnown (tail) inv11)
  have u266 : truth profile.values (Atom.cut 0 10 17) = false :=
    forceHead (sat_cut_left profile.values 0 10 17) (fun tail => stripKnown (tail) inv11)
  have u268 : truth profile.values (Atom.cut 0 8 19) = false :=
    forceHead (sat_cut_left profile.values 0 8 19) (fun tail => stripKnown (tail) u9)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 27) inv272) inv265) u266) inv267) u268) u269) u270) u271

theorem step8288 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), true), ((Atom.value 1 40), true), ((Atom.bad 0 16 50), true), ((Atom.bad 0 16 56), true), ((Atom.cut 0 22 32), true), ((Atom.cut 0 6 48), true), ((Atom.bad 1 5 15), true), ((Atom.cut 1 9 38), true), ((Atom.cut 1 9 18), true), ((Atom.bad 1 16 51), true), ((Atom.bad 2 36 54), true), ((Atom.bad 2 35 51), true), ((Atom.cut 1 3 44), true), ((Atom.cut 1 3 20), true), ((Atom.cut 2 24 34), true), ((Atom.cut 2 13 34), true), ((Atom.cut 2 3 44), true), ((Atom.cut 1 12 35), true), ((Atom.cut 1 13 34), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.head _) h)
  have inv105 : truth profile.values (Atom.value 1 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 40), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2950 : truth profile.values (Atom.bad 0 16 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2808 : truth profile.values (Atom.bad 0 16 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv419 : truth profile.values (Atom.cut 0 22 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 22 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv423 : truth profile.values (Atom.cut 0 6 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2492 : truth profile.values (Atom.bad 1 5 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 5 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv737 : truth profile.values (Atom.cut 1 9 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv625 : truth profile.values (Atom.cut 1 9 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1941 : truth profile.values (Atom.bad 2 36 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 36 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 35 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv743 : truth profile.values (Atom.cut 1 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv609 : truth profile.values (Atom.cut 1 3 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv734 : truth profile.values (Atom.cut 1 12 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have inv733 : truth profile.values (Atom.cut 1 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) h)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u715 : truth profile.values (Atom.cut 1 13 32) = false :=
    forceHead (step8231 profile) (fun tail => tail)
  have u769 : truth profile.values (Atom.cut 1 21 32) = false :=
    forceHead (step8239 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u731 : truth profile.values (Atom.cut 1 15 32) = false :=
    forceHead (step8233 profile) (fun tail => tail)
  have u1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    forceHead (step8162 profile) (fun tail => tail)
  have u1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    forceHead (step8108 profile) (fun tail => tail)
  have u1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    forceHead (step8135 profile) (fun tail => tail)
  have u1361 : truth profile.values (Atom.bad 2 40 56) = false :=
    forceHead (step8218 profile) (fun tail => tail)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_right profile.values 1 18 40) (fun tail => stripKnown (tail) inv105)
  have u739 : truth profile.values (Atom.cut 1 7 40) = false :=
    forceHead (sat_cut_right profile.values 1 7 40) (fun tail => stripKnown (tail) inv105)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (sat_cut_left profile.values 0 16 38) (fun tail => stripKnown (tail) u17)
  have u265 : truth profile.values (Atom.cut 0 11 16) = false :=
    forceHead (sat_cut_right profile.values 0 11 16) (fun tail => stripKnown (tail) u17)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (sat_cut_right profile.values 0 10 16) (fun tail => stripKnown (tail) u17)
  have u247 : truth profile.values (Atom.cut 0 7 16) = false :=
    forceHead (sat_cut_right profile.values 0 7 16) (fun tail => stripKnown (tail) u17)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u250 : truth profile.values (Atom.cut 0 4 19) = false :=
    forceHead (sat_cut_left profile.values 0 4 19) (fun tail => stripKnown (tail) u5)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_right profile.values 2 20 33) (fun tail => stripKnown (tail) u162)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_right profile.values 2 17 36) (fun tail => stripKnown (tail) u165)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (step7831 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1129) u1128) u1130) u1127) u1133) u1131)
  have u1705 : truth profile.values (Atom.bad 2 48 53) = false :=
    forceHead (sat_bad_pool profile.values 2 48 53) (fun tail => stripKnown (tail) u1134)
  have u1693 : truth profile.values (Atom.bad 2 16 53) = false :=
    forceHead (sat_bad_pool profile.values 2 16 53) (fun tail => stripKnown (tail) u1134)
  have u1673 : truth profile.values (Atom.bad 2 32 53) = false :=
    forceHead (sat_bad_pool profile.values 2 32 53) (fun tail => stripKnown (tail) u1134)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_right profile.values 2 9 36) (fun tail => stripKnown (tail) u165)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u1940 : truth profile.values (Atom.bad 2 36 45) = false :=
    forceHead (sat_bad_pool profile.values 2 36 45) (fun tail => stripKnown (tail) u1080)
  have u772 : truth profile.values (Atom.cut 1 16 37) = false :=
    forceHead (sat_cut_left profile.values 1 16 37) (fun tail => stripKnown (tail) u81)
  have u770 : truth profile.values (Atom.cut 1 20 33) = false :=
    forceHead (sat_cut_right profile.values 1 20 33) (fun tail => stripKnown (tail) u98)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u773 : truth profile.values (Atom.cut 1 5 48) = false :=
    forceHead (sat_cut_left profile.values 1 5 48) (fun tail => stripKnown (tail) u70)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u771 : truth profile.values (Atom.cut 1 17 36) = false :=
    forceHead (sat_cut_right profile.values 1 17 36) (fun tail => stripKnown (tail) u101)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u774 : truth profile.values (Atom.cut 1 4 49) = false :=
    forceHead (sat_cut_left profile.values 1 4 49) (fun tail => stripKnown (tail) u69)
  have u776 : truth profile.values (Atom.pool 1 53) = false :=
    forceHead (stripKnown (step7800 profile) u770) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u771) u773) u774) u769) u772)
  have u2493 : truth profile.values (Atom.bad 1 5 53) = false :=
    forceHead (sat_bad_pool profile.values 1 5 53) (fun tail => stripKnown (tail) u776)
  have u2489 : truth profile.values (Atom.bad 1 37 53) = false :=
    forceHead (sat_bad_pool profile.values 1 37 53) (fun tail => stripKnown (tail) u776)
  have u2481 : truth profile.values (Atom.bad 1 21 53) = false :=
    forceHead (sat_bad_pool profile.values 1 21 53) (fun tail => stripKnown (tail) u776)
  have u720 : truth profile.values (Atom.cut 1 4 41) = false :=
    forceHead (sat_cut_left profile.values 1 4 41) (fun tail => stripKnown (tail) u69)
  have u719 : truth profile.values (Atom.cut 1 5 40) = false :=
    forceHead (sat_cut_left profile.values 1 5 40) (fun tail => stripKnown (tail) u70)
  have u718 : truth profile.values (Atom.cut 1 8 37) = false :=
    forceHead (sat_cut_left profile.values 1 8 37) (fun tail => stripKnown (tail) u73)
  have u717 : truth profile.values (Atom.cut 1 9 36) = false :=
    forceHead (sat_cut_right profile.values 1 9 36) (fun tail => stripKnown (tail) u101)
  have u716 : truth profile.values (Atom.cut 1 12 33) = false :=
    forceHead (sat_cut_right profile.values 1 12 33) (fun tail => stripKnown (tail) u98)
  have u722 : truth profile.values (Atom.pool 1 45) = false :=
    forceHead (step7794 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u720) u715) u716) u718) u717) u719)
  have u2605 : truth profile.values (Atom.bad 1 9 45) = false :=
    forceHead (sat_bad_pool profile.values 1 9 45) (fun tail => stripKnown (tail) u722)
  have u742 : truth profile.values (Atom.cut 1 4 43) = false :=
    forceHead (sat_cut_left profile.values 1 4 43) (fun tail => stripKnown (tail) u69)
  have u608 : truth profile.values (Atom.cut 1 4 19) = false :=
    forceHead (sat_cut_left profile.values 1 4 19) (fun tail => stripKnown (tail) u69)
  have u735 : truth profile.values (Atom.cut 1 11 36) = false :=
    forceHead (sat_cut_right profile.values 1 11 36) (fun tail => stripKnown (tail) u101)
  have u732 : truth profile.values (Atom.cut 1 14 33) = false :=
    forceHead (sat_cut_right profile.values 1 14 33) (fun tail => stripKnown (tail) u98)
  have u741 : truth profile.values (Atom.cut 1 5 42) = false :=
    forceHead (sat_cut_left profile.values 1 5 42) (fun tail => stripKnown (tail) u70)
  have u607 : truth profile.values (Atom.cut 1 5 18) = false :=
    forceHead (sat_cut_left profile.values 1 5 18) (fun tail => stripKnown (tail) u70)
  have u736 : truth profile.values (Atom.cut 1 10 37) = false :=
    forceHead (sat_cut_right profile.values 1 10 37) (fun tail => stripKnown (tail) u102)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1674 : truth profile.values (Atom.bad 2 32 42) = false :=
    forceHead (sat_bad_pool profile.values 2 32 42) (fun tail => stripKnown (tail) u1060)
  have u1694 : truth profile.values (Atom.bad 2 16 26) = false :=
    forceHead (sat_bad_pool profile.values 2 16 26) (fun tail => stripKnown (tail) u980)
  have u1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    forceHead (sat_cut_left profile.values 2 2 56) (fun tail => stripKnown (tail) inv131)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u738 : truth profile.values (Atom.cut 1 8 39) = false :=
    forceHead (sat_cut_left profile.values 1 8 39) (fun tail => stripKnown (tail) u73)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_left profile.values 1 24 34) (fun tail => stripKnown (tail) u89)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_right profile.values 1 3 24) (fun tail => stripKnown (tail) u89)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) u81)
  have u605 : truth profile.values (Atom.cut 1 7 16) = false :=
    forceHead (sat_cut_right profile.values 1 7 16) (fun tail => stripKnown (tail) u81)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (sat_cut_left profile.values 0 2 52) (fun tail => stripKnown (tail) u3)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) u3)
  have u252 : truth profile.values (Atom.cut 0 2 21) = false :=
    forceHead (sat_cut_left profile.values 0 2 21) (fun tail => stripKnown (tail) u3)
  have u253 : truth profile.values (Atom.cut 0 1 22) = false :=
    forceHead (sat_cut_left profile.values 0 1 22) (fun tail => stripKnown (tail) u2)
  have u251 : truth profile.values (Atom.cut 0 3 20) = false :=
    forceHead (sat_cut_left profile.values 0 3 20) (fun tail => stripKnown (tail) u4)
  have u624 : truth profile.values (Atom.cut 1 10 17) = false :=
    forceHead (sat_cut_left profile.values 1 10 17) (fun tail => stripKnown (tail) inv75)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_left profile.values 1 10 48) (fun tail => stripKnown (tail) inv75)
  have u630 : truth profile.values (Atom.pool 1 27) = false :=
    forceHead (step7783 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u627) inv625) u624) u626) u623)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7804 profile) u817) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u818) u814) u813) u815) u816)
  have u2604 : truth profile.values (Atom.bad 1 9 27) = false :=
    forceHead (sat_bad_pool profile.values 1 9 27) (fun tail => stripKnown (tail) u630)
  have u2154 : truth profile.values (Atom.bad 1 16 58) = false :=
    forceHead (sat_bad_pool profile.values 1 16 58) (fun tail => stripKnown (tail) u820)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = true :=
    forceHead (step8286 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2154) u739) inv2950) inv737) inv1594) inv3188) inv743) inv1172) inv1091) inv1101) inv734) inv733) inv131) inv130) inv27)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 22 63) u2404) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 22 (by decide)) (fun tail => stripKnown (tail) u23)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 18 22 (by decide)) (fun tail => stripKnown (tail) u23)
  have u248 : truth profile.values (Atom.cut 0 6 17) = false :=
    forceHead (sat_cut_left profile.values 0 6 17) (fun tail => stripKnown (tail) u7)
  have u249 : truth profile.values (Atom.cut 0 5 18) = false :=
    forceHead (sat_cut_right profile.values 0 5 18) (fun tail => stripKnown (tail) u19)
  have u262 : truth profile.values (Atom.cut 0 8 18) = false :=
    forceHead (sat_cut_right profile.values 0 8 18) (fun tail => stripKnown (tail) u19)
  have u267 : truth profile.values (Atom.cut 0 9 18) = false :=
    forceHead (sat_cut_right profile.values 0 9 18) (fun tail => stripKnown (tail) u19)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (sat_cut_left profile.values 0 18 36) (fun tail => stripKnown (tail) u19)
  have u254 : truth profile.values (Atom.pool 0 23) = false :=
    forceHead (sat_pool profile.values 0 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u247) u248) u249) u250) u251) u252) u253)
  have u264 : truth profile.values (Atom.pool 0 26) = false :=
    forceHead (sat_pool profile.values 0 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u261) u262) u263)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv419) u420) u421) u422) inv423) u424) u425)
  have u2807 : truth profile.values (Atom.bad 0 16 23) = false :=
    forceHead (sat_bad_pool profile.values 0 16 23) (fun tail => stripKnown (tail) u254)
  have u2487 : truth profile.values (Atom.bad 0 10 26) = false :=
    forceHead (sat_bad_pool profile.values 0 10 26) (fun tail => stripKnown (tail) u264)
  have u2603 : truth profile.values (Atom.bad 0 18 54) = false :=
    forceHead (sat_bad_pool profile.values 0 18 54) (fun tail => stripKnown (tail) u426)
  have u2602 : truth profile.values (Atom.bad 0 18 27) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 532) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2603) u2604) u2605) inv1941) u1940)
  have u272 : truth profile.values (Atom.pool 0 27) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 18 27) u2602) (fun tail => tail)
  have u11 : truth profile.values (Atom.value 0 10) = true :=
    forceHead (step8287 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u272) u267) u265) u4)
  have u2478 : truth profile.values (Atom.bad 0 10 31) = false :=
    forceHead (sat_bad_own profile.values 0 10 31) (fun tail => stripKnown (tail) u11)
  have u2479 : truth profile.values (Atom.bad 0 10 42) = false :=
    forceHead (sat_bad_own profile.values 0 10 42) (fun tail => stripKnown (tail) u11)
  have u2486 : truth profile.values (Atom.bad 0 10 47) = false :=
    forceHead (sat_bad_own profile.values 0 10 47) (fun tail => stripKnown (tail) u11)
  have u2490 : truth profile.values (Atom.bad 0 10 15) = false :=
    forceHead (sat_bad_own profile.values 0 10 15) (fun tail => stripKnown (tail) u11)
  have u2491 : truth profile.values (Atom.bad 0 10 58) = false :=
    forceHead (sat_bad_own profile.values 0 10 58) (fun tail => stripKnown (tail) u11)
  have u2480 : truth profile.values (Atom.bad 1 21 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 577) u2478) u2479) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2481) u1674) u1673)
  have u2488 : truth profile.values (Atom.bad 1 37 47) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 415) u2486) u2487) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2489) u1694) u1693)
  have u1706 : truth profile.values (Atom.bad 2 48 58) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 658) u2490) u2491) inv2492) u2493) (fun tail => stripKnown (tail) u1705)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 21 31) u2480) (fun tail => tail)
  have u746 : truth profile.values (Atom.pool 1 47) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 37 47) u2488) (fun tail => tail)
  have u1178 : truth profile.values (Atom.pool 2 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 48 58) u1706) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u740 : truth profile.values (Atom.cut 1 6 41) = true :=
    forceHead (stripKnown (step7796 profile) u735) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u731) inv733) inv734) u732) u742) u736) u738) inv737) u739) u741) u746) inv743)
  have u1173 : truth profile.values (Atom.cut 2 18 40) = true :=
    forceHead (step7836 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1178) inv1172) u1174) u1177) u1175) u1171)
  have u606 : truth profile.values (Atom.cut 1 6 17) = false :=
    forceHead (sat_cut_right profile.values 1 6 17) (fun tail => stripKnown (tail) u82)
  have u71 : truth profile.values (Atom.value 1 6) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 6 41) u740) (fun tail => tail)
  have u169 : truth profile.values (Atom.value 2 40) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 18 40) u1173) (fun tail => tail)
  have u612 : truth profile.values (Atom.pool 1 23) = false :=
    forceHead (step7780 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv609) u607) u608) u605) u606)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 7 (by decide)) u71) (fun tail => tail)
  have u1360 : truth profile.values (Atom.bad 2 40 47) = false :=
    forceHead (sat_bad_own profile.values 2 40 47) (fun tail => stripKnown (tail) u169)
  have u2777 : truth profile.values (Atom.bad 1 7 23) = false :=
    forceHead (sat_bad_pool profile.values 1 7 23) (fun tail => stripKnown (tail) u612)
  have u2776 : truth profile.values (Atom.bad 1 7 47) = false :=
    forceHead (sat_bad_own profile.values 1 7 47) (fun tail => stripKnown (tail) u72)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 553) u2807) inv2808) u2777) u2776) u1361) u1360

theorem step8289 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 10), false), ((Atom.cut 0 29 32), true), ((Atom.cut 0 22 32), true), ((Atom.cut 0 13 48), true), ((Atom.cut 0 6 48), true), ((Atom.cut 1 9 20), true), ((Atom.bad 1 9 43), true), ((Atom.bad 2 34 54), true), ((Atom.bad 2 2 51), true), ((Atom.bad 2 34 43), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv75 : truth profile.values (Atom.value 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), false)) (List.Mem.head _) h)
  have inv487 : truth profile.values (Atom.cut 0 29 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 29 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv419 : truth profile.values (Atom.cut 0 22 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 22 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv495 : truth profile.values (Atom.cut 0 13 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv423 : truth profile.values (Atom.cut 0 6 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv637 : truth profile.values (Atom.cut 1 9 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2620 : truth profile.values (Atom.bad 1 9 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 9 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv2190 : truth profile.values (Atom.bad 2 34 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 34 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2205 : truth profile.values (Atom.bad 2 2 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv2189 : truth profile.values (Atom.bad 2 34 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 34 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u494 : truth profile.values (Atom.cut 0 16 45) = false :=
    forceHead (sat_cut_left profile.values 0 16 45) (fun tail => stripKnown (tail) u17)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (sat_cut_left profile.values 0 16 38) (fun tail => stripKnown (tail) u17)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u500 : truth profile.values (Atom.cut 0 4 57) = false :=
    forceHead (sat_cut_left profile.values 0 4 57) (fun tail => stripKnown (tail) u5)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u492 : truth profile.values (Atom.cut 0 20 41) = false :=
    forceHead (sat_cut_left profile.values 0 20 41) (fun tail => stripKnown (tail) u21)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_right profile.values 2 20 33) (fun tail => stripKnown (tail) u162)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_right profile.values 2 17 36) (fun tail => stripKnown (tail) u165)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (step7831 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1129) u1128) u1130) u1127) u1133) u1131)
  have u1663 : truth profile.values (Atom.bad 2 0 53) = false :=
    forceHead (sat_bad_pool profile.values 2 0 53) (fun tail => stripKnown (tail) u1134)
  have u575 : truth profile.values (Atom.cut 1 6 8) = false :=
    forceHead (sat_cut_right profile.values 1 6 8) (fun tail => stripKnown (tail) u73)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u576 : truth profile.values (Atom.cut 1 4 10) = false :=
    forceHead (sat_cut_left profile.values 1 4 10) (fun tail => stripKnown (tail) u69)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (stripKnown (step7775 profile) u576) (fun tail => stripKnown (tail) u575)
  have u2204 : truth profile.values (Atom.bad 1 12 14) = false :=
    forceHead (sat_bad_pool profile.values 1 12 14) (fun tail => stripKnown (tail) u578)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_left profile.values 1 4 25) (fun tail => stripKnown (tail) u69)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) inv130)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) inv131)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (stripKnown (step7810 profile) u925) (fun tail => stripKnown (tail) u924)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = false :=
    forceHead (sat_bad_pool profile.values 2 0 11) (fun tail => stripKnown (tail) u926)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (sat_cut_left profile.values 0 2 52) (fun tail => stripKnown (tail) u3)
  have u501 : truth profile.values (Atom.cut 0 1 60) = false :=
    forceHead (sat_cut_left profile.values 0 1 60) (fun tail => stripKnown (tail) u2)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 11 (by decide)) inv75) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 14 (by decide)) inv75) (fun tail => tail)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 26 (by decide)) inv75) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 42 (by decide)) inv75) (fun tail => tail)
  have u1662 : truth profile.values (Atom.bad 1 10 63) = false :=
    forceHead (sat_bad_own profile.values 1 10 63) (fun tail => stripKnown (tail) inv75)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = false :=
    forceHead (sat_bad_own profile.values 1 11 63) (fun tail => stripKnown (tail) u76)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = false :=
    forceHead (sat_bad_own profile.values 1 14 63) (fun tail => stripKnown (tail) u79)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u1661 : truth profile.values (Atom.bad 0 53 63) = true :=
    forceHead (stripKnown (stripKnown (step7875 profile) u1663) u1662) (fun tail => tail)
  have u2694 : truth profile.values (Atom.bad 0 52 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 31) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2695) u1392) u1391)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = true :=
    forceHead (stripKnown (stripKnown (step7881 profile) u1809) u1808) (fun tail => tail)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 111) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1676) u1677) u1678)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 273) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1666) u1667) u1668)
  have u54 : truth profile.values (Atom.value 0 53) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 53 63) u1661) (fun tail => tail)
  have u53 : truth profile.values (Atom.value 0 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 52 63) u2694) (fun tail => tail)
  have u50 : truth profile.values (Atom.value 0 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 49 63) u1807) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 63) u1675) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 21 63) u1665) (fun tail => tail)
  have u498 : truth profile.values (Atom.cut 0 8 53) = false :=
    forceHead (sat_cut_right profile.values 0 8 53) (fun tail => stripKnown (tail) u54)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u497 : truth profile.values (Atom.cut 0 9 52) = false :=
    forceHead (sat_cut_right profile.values 0 9 52) (fun tail => stripKnown (tail) u53)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u496 : truth profile.values (Atom.cut 0 12 49) = false :=
    forceHead (sat_cut_right profile.values 0 12 49) (fun tail => stripKnown (tail) u50)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u490 : truth profile.values (Atom.cut 0 24 37) = false :=
    forceHead (sat_cut_right profile.values 0 24 37) (fun tail => stripKnown (tail) u38)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_right profile.values 0 8 21) (fun tail => stripKnown (tail) u22)
  have u491 : truth profile.values (Atom.cut 0 21 40) = false :=
    forceHead (sat_cut_left profile.values 0 21 40) (fun tail => stripKnown (tail) u22)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (sat_cut_right profile.values 0 18 36) (fun tail => stripKnown (tail) u37)
  have u489 : truth profile.values (Atom.cut 0 25 36) = false :=
    forceHead (sat_cut_right profile.values 0 25 36) (fun tail => stripKnown (tail) u37)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_right profile.values 0 12 17) (fun tail => stripKnown (tail) u18)
  have u493 : truth profile.values (Atom.cut 0 17 44) = false :=
    forceHead (sat_cut_left profile.values 0 17 44) (fun tail => stripKnown (tail) u18)
  have u488 : truth profile.values (Atom.cut 0 28 33) = false :=
    forceHead (sat_cut_right profile.values 0 28 33) (fun tail => stripKnown (tail) u34)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7328 profile) u50) (fun tail => stripKnown (tail) u34)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_left profile.values 0 5 24) (fun tail => stripKnown (tail) u6)
  have u499 : truth profile.values (Atom.cut 0 5 56) = false :=
    forceHead (sat_cut_left profile.values 0 5 56) (fun tail => stripKnown (tail) u6)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv419) u420) u421) u422) inv423) u424) u425)
  have u502 : truth profile.values (Atom.pool 0 61) = false :=
    forceHead (sat_pool profile.values 0 61) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv487) u488) u489) u490) u491) u492) u493) u494) inv495) u496) u497) u498) u499) u500) u501)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2014 : truth profile.values (Atom.bad 0 49 51) = false :=
    forceHead (sat_bad_pool profile.values 0 49 51) (fun tail => stripKnown (tail) u406)
  have u2896 : truth profile.values (Atom.bad 0 20 54) = false :=
    forceHead (sat_bad_pool profile.values 0 20 54) (fun tail => stripKnown (tail) u426)
  have u2015 : truth profile.values (Atom.bad 0 49 61) = false :=
    forceHead (sat_bad_pool profile.values 0 49 61) (fun tail => stripKnown (tail) u502)
  have u2895 : truth profile.values (Atom.bad 0 20 29) = false :=
    forceHead (sat_bad_pool profile.values 0 20 29) (fun tail => stripKnown (tail) u284)
  have u2203 : truth profile.values (Atom.bad 1 12 61) = true :=
    forceHead (step7899 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2205) u2204) u2014) u2015)
  have u2621 : truth profile.values (Atom.bad 1 9 29) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 520) u2895) u2896) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2620) inv2190) inv2189)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 61) u2203) (fun tail => tail)
  have u642 : truth profile.values (Atom.pool 1 29) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 9 29) u2621) (fun tail => tail)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_left profile.values 1 12 17) (fun tail => stripKnown (tail) u77)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7784 profile) u639) u642) u635) u638) inv637) u636) u640

theorem step8290 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 9), true), ((Atom.bad 1 16 51), true), ((Atom.bad 1 9 43), true), ((Atom.bad 2 34 54), true), ((Atom.bad 2 36 54), true), ((Atom.bad 2 35 51), true), ((Atom.bad 2 2 51), true), ((Atom.bad 2 34 43), true), ((Atom.cut 1 3 44), true), ((Atom.cut 1 3 20), true), ((Atom.cut 1 3 12), true), ((Atom.cut 2 24 34), true), ((Atom.cut 2 13 34), true), ((Atom.cut 2 3 44), true), ((Atom.cut 1 12 35), true), ((Atom.cut 1 13 34), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv74 : truth profile.values (Atom.value 1 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 9), true)) (List.Mem.head _) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2620 : truth profile.values (Atom.bad 1 9 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 9 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2190 : truth profile.values (Atom.bad 2 34 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 34 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1941 : truth profile.values (Atom.bad 2 36 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 36 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 35 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2205 : truth profile.values (Atom.bad 2 2 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv2189 : truth profile.values (Atom.bad 2 34 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 34 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv743 : truth profile.values (Atom.cut 1 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv609 : truth profile.values (Atom.cut 1 3 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv583 : truth profile.values (Atom.cut 1 3 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv734 : truth profile.values (Atom.cut 1 12 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv733 : truth profile.values (Atom.cut 1 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) h)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u949 : truth profile.values (Atom.cut 2 3 16) = false :=
    forceHead (step8115 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u715 : truth profile.values (Atom.cut 1 13 32) = false :=
    forceHead (step8231 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (step8269 profile) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_left profile.values 0 2 20) (fun tail => stripKnown (tail) u3)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_left profile.values 0 4 18) (fun tail => stripKnown (tail) u5)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_right profile.values 0 6 16) (fun tail => stripKnown (tail) u17)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (sat_pool profile.values 0 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u243) u244) u245)
  have u2599 : truth profile.values (Atom.bad 0 18 22) = false :=
    forceHead (sat_bad_pool profile.values 0 18 22) (fun tail => stripKnown (tail) u246)
  have u444 : truth profile.values (Atom.cut 0 16 40) = false :=
    forceHead (sat_cut_left profile.values 0 16 40) (fun tail => stripKnown (tail) u17)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (sat_cut_left profile.values 0 16 38) (fun tail => stripKnown (tail) u17)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_left profile.values 0 16 34) (fun tail => stripKnown (tail) u17)
  have u265 : truth profile.values (Atom.cut 0 11 16) = false :=
    forceHead (sat_cut_right profile.values 0 11 16) (fun tail => stripKnown (tail) u17)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_right profile.values 2 9 36) (fun tail => stripKnown (tail) u165)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u1940 : truth profile.values (Atom.bad 2 36 45) = false :=
    forceHead (sat_bad_pool profile.values 2 36 45) (fun tail => stripKnown (tail) u1080)
  have u1928 : truth profile.values (Atom.bad 2 4 45) = false :=
    forceHead (sat_bad_pool profile.values 2 4 45) (fun tail => stripKnown (tail) u1080)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u720 : truth profile.values (Atom.cut 1 4 41) = false :=
    forceHead (sat_cut_left profile.values 1 4 41) (fun tail => stripKnown (tail) u69)
  have u719 : truth profile.values (Atom.cut 1 5 40) = false :=
    forceHead (sat_cut_left profile.values 1 5 40) (fun tail => stripKnown (tail) u70)
  have u718 : truth profile.values (Atom.cut 1 8 37) = false :=
    forceHead (sat_cut_left profile.values 1 8 37) (fun tail => stripKnown (tail) u73)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u717 : truth profile.values (Atom.cut 1 9 36) = false :=
    forceHead (sat_cut_right profile.values 1 9 36) (fun tail => stripKnown (tail) u101)
  have u716 : truth profile.values (Atom.cut 1 12 33) = false :=
    forceHead (sat_cut_right profile.values 1 12 33) (fun tail => stripKnown (tail) u98)
  have u722 : truth profile.values (Atom.pool 1 45) = false :=
    forceHead (step7794 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u720) u715) u716) u718) u717) u719)
  have u2605 : truth profile.values (Atom.bad 1 9 45) = false :=
    forceHead (sat_bad_pool profile.values 1 9 45) (fun tail => stripKnown (tail) u722)
  have u2601 : truth profile.values (Atom.bad 1 41 45) = false :=
    forceHead (sat_bad_pool profile.values 1 41 45) (fun tail => stripKnown (tail) u722)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_left profile.values 1 5 10) (fun tail => stripKnown (tail) u70)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_left profile.values 2 2 20) (fun tail => stripKnown (tail) inv131)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (step7813 profile) (fun tail => stripKnown (stripKnown (tail) u959) u961)
  have u1929 : truth profile.values (Atom.bad 2 4 22) = false :=
    forceHead (sat_bad_pool profile.values 2 4 22) (fun tail => stripKnown (tail) u962)
  have u951 : truth profile.values (Atom.cut 2 1 18) = false :=
    forceHead (sat_cut_left profile.values 2 1 18) (fun tail => stripKnown (tail) inv130)
  have u950 : truth profile.values (Atom.cut 2 2 17) = false :=
    forceHead (sat_cut_left profile.values 2 2 17) (fun tail => stripKnown (tail) inv131)
  have u952 : truth profile.values (Atom.pool 2 19) = false :=
    forceHead (sat_pool profile.values 2 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u949) u950) u951)
  have u1423 : truth profile.values (Atom.bad 2 0 19) = false :=
    forceHead (sat_bad_pool profile.values 2 0 19) (fun tail => stripKnown (tail) u952)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_right profile.values 1 3 24) (fun tail => stripKnown (tail) u89)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) u81)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (sat_cut_left profile.values 0 2 52) (fun tail => stripKnown (tail) u3)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) u3)
  have u270 : truth profile.values (Atom.cut 0 2 25) = false :=
    forceHead (sat_cut_left profile.values 0 2 25) (fun tail => stripKnown (tail) u3)
  have u271 : truth profile.values (Atom.cut 0 1 26) = false :=
    forceHead (sat_cut_left profile.values 0 1 26) (fun tail => stripKnown (tail) u2)
  have u269 : truth profile.values (Atom.cut 0 3 24) = false :=
    forceHead (sat_cut_left profile.values 0 3 24) (fun tail => stripKnown (tail) u4)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_right profile.values 1 6 9) (fun tail => stripKnown (tail) inv74)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_left profile.values 1 9 18) (fun tail => stripKnown (tail) inv74)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_left profile.values 1 9 20) (fun tail => stripKnown (tail) inv74)
  have u737 : truth profile.values (Atom.cut 1 9 38) = false :=
    forceHead (sat_cut_left profile.values 1 9 38) (fun tail => stripKnown (tail) inv74)
  have u586 : truth profile.values (Atom.pool 1 15) = false :=
    forceHead (step7776 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u582) u581) u579) u580) inv583)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = false :=
    forceHead (sat_bad_pool profile.values 1 0 15) (fun tail => stripKnown (tail) u586)
  have u2492 : truth profile.values (Atom.bad 1 5 15) = false :=
    forceHead (sat_bad_pool profile.values 1 5 15) (fun tail => stripKnown (tail) u586)
  have u2786 : truth profile.values (Atom.bad 0 48 63) = true :=
    forceHead (step8000 profile) (fun tail => stripKnown (stripKnown (tail) u1293) u1294)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 48 63) u2786) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 48 (by decide)) (fun tail => stripKnown (tail) u49)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_right profile.values 0 6 48) (fun tail => stripKnown (tail) u49)
  have u445 : truth profile.values (Atom.cut 0 8 48) = false :=
    forceHead (sat_cut_right profile.values 0 8 48) (fun tail => stripKnown (tail) u49)
  have u495 : truth profile.values (Atom.cut 0 13 48) = false :=
    forceHead (sat_cut_right profile.values 0 13 48) (fun tail => stripKnown (tail) u49)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) u33)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) u33)
  have u443 : truth profile.values (Atom.cut 0 24 32) = false :=
    forceHead (sat_cut_right profile.values 0 24 32) (fun tail => stripKnown (tail) u33)
  have u487 : truth profile.values (Atom.cut 0 29 32) = false :=
    forceHead (sat_cut_right profile.values 0 29 32) (fun tail => stripKnown (tail) u33)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (sat_pool profile.values 0 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u443) u444) u445)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) u396) u397)
  have u2808 : truth profile.values (Atom.bad 0 16 56) = false :=
    forceHead (sat_bad_pool profile.values 0 16 56) (fun tail => stripKnown (tail) u446)
  have u2950 : truth profile.values (Atom.bad 0 16 50) = false :=
    forceHead (sat_bad_pool profile.values 0 16 50) (fun tail => stripKnown (tail) u398)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (step8289 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u487) u419) u495) u423) u637) inv2620) inv2190) inv2205) inv2189) inv131) inv130) inv27)
  have u624 : truth profile.values (Atom.cut 1 10 17) = false :=
    forceHead (sat_cut_left profile.values 1 10 17) (fun tail => stripKnown (tail) u75)
  have u105 : truth profile.values (Atom.value 1 40) = true :=
    forceHead (stripKnown (step8288 profile) u75) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2950) u2808) u419) u423) u2492) u737) u625) inv1594) inv1941) inv3188) inv743) inv609) inv1172) inv1091) inv1101) inv734) inv733) inv131) inv130) inv27)
  have u630 : truth profile.values (Atom.pool 1 27) = false :=
    forceHead (step7783 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u627) u625) u624) u626) u623)
  have u106 : truth profile.values (Atom.value 1 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 40 41 (by decide)) u105) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 40 42 (by decide)) u105) (fun tail => tail)
  have u109 : truth profile.values (Atom.value 1 44) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 40 44 (by decide)) u105) (fun tail => tail)
  have u2604 : truth profile.values (Atom.bad 1 9 27) = false :=
    forceHead (sat_bad_pool profile.values 1 9 27) (fun tail => stripKnown (tail) u630)
  have u2600 : truth profile.values (Atom.bad 1 41 59) = false :=
    forceHead (sat_bad_own profile.values 1 41 59) (fun tail => stripKnown (tail) u106)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u1422 : truth profile.values (Atom.bad 1 44 63) = false :=
    forceHead (sat_bad_own profile.values 1 44 63) (fun tail => stripKnown (tail) u109)
  have u2598 : truth profile.values (Atom.bad 0 18 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 289) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2599) u2600) u2601) u1929) u1928)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 273) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1666) u1667) u1668)
  have u1421 : truth profile.values (Atom.bad 0 19 63) = true :=
    forceHead (stripKnown (stripKnown (step7853 profile) u1423) u1422) (fun tail => tail)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 18 59) u2598) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 21 63) u1665) (fun tail => tail)
  have u20 : truth profile.values (Atom.value 0 19) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 19 63) u1421) (fun tail => tail)
  have u267 : truth profile.values (Atom.cut 0 9 18) = false :=
    forceHead (sat_cut_right profile.values 0 9 18) (fun tail => stripKnown (tail) u19)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (sat_cut_left profile.values 0 18 36) (fun tail => stripKnown (tail) u19)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 21 (by decide)) (fun tail => stripKnown (tail) u22)
  have u268 : truth profile.values (Atom.cut 0 8 19) = false :=
    forceHead (sat_cut_right profile.values 0 8 19) (fun tail => stripKnown (tail) u20)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u266 : truth profile.values (Atom.cut 0 10 17) = false :=
    forceHead (sat_cut_right profile.values 0 10 17) (fun tail => stripKnown (tail) u18)
  have u272 : truth profile.values (Atom.pool 0 27) = false :=
    forceHead (sat_pool profile.values 0 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u265) u266) u267) u268) u269) u270) u271)
  have u2603 : truth profile.values (Atom.bad 0 18 54) = false :=
    forceHead (sat_bad_pool profile.values 0 18 54) (fun tail => stripKnown (tail) u426)
  have u2602 : truth profile.values (Atom.bad 0 18 27) = false :=
    forceHead (sat_bad_pool profile.values 0 18 27) (fun tail => stripKnown (tail) u272)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 532) u2602) u2603) u2604) u2605) inv1941) u1940

theorem step8291 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 28 63), true), ((Atom.value 1 34), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.head _) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u715 : truth profile.values (Atom.cut 1 13 32) = false :=
    forceHead (step8231 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (step8149 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u1139 : truth profile.values (Atom.cut 2 6 48) = false :=
    forceHead (step8105 profile) (fun tail => tail)
  have u1135 : truth profile.values (Atom.cut 2 22 32) = false :=
    forceHead (step8158 profile) (fun tail => tail)
  have u1138 : truth profile.values (Atom.cut 2 16 38) = false :=
    forceHead (step8131 profile) (fun tail => tail)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (step8229 profile) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (step8237 profile) (fun tail => tail)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (step8123 profile) (fun tail => tail)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) inv99)
  have u733 : truth profile.values (Atom.cut 1 13 34) = false :=
    forceHead (sat_cut_right profile.values 1 13 34) (fun tail => stripKnown (tail) inv99)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) inv99)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_left profile.values 0 2 20) (fun tail => stripKnown (tail) u3)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_left profile.values 0 4 18) (fun tail => stripKnown (tail) u5)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_right profile.values 0 6 16) (fun tail => stripKnown (tail) u17)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (sat_pool profile.values 0 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u243) u244) u245)
  have u2599 : truth profile.values (Atom.bad 0 18 22) = false :=
    forceHead (sat_bad_pool profile.values 0 18 22) (fun tail => stripKnown (tail) u246)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (sat_cut_left profile.values 0 16 36) (fun tail => stripKnown (tail) u17)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_left profile.values 0 20 32) (fun tail => stripKnown (tail) u21)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u2854 : truth profile.values (Atom.bad 0 0 52) = false :=
    forceHead (sat_bad_pool profile.values 0 0 52) (fun tail => stripKnown (tail) u410)
  have u510 : truth profile.values (Atom.cut 0 16 46) = false :=
    forceHead (sat_cut_left profile.values 0 16 46) (fun tail => stripKnown (tail) u17)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_left profile.values 0 16 35) (fun tail => stripKnown (tail) u17)
  have u285 : truth profile.values (Atom.cut 0 14 16) = false :=
    forceHead (sat_cut_right profile.values 0 14 16) (fun tail => stripKnown (tail) u17)
  have u516 : truth profile.values (Atom.cut 0 4 58) = false :=
    forceHead (sat_cut_left profile.values 0 4 58) (fun tail => stripKnown (tail) u5)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) u5)
  have u290 : truth profile.values (Atom.cut 0 4 26) = false :=
    forceHead (sat_cut_left profile.values 0 4 26) (fun tail => stripKnown (tail) u5)
  have u508 : truth profile.values (Atom.cut 0 20 42) = false :=
    forceHead (sat_cut_left profile.values 0 20 42) (fun tail => stripKnown (tail) u21)
  have u287 : truth profile.values (Atom.cut 0 10 20) = false :=
    forceHead (sat_cut_right profile.values 0 10 20) (fun tail => stripKnown (tail) u21)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_right profile.values 2 9 36) (fun tail => stripKnown (tail) u165)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u2036 : truth profile.values (Atom.bad 2 12 45) = false :=
    forceHead (sat_bad_pool profile.values 2 12 45) (fun tail => stripKnown (tail) u1080)
  have u1928 : truth profile.values (Atom.bad 2 4 45) = false :=
    forceHead (sat_bad_pool profile.values 2 4 45) (fun tail => stripKnown (tail) u1080)
  have u1137 : truth profile.values (Atom.cut 2 18 36) = false :=
    forceHead (sat_cut_right profile.values 2 18 36) (fun tail => stripKnown (tail) u165)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_right profile.values 2 10 33) (fun tail => stripKnown (tail) u162)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u720 : truth profile.values (Atom.cut 1 4 41) = false :=
    forceHead (sat_cut_left profile.values 1 4 41) (fun tail => stripKnown (tail) u69)
  have u719 : truth profile.values (Atom.cut 1 5 40) = false :=
    forceHead (sat_cut_left profile.values 1 5 40) (fun tail => stripKnown (tail) u70)
  have u718 : truth profile.values (Atom.cut 1 8 37) = false :=
    forceHead (sat_cut_left profile.values 1 8 37) (fun tail => stripKnown (tail) u73)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u717 : truth profile.values (Atom.cut 1 9 36) = false :=
    forceHead (sat_cut_right profile.values 1 9 36) (fun tail => stripKnown (tail) u101)
  have u716 : truth profile.values (Atom.cut 1 12 33) = false :=
    forceHead (sat_cut_right profile.values 1 12 33) (fun tail => stripKnown (tail) u98)
  have u722 : truth profile.values (Atom.pool 1 45) = false :=
    forceHead (step7794 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u720) u715) u716) u718) u717) u719)
  have u2637 : truth profile.values (Atom.bad 1 33 45) = false :=
    forceHead (sat_bad_pool profile.values 1 33 45) (fun tail => stripKnown (tail) u722)
  have u2601 : truth profile.values (Atom.bad 1 41 45) = false :=
    forceHead (sat_bad_pool profile.values 1 41 45) (fun tail => stripKnown (tail) u722)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_left profile.values 1 5 34) (fun tail => stripKnown (tail) u70)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u2456 : truth profile.values (Atom.bad 1 1 39) = false :=
    forceHead (sat_bad_pool profile.values 1 1 39) (fun tail => stripKnown (tail) u692)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_left profile.values 2 2 20) (fun tail => stripKnown (tail) inv131)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (step7813 profile) (fun tail => stripKnown (stripKnown (tail) u959) u961)
  have u1929 : truth profile.values (Atom.bad 2 4 22) = false :=
    forceHead (sat_bad_pool profile.values 2 4 22) (fun tail => stripKnown (tail) u962)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) inv130)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) inv131)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (stripKnown (step7810 profile) u925) (fun tail => stripKnown (tail) u924)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = false :=
    forceHead (sat_bad_pool profile.values 2 0 11) (fun tail => stripKnown (tail) u926)
  have u1141 : truth profile.values (Atom.cut 2 2 52) = false :=
    forceHead (sat_cut_left profile.values 2 2 52) (fun tail => stripKnown (tail) inv131)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) inv131)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) inv131)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) inv130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1898 : truth profile.values (Atom.bad 2 24 25) = false :=
    forceHead (sat_bad_pool profile.values 2 24 25) (fun tail => stripKnown (tail) u976)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) inv130)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (step7781 profile) (fun tail => stripKnown (stripKnown (tail) u615) u616)
  have u2457 : truth profile.values (Atom.bad 1 1 25) = false :=
    forceHead (sat_bad_pool profile.values 1 1 25) (fun tail => stripKnown (tail) u618)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_left profile.values 1 8 35) (fun tail => stripKnown (tail) u73)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_left profile.values 1 16 35) (fun tail => stripKnown (tail) u81)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (sat_cut_left profile.values 0 2 9) (fun tail => stripKnown (tail) u3)
  have u207 : truth profile.values (Atom.cut 0 3 8) = false :=
    forceHead (sat_cut_left profile.values 0 3 8) (fun tail => stripKnown (tail) u4)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (sat_cut_left profile.values 0 1 10) (fun tail => stripKnown (tail) u2)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (sat_pool profile.values 0 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u207) u208) u209)
  have u2853 : truth profile.values (Atom.bad 0 0 11) = false :=
    forceHead (sat_bad_pool profile.values 0 0 11) (fun tail => stripKnown (tail) u210)
  have u517 : truth profile.values (Atom.cut 0 2 60) = false :=
    forceHead (sat_cut_left profile.values 0 2 60) (fun tail => stripKnown (tail) u3)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_left profile.values 0 2 49) (fun tail => stripKnown (tail) u3)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (sat_cut_left profile.values 0 2 37) (fun tail => stripKnown (tail) u3)
  have u291 : truth profile.values (Atom.cut 0 2 28) = false :=
    forceHead (sat_cut_left profile.values 0 2 28) (fun tail => stripKnown (tail) u3)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_left profile.values 0 1 38) (fun tail => stripKnown (tail) u2)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_left profile.values 0 3 48) (fun tail => stripKnown (tail) u4)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_left profile.values 0 3 36) (fun tail => stripKnown (tail) u4)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) inv2668) u1607) u1606) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) inv2668) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 35 63) u3182) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u734 : truth profile.values (Atom.cut 1 12 35) = false :=
    forceHead (sat_cut_right profile.values 1 12 35) (fun tail => stripKnown (tail) u100)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_left profile.values 2 3 40) (fun tail => stripKnown (tail) u132)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_right profile.values 2 9 34) (fun tail => stripKnown (tail) u163)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_right profile.values 2 13 34) (fun tail => stripKnown (tail) u163)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u1136 : truth profile.values (Atom.cut 2 20 34) = false :=
    forceHead (sat_cut_right profile.values 2 20 34) (fun tail => stripKnown (tail) u163)
  have u1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    forceHead (sat_cut_right profile.values 2 24 34) (fun tail => stripKnown (tail) u163)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_left profile.values 1 3 12) (fun tail => stripKnown (tail) u68)
  have u609 : truth profile.values (Atom.cut 1 3 20) = false :=
    forceHead (sat_cut_left profile.values 1 3 20) (fun tail => stripKnown (tail) u68)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u743 : truth profile.values (Atom.cut 1 3 44) = false :=
    forceHead (sat_cut_left profile.values 1 3 44) (fun tail => stripKnown (tail) u68)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (stripKnown (step7826 profile) u1065) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1067) u1063) u1062) u1066) u1061)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u1142 : truth profile.values (Atom.pool 2 54) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7832 profile) u1137) u1139) u1136) u1138) u1135) (fun tail => stripKnown (tail) u1141)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (step7793 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u707) u706) u703) u704) u705)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (step7799 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u761) u759) u757) u758) u760)
  have u2189 : truth profile.values (Atom.bad 2 34 43) = false :=
    forceHead (sat_bad_pool profile.values 2 34 43) (fun tail => stripKnown (tail) u1068)
  have u2205 : truth profile.values (Atom.bad 2 2 51) = false :=
    forceHead (sat_bad_pool profile.values 2 2 51) (fun tail => stripKnown (tail) u1122)
  have u3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    forceHead (sat_bad_pool profile.values 2 35 51) (fun tail => stripKnown (tail) u1122)
  have u1782 : truth profile.values (Atom.bad 2 0 54) = false :=
    forceHead (sat_bad_pool profile.values 2 0 54) (fun tail => stripKnown (tail) u1142)
  have u1941 : truth profile.values (Atom.bad 2 36 54) = false :=
    forceHead (sat_bad_pool profile.values 2 36 54) (fun tail => stripKnown (tail) u1142)
  have u2190 : truth profile.values (Atom.bad 2 34 54) = false :=
    forceHead (sat_bad_pool profile.values 2 34 54) (fun tail => stripKnown (tail) u1142)
  have u2620 : truth profile.values (Atom.bad 1 9 43) = false :=
    forceHead (sat_bad_pool profile.values 1 9 43) (fun tail => stripKnown (tail) u710)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u2636 : truth profile.values (Atom.bad 1 33 51) = false :=
    forceHead (sat_bad_pool profile.values 1 33 51) (fun tail => stripKnown (tail) u764)
  have u74 : truth profile.values (Atom.value 1 9) = true :=
    forceHead (step8290 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1594) u2620) u2190) u1941) u3188) u2205) u2189) u743) u609) u583) u1172) u1091) u1101) u734) u733) inv131) inv130) inv27)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 11 (by decide)) u74) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 13 (by decide)) u74) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 25 (by decide)) u74) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 41 (by decide)) u74) (fun tail => tail)
  have u2403 : truth profile.values (Atom.bad 1 9 63) = false :=
    forceHead (sat_bad_own profile.values 1 9 63) (fun tail => stripKnown (tail) u74)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = false :=
    forceHead (sat_bad_own profile.values 1 11 63) (fun tail => stripKnown (tail) u76)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = false :=
    forceHead (sat_bad_own profile.values 1 13 63) (fun tail => stripKnown (tail) u78)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = false :=
    forceHead (sat_bad_own profile.values 1 41 63) (fun tail => stripKnown (tail) u106)
  have u2600 : truth profile.values (Atom.bad 1 41 59) = false :=
    forceHead (sat_bad_own profile.values 1 41 59) (fun tail => stripKnown (tail) u106)
  have u2402 : truth profile.values (Atom.bad 0 54 63) = true :=
    forceHead (stripKnown (step7914 profile) u1782) (fun tail => stripKnown (tail) u2403)
  have u2694 : truth profile.values (Atom.bad 0 52 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 31) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2695) u1392) u1391)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 697) u2853) u2854) u2695) (fun tail => tail)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = true :=
    forceHead (step7920 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u2495)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) u1768) u1767)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 271) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2405) u1778) u1777)
  have u2598 : truth profile.values (Atom.bad 0 18 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 289) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2599) u2600) u2601) u1929) u1928)
  have u55 : truth profile.values (Atom.value 0 54) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 54 63) u2402) (fun tail => tail)
  have u53 : truth profile.values (Atom.value 0 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 52 63) u2694) (fun tail => tail)
  have u181 : truth profile.values (Atom.value 2 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 52 63) u1547) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 50 63) u2494) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 22 63) u2404) (fun tail => tail)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 18 59) u2598) (fun tail => tail)
  have u514 : truth profile.values (Atom.cut 0 8 54) = false :=
    forceHead (sat_cut_right profile.values 0 8 54) (fun tail => stripKnown (tail) u55)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u513 : truth profile.values (Atom.cut 0 10 52) = false :=
    forceHead (sat_cut_right profile.values 0 10 52) (fun tail => stripKnown (tail) u53)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 52 (by decide)) (fun tail => stripKnown (tail) u181)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u512 : truth profile.values (Atom.cut 0 12 50) = false :=
    forceHead (sat_cut_right profile.values 0 12 50) (fun tail => stripKnown (tail) u51)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u506 : truth profile.values (Atom.cut 0 24 38) = false :=
    forceHead (sat_cut_right profile.values 0 24 38) (fun tail => stripKnown (tail) u39)
  have u288 : truth profile.values (Atom.cut 0 8 22) = false :=
    forceHead (sat_cut_right profile.values 0 8 22) (fun tail => stripKnown (tail) u23)
  have u507 : truth profile.values (Atom.cut 0 22 40) = false :=
    forceHead (sat_cut_left profile.values 0 22 40) (fun tail => stripKnown (tail) u23)
  have u286 : truth profile.values (Atom.cut 0 12 18) = false :=
    forceHead (sat_cut_right profile.values 0 12 18) (fun tail => stripKnown (tail) u19)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_left profile.values 0 18 33) (fun tail => stripKnown (tail) u19)
  have u509 : truth profile.values (Atom.cut 0 18 44) = false :=
    forceHead (sat_cut_left profile.values 0 18 44) (fun tail => stripKnown (tail) u19)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 36 (by decide)) (fun tail => stripKnown (tail) u37)
  have u505 : truth profile.values (Atom.cut 0 26 36) = false :=
    forceHead (sat_cut_right profile.values 0 26 36) (fun tail => stripKnown (tail) u37)
  have u511 : truth profile.values (Atom.cut 0 14 48) = false :=
    forceHead (sat_cut_right profile.values 0 14 48) (fun tail => stripKnown (tail) u49)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_right profile.values 2 10 20) (fun tail => stripKnown (tail) u149)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_right profile.values 0 17 34) (fun tail => stripKnown (tail) u35)
  have u504 : truth profile.values (Atom.cut 0 28 34) = false :=
    forceHead (sat_cut_right profile.values 0 28 34) (fun tail => stripKnown (tail) u35)
  have u289 : truth profile.values (Atom.cut 0 6 24) = false :=
    forceHead (sat_cut_left profile.values 0 6 24) (fun tail => stripKnown (tail) u7)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) u7)
  have u515 : truth profile.values (Atom.cut 0 6 56) = false :=
    forceHead (sat_cut_left profile.values 0 6 56) (fun tail => stripKnown (tail) u7)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) u33)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u503 : truth profile.values (Atom.cut 0 30 32) = false :=
    forceHead (sat_cut_right profile.values 0 30 32) (fun tail => stripKnown (tail) u33)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (sat_pool profile.values 0 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u399) u400) u401) u402) u403) u404) u405)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (sat_pool profile.values 0 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u285) u286) u287) u288) u289) u290) u291)
  have u518 : truth profile.values (Atom.pool 0 62) = false :=
    forceHead (sat_pool profile.values 0 62) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u503) u504) u505) u506) u507) u508) u509) u510) u511) u512) u513) u514) u515) u516) u517)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_pool profile.values 0 38 39) (fun tail => stripKnown (tail) u334)
  have u2634 : truth profile.values (Atom.bad 0 18 51) = false :=
    forceHead (sat_bad_pool profile.values 0 18 51) (fun tail => stripKnown (tail) u406)
  have u2635 : truth profile.values (Atom.bad 0 18 30) = false :=
    forceHead (sat_bad_pool profile.values 0 18 30) (fun tail => stripKnown (tail) u292)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = false :=
    forceHead (sat_bad_pool profile.values 0 38 62) (fun tail => stripKnown (tail) u518)
  have u2037 : truth profile.values (Atom.bad 2 12 30) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 316) u2634) u2635) u2636) u2637) (fun tail => stripKnown (tail) u2036)
  have u1899 : truth profile.values (Atom.bad 2 24 62) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 217) u2454) u2455) u2456) u2457) (fun tail => stripKnown (tail) u1898)
  have u1008 : truth profile.values (Atom.pool 2 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 12 30) u2037) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 62) u1899) (fun tail => tail)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = true :=
    forceHead (stripKnown (stripKnown (step7819 profile) u1008) u1003) (fun tail => stripKnown (stripKnown (tail) u1001) u1007)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 6 24) u1005) u153

theorem step8292 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 9), false), ((Atom.value 0 28), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv74 : truth profile.values (Atom.value 1 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 9), false)) (List.Mem.head _) h)
  have inv29 : truth profile.values (Atom.value 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u715 : truth profile.values (Atom.cut 1 13 32) = false :=
    forceHead (step8231 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u1139 : truth profile.values (Atom.cut 2 6 48) = false :=
    forceHead (step8105 profile) (fun tail => tail)
  have u1135 : truth profile.values (Atom.cut 2 22 32) = false :=
    forceHead (step8158 profile) (fun tail => tail)
  have u1138 : truth profile.values (Atom.cut 2 16 38) = false :=
    forceHead (step8131 profile) (fun tail => tail)
  have u1151 : truth profile.values (Atom.cut 2 7 48) = false :=
    forceHead (step8106 profile) (fun tail => tail)
  have u1150 : truth profile.values (Atom.cut 2 16 39) = false :=
    forceHead (step8132 profile) (fun tail => tail)
  have u1143 : truth profile.values (Atom.cut 2 23 32) = false :=
    forceHead (step8159 profile) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) inv29)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) inv29)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = false :=
    forceHead (sat_bad_pool profile.values 0 0 29) (fun tail => stripKnown (tail) u284)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) u3)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (sat_cut_right profile.values 0 10 16) (fun tail => stripKnown (tail) u17)
  have u262 : truth profile.values (Atom.cut 0 8 18) = false :=
    forceHead (sat_cut_left profile.values 0 8 18) (fun tail => stripKnown (tail) u9)
  have u264 : truth profile.values (Atom.pool 0 26) = false :=
    forceHead (sat_pool profile.values 0 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u261) u262) u263)
  have u2527 : truth profile.values (Atom.bad 0 18 26) = false :=
    forceHead (sat_bad_pool profile.values 0 18 26) (fun tail => stripKnown (tail) u264)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_left profile.values 0 1 24) (fun tail => stripKnown (tail) u2)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (sat_cut_right profile.values 0 9 16) (fun tail => stripKnown (tail) u17)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (sat_cut_left profile.values 0 8 17) (fun tail => stripKnown (tail) u9)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (sat_pool profile.values 0 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u257) u258) u259)
  have u3002 : truth profile.values (Atom.bad 0 16 25) = false :=
    forceHead (sat_bad_pool profile.values 0 16 25) (fun tail => stripKnown (tail) u260)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_left profile.values 0 2 20) (fun tail => stripKnown (tail) u3)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_left profile.values 0 4 18) (fun tail => stripKnown (tail) u5)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_right profile.values 0 6 16) (fun tail => stripKnown (tail) u17)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (sat_pool profile.values 0 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u243) u244) u245)
  have u2599 : truth profile.values (Atom.bad 0 18 22) = false :=
    forceHead (sat_bad_pool profile.values 0 18 22) (fun tail => stripKnown (tail) u246)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (sat_cut_left profile.values 0 16 36) (fun tail => stripKnown (tail) u17)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_left profile.values 0 20 32) (fun tail => stripKnown (tail) u21)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u2854 : truth profile.values (Atom.bad 0 0 52) = false :=
    forceHead (sat_bad_pool profile.values 0 0 52) (fun tail => stripKnown (tail) u410)
  have u434 : truth profile.values (Atom.cut 0 16 39) = false :=
    forceHead (sat_cut_left profile.values 0 16 39) (fun tail => stripKnown (tail) u17)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (sat_cut_left profile.values 0 16 38) (fun tail => stripKnown (tail) u17)
  have u438 : truth profile.values (Atom.cut 0 4 51) = false :=
    forceHead (sat_cut_left profile.values 0 4 51) (fun tail => stripKnown (tail) u5)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u430 : truth profile.values (Atom.cut 0 20 35) = false :=
    forceHead (sat_cut_left profile.values 0 20 35) (fun tail => stripKnown (tail) u21)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_right profile.values 2 9 36) (fun tail => stripKnown (tail) u165)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u3152 : truth profile.values (Atom.bad 2 37 45) = false :=
    forceHead (sat_bad_pool profile.values 2 37 45) (fun tail => stripKnown (tail) u1080)
  have u1928 : truth profile.values (Atom.bad 2 4 45) = false :=
    forceHead (sat_bad_pool profile.values 2 4 45) (fun tail => stripKnown (tail) u1080)
  have u1147 : truth profile.values (Atom.cut 2 19 36) = false :=
    forceHead (sat_cut_right profile.values 2 19 36) (fun tail => stripKnown (tail) u165)
  have u1137 : truth profile.values (Atom.cut 2 18 36) = false :=
    forceHead (sat_cut_right profile.values 2 18 36) (fun tail => stripKnown (tail) u165)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1144 : truth profile.values (Atom.cut 2 22 33) = false :=
    forceHead (sat_cut_right profile.values 2 22 33) (fun tail => stripKnown (tail) u162)
  have u1153 : truth profile.values (Atom.cut 2 5 50) = false :=
    forceHead (sat_cut_left profile.values 2 5 50) (fun tail => stripKnown (tail) u134)
  have u1148 : truth profile.values (Atom.cut 2 18 37) = false :=
    forceHead (sat_cut_right profile.values 2 18 37) (fun tail => stripKnown (tail) u166)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u720 : truth profile.values (Atom.cut 1 4 41) = false :=
    forceHead (sat_cut_left profile.values 1 4 41) (fun tail => stripKnown (tail) u69)
  have u719 : truth profile.values (Atom.cut 1 5 40) = false :=
    forceHead (sat_cut_left profile.values 1 5 40) (fun tail => stripKnown (tail) u70)
  have u718 : truth profile.values (Atom.cut 1 8 37) = false :=
    forceHead (sat_cut_left profile.values 1 8 37) (fun tail => stripKnown (tail) u73)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u717 : truth profile.values (Atom.cut 1 9 36) = false :=
    forceHead (sat_cut_right profile.values 1 9 36) (fun tail => stripKnown (tail) u101)
  have u716 : truth profile.values (Atom.cut 1 12 33) = false :=
    forceHead (sat_cut_right profile.values 1 12 33) (fun tail => stripKnown (tail) u98)
  have u722 : truth profile.values (Atom.pool 1 45) = false :=
    forceHead (step7794 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u720) u715) u716) u718) u717) u719)
  have u2601 : truth profile.values (Atom.bad 1 41 45) = false :=
    forceHead (sat_bad_pool profile.values 1 41 45) (fun tail => stripKnown (tail) u722)
  have u2123 : truth profile.values (Atom.bad 1 8 45) = false :=
    forceHead (sat_bad_pool profile.values 1 8 45) (fun tail => stripKnown (tail) u722)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_left profile.values 2 2 20) (fun tail => stripKnown (tail) inv131)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (step7813 profile) (fun tail => stripKnown (stripKnown (tail) u959) u961)
  have u1929 : truth profile.values (Atom.bad 2 4 22) = false :=
    forceHead (sat_bad_pool profile.values 2 4 22) (fun tail => stripKnown (tail) u962)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) inv130)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) inv131)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (stripKnown (step7810 profile) u925) (fun tail => stripKnown (tail) u924)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = false :=
    forceHead (sat_bad_pool profile.values 2 0 11) (fun tail => stripKnown (tail) u926)
  have u1156 : truth profile.values (Atom.cut 2 2 53) = false :=
    forceHead (sat_cut_left profile.values 2 2 53) (fun tail => stripKnown (tail) inv131)
  have u1141 : truth profile.values (Atom.cut 2 2 52) = false :=
    forceHead (sat_cut_left profile.values 2 2 52) (fun tail => stripKnown (tail) inv131)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) inv130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1157 : truth profile.values (Atom.cut 2 1 54) = false :=
    forceHead (sat_cut_left profile.values 2 1 54) (fun tail => stripKnown (tail) inv130)
  have u2124 : truth profile.values (Atom.bad 1 8 26) = false :=
    forceHead (sat_bad_pool profile.values 1 8 26) (fun tail => stripKnown (tail) u622)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (step7781 profile) (fun tail => stripKnown (stripKnown (tail) u615) u616)
  have u2421 : truth profile.values (Atom.bad 1 9 25) = false :=
    forceHead (sat_bad_pool profile.values 1 9 25) (fun tail => stripKnown (tail) u618)
  have u311 : truth profile.values (Atom.cut 0 2 32) = false :=
    forceHead (sat_cut_left profile.values 0 2 32) (fun tail => stripKnown (tail) u3)
  have u312 : truth profile.values (Atom.pool 0 34) = false :=
    forceHead (sat_pool profile.values 0 34) (fun tail => stripKnown (tail) u311)
  have u2955 : truth profile.values (Atom.bad 0 0 34) = false :=
    forceHead (sat_bad_pool profile.values 0 0 34) (fun tail => stripKnown (tail) u312)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (sat_cut_left profile.values 0 2 9) (fun tail => stripKnown (tail) u3)
  have u207 : truth profile.values (Atom.cut 0 3 8) = false :=
    forceHead (sat_cut_left profile.values 0 3 8) (fun tail => stripKnown (tail) u4)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (sat_cut_left profile.values 0 1 10) (fun tail => stripKnown (tail) u2)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (sat_pool profile.values 0 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u207) u208) u209)
  have u2853 : truth profile.values (Atom.bad 0 0 11) = false :=
    forceHead (sat_bad_pool profile.values 0 0 11) (fun tail => stripKnown (tail) u210)
  have u440 : truth profile.values (Atom.cut 0 2 53) = false :=
    forceHead (sat_cut_left profile.values 0 2 53) (fun tail => stripKnown (tail) u3)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (sat_cut_left profile.values 0 2 52) (fun tail => stripKnown (tail) u3)
  have u441 : truth profile.values (Atom.cut 0 1 54) = false :=
    forceHead (sat_cut_left profile.values 0 1 54) (fun tail => stripKnown (tail) u2)
  have u439 : truth profile.values (Atom.cut 0 3 52) = false :=
    forceHead (sat_cut_left profile.values 0 3 52) (fun tail => stripKnown (tail) u4)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 11 (by decide)) inv74) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 13 (by decide)) inv74) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 25 (by decide)) inv74) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 41 (by decide)) inv74) (fun tail => tail)
  have u2420 : truth profile.values (Atom.bad 1 9 47) = false :=
    forceHead (sat_bad_own profile.values 1 9 47) (fun tail => stripKnown (tail) inv74)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = false :=
    forceHead (sat_bad_own profile.values 1 11 63) (fun tail => stripKnown (tail) u76)
  have u94 : truth profile.values (Atom.value 1 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 13 29 (by decide)) u78) (fun tail => tail)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = false :=
    forceHead (sat_bad_own profile.values 1 13 63) (fun tail => stripKnown (tail) u78)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = false :=
    forceHead (sat_bad_own profile.values 1 41 63) (fun tail => stripKnown (tail) u106)
  have u2600 : truth profile.values (Atom.bad 1 41 59) = false :=
    forceHead (sat_bad_own profile.values 1 41 59) (fun tail => stripKnown (tail) u106)
  have u2694 : truth profile.values (Atom.bad 0 52 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 31) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2695) u1392) u1391)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 697) u2853) u2854) u2695) (fun tail => tail)
  have u2503 : truth profile.values (Atom.bad 1 29 63) = false :=
    forceHead (sat_bad_own profile.values 1 29 63) (fun tail => stripKnown (tail) u94)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = true :=
    forceHead (step7920 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u2495)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) u1768) u1767)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 271) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2405) u1778) u1777)
  have u2598 : truth profile.values (Atom.bad 0 18 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 289) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2599) u2600) u2601) u1929) u1928)
  have u53 : truth profile.values (Atom.value 0 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 52 63) u2694) (fun tail => tail)
  have u181 : truth profile.values (Atom.value 2 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 52 63) u1547) (fun tail => tail)
  have u2076 : truth profile.values (Atom.bad 2 34 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 610) u2954) u2955) u2503) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 50 63) u2494) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 22 63) u2404) (fun tail => tail)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 18 59) u2598) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 52 (by decide)) (fun tail => stripKnown (tail) u181)
  have u1155 : truth profile.values (Atom.cut 2 3 52) = false :=
    forceHead (sat_cut_right profile.values 2 3 52) (fun tail => stripKnown (tail) u181)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 34 63) u2076) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u437 : truth profile.values (Atom.cut 0 5 50) = false :=
    forceHead (sat_cut_right profile.values 0 5 50) (fun tail => stripKnown (tail) u51)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u433 : truth profile.values (Atom.cut 0 17 38) = false :=
    forceHead (sat_cut_right profile.values 0 17 38) (fun tail => stripKnown (tail) u39)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_left profile.values 0 22 32) (fun tail => stripKnown (tail) u23)
  have u428 : truth profile.values (Atom.cut 0 22 33) = false :=
    forceHead (sat_cut_left profile.values 0 22 33) (fun tail => stripKnown (tail) u23)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (sat_cut_left profile.values 0 18 36) (fun tail => stripKnown (tail) u19)
  have u432 : truth profile.values (Atom.cut 0 18 37) = false :=
    forceHead (sat_cut_left profile.values 0 18 37) (fun tail => stripKnown (tail) u19)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 36 (by decide)) (fun tail => stripKnown (tail) u37)
  have u431 : truth profile.values (Atom.cut 0 19 36) = false :=
    forceHead (sat_cut_right profile.values 0 19 36) (fun tail => stripKnown (tail) u37)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_right profile.values 0 6 48) (fun tail => stripKnown (tail) u49)
  have u435 : truth profile.values (Atom.cut 0 7 48) = false :=
    forceHead (sat_cut_right profile.values 0 7 48) (fun tail => stripKnown (tail) u49)
  have u1136 : truth profile.values (Atom.cut 2 20 34) = false :=
    forceHead (sat_cut_left profile.values 2 20 34) (fun tail => stripKnown (tail) u149)
  have u1146 : truth profile.values (Atom.cut 2 20 35) = false :=
    forceHead (sat_cut_left profile.values 2 20 35) (fun tail => stripKnown (tail) u149)
  have u1145 : truth profile.values (Atom.cut 2 21 34) = false :=
    forceHead (sat_cut_right profile.values 2 21 34) (fun tail => stripKnown (tail) u163)
  have u429 : truth profile.values (Atom.cut 0 21 34) = false :=
    forceHead (sat_cut_right profile.values 0 21 34) (fun tail => stripKnown (tail) u35)
  have u436 : truth profile.values (Atom.cut 0 6 49) = false :=
    forceHead (sat_cut_left profile.values 0 6 49) (fun tail => stripKnown (tail) u7)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u427 : truth profile.values (Atom.cut 0 23 32) = false :=
    forceHead (sat_cut_right profile.values 0 23 32) (fun tail => stripKnown (tail) u33)
  have u1142 : truth profile.values (Atom.pool 2 54) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7832 profile) u1137) u1139) u1136) u1138) u1135) (fun tail => stripKnown (tail) u1141)
  have u442 : truth profile.values (Atom.pool 0 55) = false :=
    forceHead (sat_pool profile.values 0 55) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u427) u428) u429) u430) u431) u432) u433) u434) u435) u436) u437) u438) u439) u440) u441)
  have u3003 : truth profile.values (Atom.bad 0 16 54) = false :=
    forceHead (sat_bad_pool profile.values 0 16 54) (fun tail => stripKnown (tail) u426)
  have u2296 : truth profile.values (Atom.bad 2 38 54) = false :=
    forceHead (sat_bad_pool profile.values 2 38 54) (fun tail => stripKnown (tail) u1142)
  have u2526 : truth profile.values (Atom.bad 0 18 55) = false :=
    forceHead (sat_bad_pool profile.values 0 18 55) (fun tail => stripKnown (tail) u442)
  have u2295 : truth profile.values (Atom.bad 2 38 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 538) u3002) u3003) u2421) u2420) u2296) (fun tail => tail)
  have u3151 : truth profile.values (Atom.bad 2 37 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 533) u2527) u2526) u2124) u2123) (fun tail => stripKnown (tail) u3152)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 38 47) u2295) (fun tail => tail)
  have u1158 : truth profile.values (Atom.pool 2 55) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 37 55) u3151) (fun tail => tail)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 38 (by decide)) (fun tail => stripKnown (tail) u167)
  have u1149 : truth profile.values (Atom.cut 2 17 38) = false :=
    forceHead (sat_cut_right profile.values 2 17 38) (fun tail => stripKnown (tail) u167)
  have u1152 : truth profile.values (Atom.cut 2 6 49) = false :=
    forceHead (sat_cut_left profile.values 2 6 49) (fun tail => stripKnown (tail) u135)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7833 profile) u1158) u1148) u1149) u1143) u1146) u1153) u1156) u1145) u1150) u1151) u1144) u1147) u1152) u1155) u1157

theorem step8294 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 22 63), true), ((Atom.cut 0 9 48), true), ((Atom.bad 0 0 41), true), ((Atom.cut 0 25 32), true), ((Atom.cut 0 11 32), true), ((Atom.cut 1 9 48), true), ((Atom.cut 0 8 49), true), ((Atom.cut 0 8 35), true), ((Atom.bad 0 24 30), true), ((Atom.bad 0 10 30), true), ((Atom.cut 0 24 33), true), ((Atom.cut 1 9 34), true), ((Atom.bad 0 0 22), true), ((Atom.cut 0 16 41), true), ((Atom.bad 2 20 53), true), ((Atom.bad 2 6 39), true), ((Atom.bad 1 33 53), true), ((Atom.bad 1 0 22), true), ((Atom.bad 1 33 39), true), ((Atom.cut 1 10 33), true), ((Atom.cut 2 2 28), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv2299 : truth profile.values (Atom.bad 2 22 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 22 63), true)) (List.Mem.head _) h)
  have inv451 : truth profile.values (Atom.cut 0 9 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 48), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3012 : truth profile.values (Atom.bad 0 0 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv447 : truth profile.values (Atom.cut 0 25 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 25 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv345 : truth profile.values (Atom.cut 0 11 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 11 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv809 : truth profile.values (Atom.cut 1 9 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv452 : truth profile.values (Atom.cut 0 8 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv348 : truth profile.values (Atom.cut 0 8 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2983 : truth profile.values (Atom.bad 0 24 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 24 30), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv2587 : truth profile.values (Atom.bad 0 10 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 10 30), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv448 : truth profile.values (Atom.cut 0 24 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 24 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv705 : truth profile.values (Atom.cut 1 9 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv3013 : truth profile.values (Atom.bad 0 0 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv450 : truth profile.values (Atom.cut 0 16 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv2000 : truth profile.values (Atom.bad 2 20 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv2321 : truth profile.values (Atom.bad 2 6 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 6 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv2589 : truth profile.values (Atom.bad 1 33 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 33 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv2298 : truth profile.values (Atom.bad 1 0 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have inv2460 : truth profile.values (Atom.bad 1 33 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 33 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) h)
  have inv704 : truth profile.values (Atom.cut 1 10 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) h)
  have inv1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) h)
  have u695 : truth profile.values (Atom.cut 1 9 32) = false :=
    forceHead (step8227 profile) (fun tail => tail)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (step8229 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (step8123 profile) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u696 : truth profile.values (Atom.cut 1 8 33) = false :=
    forceHead (sat_cut_left profile.values 1 8 33) (fun tail => stripKnown (tail) u73)
  have u698 : truth profile.values (Atom.pool 1 41) = false :=
    forceHead (step7791 profile) (fun tail => stripKnown (stripKnown (tail) u695) u696)
  have u2297 : truth profile.values (Atom.bad 1 0 41) = false :=
    forceHead (sat_bad_pool profile.values 1 0 41) (fun tail => stripKnown (tail) u698)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_left profile.values 1 8 35) (fun tail => stripKnown (tail) u73)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_left profile.values 1 24 33) (fun tail => stripKnown (tail) u89)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) u81)
  have u350 : truth profile.values (Atom.cut 0 2 41) = false :=
    forceHead (sat_cut_left profile.values 0 2 41) (fun tail => stripKnown (tail) u3)
  have u453 : truth profile.values (Atom.cut 0 1 56) = false :=
    forceHead (sat_cut_left profile.values 0 1 56) (fun tail => stripKnown (tail) u2)
  have u351 : truth profile.values (Atom.cut 0 1 42) = false :=
    forceHead (sat_cut_left profile.values 0 1 42) (fun tail => stripKnown (tail) u2)
  have u349 : truth profile.values (Atom.cut 0 3 40) = false :=
    forceHead (sat_cut_left profile.values 0 3 40) (fun tail => stripKnown (tail) u4)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 457) inv3012) inv3013) (fun tail => stripKnown (tail) inv2299)
  have u1775 : truth profile.values (Atom.bad 0 41 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 186) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2297) inv2298) inv2299)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 63) u2405) (fun tail => tail)
  have u42 : truth profile.values (Atom.value 0 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 41 63) u1775) (fun tail => tail)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 41 (by decide)) (fun tail => stripKnown (tail) u42)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 41 (by decide)) (fun tail => stripKnown (tail) u42)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 41 (by decide)) (fun tail => stripKnown (tail) u42)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_right profile.values 1 3 40) (fun tail => stripKnown (tail) u105)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_right profile.values 1 17 40) (fun tail => stripKnown (tail) u105)
  have u347 : truth profile.values (Atom.cut 0 9 34) = false :=
    forceHead (sat_cut_left profile.values 0 9 34) (fun tail => stripKnown (tail) u10)
  have u346 : truth profile.values (Atom.cut 0 10 33) = false :=
    forceHead (sat_cut_right profile.values 0 10 33) (fun tail => stripKnown (tail) u34)
  have u449 : truth profile.values (Atom.cut 0 17 40) = false :=
    forceHead (sat_cut_right profile.values 0 17 40) (fun tail => stripKnown (tail) u41)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (step7793 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u707) u706) u703) inv704) inv705)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) u808) inv809) u810) u805)
  have u352 : truth profile.values (Atom.pool 0 43) = false :=
    forceHead (sat_pool profile.values 0 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv345) u346) u347) inv348) u349) u350) u351)
  have u454 : truth profile.values (Atom.pool 0 57) = false :=
    forceHead (sat_pool profile.values 0 57) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv447) inv448) u449) inv450) inv451) inv452) u453)
  have u2588 : truth profile.values (Atom.bad 1 33 43) = false :=
    forceHead (sat_bad_pool profile.values 1 33 43) (fun tail => stripKnown (tail) u710)
  have u2461 : truth profile.values (Atom.bad 1 33 57) = false :=
    forceHead (sat_bad_pool profile.values 1 33 57) (fun tail => stripKnown (tail) u812)
  have u2586 : truth profile.values (Atom.bad 0 10 43) = false :=
    forceHead (sat_bad_pool profile.values 0 10 43) (fun tail => stripKnown (tail) u352)
  have u2982 : truth profile.values (Atom.bad 0 24 57) = false :=
    forceHead (sat_bad_pool profile.values 0 24 57) (fun tail => stripKnown (tail) u454)
  have u2001 : truth profile.values (Atom.bad 2 20 30) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 424) u2586) inv2587) u2588) inv2589) (fun tail => stripKnown (tail) inv2000)
  have u2322 : truth profile.values (Atom.bad 2 6 30) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 268) u2982) inv2983) u2461) inv2460) (fun tail => stripKnown (tail) inv2321)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 20 30) u2001) (fun tail => tail)
  have u1008 : truth profile.values (Atom.pool 2 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 20 30) u2001) (fun tail => tail)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 6 30) u2322) (fun tail => tail)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_right profile.values 2 10 20) (fun tail => stripKnown (tail) u149)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = true :=
    forceHead (stripKnown (stripKnown (step7819 profile) u1008) u1003) (fun tail => stripKnown (stripKnown (tail) u1001) inv1007)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 6 24) u1005) u135

theorem step8295 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 58), true), ((Atom.bad 2 5 29), true), ((Atom.bad 2 5 23), true), ((Atom.bad 2 5 15), true), ((Atom.bad 2 4 54), true), ((Atom.cut 0 13 32), true), ((Atom.bad 0 24 29), true), ((Atom.bad 0 9 13), true), ((Atom.cut 0 8 37), true), ((Atom.cut 0 7 8), true), ((Atom.cut 0 12 33), true), ((Atom.value 1 34), true), ((Atom.cut 0 4 41), true), ((Atom.cut 0 4 11), true), ((Atom.bad 2 5 53), true), ((Atom.bad 2 5 45), true), ((Atom.bad 2 5 39), true), ((Atom.bad 1 48 53), true), ((Atom.bad 1 34 39), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv462 : truth profile.values (Atom.pool 0 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 58), true)) (List.Mem.head _) h)
  have inv3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 29), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3149 : truth profile.values (Atom.bad 2 5 23) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 23), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3139 : truth profile.values (Atom.bad 2 5 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1935 : truth profile.values (Atom.bad 2 4 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv357 : truth profile.values (Atom.cut 0 13 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 24 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1931 : truth profile.values (Atom.bad 0 9 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 9 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv360 : truth profile.values (Atom.cut 0 8 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv221 : truth profile.values (Atom.cut 0 7 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 7 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv358 : truth profile.values (Atom.cut 0 12 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 12 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv362 : truth profile.values (Atom.cut 0 4 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv224 : truth profile.values (Atom.cut 0 4 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 11), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv3140 : truth profile.values (Atom.bad 2 5 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv3150 : truth profile.values (Atom.bad 2 5 45) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 45), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv2149 : truth profile.values (Atom.bad 1 48 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 48 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have inv1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) h)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_left profile.values 1 24 34) (fun tail => stripKnown (tail) u89)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (sat_cut_left profile.values 0 2 13) (fun tail => stripKnown (tail) u3)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_left profile.values 0 3 12) (fun tail => stripKnown (tail) u4)
  have u2491 : truth profile.values (Atom.bad 0 10 58) = false :=
    forceHead (sat_bad_pool profile.values 0 10 58) (fun tail => stripKnown (tail) inv462)
  have u2932 : truth profile.values (Atom.bad 0 24 58) = false :=
    forceHead (sat_bad_pool profile.values 0 24 58) (fun tail => stripKnown (tail) inv462)
  have u2940 : truth profile.values (Atom.bad 0 40 58) = false :=
    forceHead (sat_bad_pool profile.values 0 40 58) (fun tail => stripKnown (tail) inv462)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 266) u2932) inv2931) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv1751) inv3154) inv3153)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 34 58) u1752) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7473 profile) (fun tail => stripKnown (stripKnown (tail) u820) inv99)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u1932 : truth profile.values (Atom.bad 1 50 59) = false :=
    forceHead (sat_bad_own profile.values 1 50 59) (fun tail => stripKnown (tail) u115)
  have u1933 : truth profile.values (Atom.bad 1 50 54) = false :=
    forceHead (sat_bad_own profile.values 1 50 54) (fun tail => stripKnown (tail) u115)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (step7873 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u1634)
  have u1930 : truth profile.values (Atom.bad 0 9 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7885 profile) inv1935) u1932) u1933) inv1931) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 9 59) u1930) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_right profile.values 0 6 9) (fun tail => stripKnown (tail) u10)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_left profile.values 0 9 36) (fun tail => stripKnown (tail) u10)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (sat_cut_left profile.values 0 5 10) (fun tail => stripKnown (tail) u6)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv221) u222) u223) inv224) u225) u226) u227)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv357) inv358) u359) inv360) u361) inv362) u363)
  have u2490 : truth profile.values (Atom.bad 0 10 15) = false :=
    forceHead (sat_bad_pool profile.values 0 10 15) (fun tail => stripKnown (tail) u228)
  have u2939 : truth profile.values (Atom.bad 0 40 45) = false :=
    forceHead (sat_bad_pool profile.values 0 40 45) (fun tail => stripKnown (tail) u364)
  have u2150 : truth profile.values (Atom.bad 1 48 58) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 344) u2491) u2490) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2149) inv3139) inv3140)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 58) u2150) (fun tail => tail)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_right profile.values 1 10 48) (fun tail => stripKnown (tail) u113)
  have u815 : truth profile.values (Atom.cut 1 18 40) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7804 profile) u817) u820) u818) u814) u813) (fun tail => stripKnown (tail) u816)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 18 40) u815) (fun tail => tail)
  have u1739 : truth profile.values (Atom.bad 1 18 23) = false :=
    forceHead (sat_bad_own profile.values 1 18 23) (fun tail => stripKnown (tail) u83)
  have u1740 : truth profile.values (Atom.bad 1 18 58) = false :=
    forceHead (sat_bad_own profile.values 1 18 58) (fun tail => stripKnown (tail) u83)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 104) u2940) u2939) u1740) u1739) inv3150) inv3149

theorem step8296 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 48), true), ((Atom.pool 2 54), true), ((Atom.value 0 32), true), ((Atom.value 1 34), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv49 : truth profile.values (Atom.value 0 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 48), true)) (List.Mem.head _) h)
  have inv1142 : truth profile.values (Atom.pool 2 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 54), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u715 : truth profile.values (Atom.cut 1 13 32) = false :=
    forceHead (step8231 profile) (fun tail => tail)
  have u769 : truth profile.values (Atom.cut 1 21 32) = false :=
    forceHead (step8239 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (step8118 profile) (fun tail => tail)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (step8151 profile) (fun tail => tail)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u1941 : truth profile.values (Atom.bad 2 36 54) = false :=
    forceHead (sat_bad_pool profile.values 2 36 54) (fun tail => stripKnown (tail) inv1142)
  have u1935 : truth profile.values (Atom.bad 2 4 54) = false :=
    forceHead (sat_bad_pool profile.values 2 4 54) (fun tail => stripKnown (tail) inv1142)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_left profile.values 0 1 40) (fun tail => stripKnown (tail) u2)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8291 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv99) inv131) inv130) inv27)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u338 : truth profile.values (Atom.cut 0 8 33) = false :=
    forceHead (sat_cut_left profile.values 0 8 33) (fun tail => stripKnown (tail) u9)
  have u337 : truth profile.values (Atom.cut 0 9 32) = false :=
    forceHead (sat_cut_right profile.values 0 9 32) (fun tail => stripKnown (tail) inv33)
  have u340 : truth profile.values (Atom.pool 0 41) = false :=
    forceHead (sat_pool profile.values 0 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u337) u338) u339)
  have u3012 : truth profile.values (Atom.bad 0 0 41) = false :=
    forceHead (sat_bad_pool profile.values 0 0 41) (fun tail => stripKnown (tail) u340)
  have u455 : truth profile.values (Atom.cut 0 26 32) = false :=
    forceHead (sat_cut_right profile.values 0 26 32) (fun tail => stripKnown (tail) inv33)
  have u447 : truth profile.values (Atom.cut 0 25 32) = false :=
    forceHead (sat_cut_right profile.values 0 25 32) (fun tail => stripKnown (tail) inv33)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) inv33)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) inv33)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (step8292 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u29) inv131) inv130) inv27)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_left profile.values 1 9 48) (fun tail => stripKnown (tail) u74)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_left profile.values 1 9 18) (fun tail => stripKnown (tail) u74)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    forceHead (sat_bad_pool profile.values 0 24 29) (fun tail => stripKnown (tail) u284)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_right profile.values 0 5 8) (fun tail => stripKnown (tail) u9)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u1931 : truth profile.values (Atom.bad 0 9 13) = false :=
    forceHead (sat_bad_pool profile.values 0 9 13) (fun tail => stripKnown (tail) u216)
  have u460 : truth profile.values (Atom.cut 0 8 50) = false :=
    forceHead (sat_cut_left profile.values 0 8 50) (fun tail => stripKnown (tail) u9)
  have u452 : truth profile.values (Atom.cut 0 8 49) = false :=
    forceHead (sat_cut_left profile.values 0 8 49) (fun tail => stripKnown (tail) u9)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (sat_cut_left profile.values 0 8 37) (fun tail => stripKnown (tail) u9)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (sat_cut_left profile.values 0 8 35) (fun tail => stripKnown (tail) u9)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (sat_cut_right profile.values 0 7 8) (fun tail => stripKnown (tail) u9)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (stripKnown (step7286 profile) u29) (fun tail => tail)
  have u2983 : truth profile.values (Atom.bad 0 24 30) = false :=
    forceHead (sat_bad_pool profile.values 0 24 30) (fun tail => stripKnown (tail) u292)
  have u2587 : truth profile.values (Atom.bad 0 10 30) = false :=
    forceHead (sat_bad_pool profile.values 0 10 30) (fun tail => stripKnown (tail) u292)
  have u456 : truth profile.values (Atom.cut 0 24 34) = false :=
    forceHead (sat_cut_left profile.values 0 24 34) (fun tail => stripKnown (tail) u25)
  have u448 : truth profile.values (Atom.cut 0 24 33) = false :=
    forceHead (sat_cut_left profile.values 0 24 33) (fun tail => stripKnown (tail) u25)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_left profile.values 0 12 33) (fun tail => stripKnown (tail) u13)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) inv99)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_left profile.values 0 2 20) (fun tail => stripKnown (tail) u3)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_left profile.values 0 4 18) (fun tail => stripKnown (tail) u5)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_right profile.values 0 6 16) (fun tail => stripKnown (tail) u17)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (sat_pool profile.values 0 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u243) u244) u245)
  have u3013 : truth profile.values (Atom.bad 0 0 22) = false :=
    forceHead (sat_bad_pool profile.values 0 0 22) (fun tail => stripKnown (tail) u246)
  have u458 : truth profile.values (Atom.cut 0 16 42) = false :=
    forceHead (sat_cut_left profile.values 0 16 42) (fun tail => stripKnown (tail) u17)
  have u450 : truth profile.values (Atom.cut 0 16 41) = false :=
    forceHead (sat_cut_left profile.values 0 16 41) (fun tail => stripKnown (tail) u17)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_right profile.values 2 20 33) (fun tail => stripKnown (tail) u162)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_right profile.values 2 17 36) (fun tail => stripKnown (tail) u165)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (step7831 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1129) u1128) u1130) u1127) u1133) u1131)
  have u3140 : truth profile.values (Atom.bad 2 5 53) = false :=
    forceHead (sat_bad_pool profile.values 2 5 53) (fun tail => stripKnown (tail) u1134)
  have u2000 : truth profile.values (Atom.bad 2 20 53) = false :=
    forceHead (sat_bad_pool profile.values 2 20 53) (fun tail => stripKnown (tail) u1134)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_right profile.values 2 9 36) (fun tail => stripKnown (tail) u165)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u3150 : truth profile.values (Atom.bad 2 5 45) = false :=
    forceHead (sat_bad_pool profile.values 2 5 45) (fun tail => stripKnown (tail) u1080)
  have u1940 : truth profile.values (Atom.bad 2 36 45) = false :=
    forceHead (sat_bad_pool profile.values 2 36 45) (fun tail => stripKnown (tail) u1080)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_right profile.values 2 3 36) (fun tail => stripKnown (tail) u165)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    forceHead (sat_bad_pool profile.values 2 5 39) (fun tail => stripKnown (tail) u1050)
  have u2321 : truth profile.values (Atom.bad 2 6 39) = false :=
    forceHead (sat_bad_pool profile.values 2 6 39) (fun tail => stripKnown (tail) u1050)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_right profile.values 2 10 36) (fun tail => stripKnown (tail) u165)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_left profile.values 2 5 10) (fun tail => stripKnown (tail) u134)
  have u772 : truth profile.values (Atom.cut 1 16 37) = false :=
    forceHead (sat_cut_left profile.values 1 16 37) (fun tail => stripKnown (tail) u81)
  have u770 : truth profile.values (Atom.cut 1 20 33) = false :=
    forceHead (sat_cut_right profile.values 1 20 33) (fun tail => stripKnown (tail) u98)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u773 : truth profile.values (Atom.cut 1 5 48) = false :=
    forceHead (sat_cut_left profile.values 1 5 48) (fun tail => stripKnown (tail) u70)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u771 : truth profile.values (Atom.cut 1 17 36) = false :=
    forceHead (sat_cut_right profile.values 1 17 36) (fun tail => stripKnown (tail) u101)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u774 : truth profile.values (Atom.cut 1 4 49) = false :=
    forceHead (sat_cut_left profile.values 1 4 49) (fun tail => stripKnown (tail) u69)
  have u776 : truth profile.values (Atom.pool 1 53) = false :=
    forceHead (stripKnown (step7800 profile) u770) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u771) u773) u774) u769) u772)
  have u2589 : truth profile.values (Atom.bad 1 33 53) = false :=
    forceHead (sat_bad_pool profile.values 1 33 53) (fun tail => stripKnown (tail) u776)
  have u2149 : truth profile.values (Atom.bad 1 48 53) = false :=
    forceHead (sat_bad_pool profile.values 1 48 53) (fun tail => stripKnown (tail) u776)
  have u601 : truth profile.values (Atom.cut 1 6 16) = false :=
    forceHead (sat_cut_right profile.values 1 6 16) (fun tail => stripKnown (tail) u81)
  have u602 : truth profile.values (Atom.cut 1 4 18) = false :=
    forceHead (sat_cut_left profile.values 1 4 18) (fun tail => stripKnown (tail) u69)
  have u604 : truth profile.values (Atom.pool 1 22) = false :=
    forceHead (step7779 profile) (fun tail => stripKnown (stripKnown (tail) u602) u601)
  have u2298 : truth profile.values (Atom.bad 1 0 22) = false :=
    forceHead (sat_bad_pool profile.values 1 0 22) (fun tail => stripKnown (tail) u604)
  have u597 : truth profile.values (Atom.cut 1 5 16) = false :=
    forceHead (sat_cut_right profile.values 1 5 16) (fun tail => stripKnown (tail) u81)
  have u598 : truth profile.values (Atom.cut 1 4 17) = false :=
    forceHead (sat_cut_left profile.values 1 4 17) (fun tail => stripKnown (tail) u69)
  have u600 : truth profile.values (Atom.pool 1 21) = false :=
    forceHead (stripKnown (step7778 profile) u597) (fun tail => stripKnown (tail) u598)
  have u2573 : truth profile.values (Atom.bad 1 17 21) = false :=
    forceHead (sat_bad_pool profile.values 1 17 21) (fun tail => stripKnown (tail) u600)
  have u720 : truth profile.values (Atom.cut 1 4 41) = false :=
    forceHead (sat_cut_left profile.values 1 4 41) (fun tail => stripKnown (tail) u69)
  have u719 : truth profile.values (Atom.cut 1 5 40) = false :=
    forceHead (sat_cut_left profile.values 1 5 40) (fun tail => stripKnown (tail) u70)
  have u718 : truth profile.values (Atom.cut 1 8 37) = false :=
    forceHead (sat_cut_left profile.values 1 8 37) (fun tail => stripKnown (tail) u73)
  have u717 : truth profile.values (Atom.cut 1 9 36) = false :=
    forceHead (sat_cut_right profile.values 1 9 36) (fun tail => stripKnown (tail) u101)
  have u716 : truth profile.values (Atom.cut 1 12 33) = false :=
    forceHead (sat_cut_right profile.values 1 12 33) (fun tail => stripKnown (tail) u98)
  have u722 : truth profile.values (Atom.pool 1 45) = false :=
    forceHead (step7794 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u720) u715) u716) u718) u717) u719)
  have u2605 : truth profile.values (Atom.bad 1 9 45) = false :=
    forceHead (sat_bad_pool profile.values 1 9 45) (fun tail => stripKnown (tail) u722)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_left profile.values 1 5 34) (fun tail => stripKnown (tail) u70)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u2460 : truth profile.values (Atom.bad 1 33 39) = false :=
    forceHead (sat_bad_pool profile.values 1 33 39) (fun tail => stripKnown (tail) u692)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (sat_bad_pool profile.values 1 34 39) (fun tail => stripKnown (tail) u692)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_left profile.values 2 2 44) (fun tail => stripKnown (tail) inv131)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) inv131)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) inv131)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_left profile.values 2 2 13) (fun tail => stripKnown (tail) inv131)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1970 : truth profile.values (Atom.bad 2 4 21) = false :=
    forceHead (sat_bad_pool profile.values 2 4 21) (fun tail => stripKnown (tail) u958)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) inv130)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_left profile.values 2 1 14) (fun tail => stripKnown (tail) inv130)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_right profile.values 1 3 24) (fun tail => stripKnown (tail) u89)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) u81)
  have u461 : truth profile.values (Atom.cut 0 2 56) = false :=
    forceHead (sat_cut_left profile.values 0 2 56) (fun tail => stripKnown (tail) u3)
  have u451 : truth profile.values (Atom.cut 0 9 48) = false :=
    forceHead (sat_cut_right profile.values 0 9 48) (fun tail => stripKnown (tail) inv49)
  have u459 : truth profile.values (Atom.cut 0 10 48) = false :=
    forceHead (sat_cut_right profile.values 0 10 48) (fun tail => stripKnown (tail) inv49)
  have u2299 : truth profile.values (Atom.bad 2 22 63) = true :=
    forceHead (step8294 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u451) u3012) u447) u345) u809) u452) u348) u2983) u2587) u448) u705) u3013) u450) u2000) u2321) u2589) u2298) u2460) u704) u1007) inv27)
  have u151 : truth profile.values (Atom.value 2 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 22 63) u2299) (fun tail => tail)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 22 (by decide)) (fun tail => stripKnown (tail) u151)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 22 (by decide)) (fun tail => stripKnown (tail) u151)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_left profile.values 2 6 9) (fun tail => stripKnown (tail) u135)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_right profile.values 2 3 20) (fun tail => stripKnown (tail) u149)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_right profile.values 2 9 20) (fun tail => stripKnown (tail) u149)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7811 profile) u939) u938) u943) u942) (fun tail => tail)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7814 profile) u965) u964) u969) u968) u963) u967) (fun tail => tail)
  have u1088 : truth profile.values (Atom.pool 2 46) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (step7828 profile) u1083) u1085) u1087) (fun tail => stripKnown (tail) u1081)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) u995) u999) u993) u997) (fun tail => tail)
  have u3139 : truth profile.values (Atom.bad 2 5 15) = false :=
    forceHead (sat_bad_pool profile.values 2 5 15) (fun tail => stripKnown (tail) u944)
  have u3149 : truth profile.values (Atom.bad 2 5 23) = false :=
    forceHead (sat_bad_pool profile.values 2 5 23) (fun tail => stripKnown (tail) u970)
  have u1971 : truth profile.values (Atom.bad 2 4 46) = false :=
    forceHead (sat_bad_pool profile.values 2 4 46) (fun tail => stripKnown (tail) u1088)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (sat_bad_pool profile.values 2 5 29) (fun tail => stripKnown (tail) u1000)
  have u462 : truth profile.values (Atom.pool 0 58) = true :=
    forceHead (step8295 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3154) u3149) u3139) u1935) u357) u2931) u1931) u360) u221) u358) inv99) u362) u224) u3140) u3150) u3153) u2149) u1751) inv27)
  have u457 : truth profile.values (Atom.cut 0 18 40) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 58) u462) u455) u456) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u458) u459) u460) u461)
  have u19 : truth profile.values (Atom.value 0 18) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 18 40) u457) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 18 40) u457) (fun tail => tail)
  have u2602 : truth profile.values (Atom.bad 0 18 27) = false :=
    forceHead (sat_bad_own profile.values 0 18 27) (fun tail => stripKnown (tail) u19)
  have u2603 : truth profile.values (Atom.bad 0 18 54) = false :=
    forceHead (sat_bad_own profile.values 0 18 54) (fun tail => stripKnown (tail) u19)
  have u43 : truth profile.values (Atom.value 0 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 40 42 (by decide)) u41) (fun tail => tail)
  have u2604 : truth profile.values (Atom.bad 1 9 27) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 532) u2602) u2603) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2605) u1941) u1940)
  have u2570 : truth profile.values (Atom.bad 0 42 59) = false :=
    forceHead (sat_bad_own profile.values 0 42 59) (fun tail => stripKnown (tail) u43)
  have u2571 : truth profile.values (Atom.bad 0 42 46) = false :=
    forceHead (sat_bad_own profile.values 0 42 46) (fun tail => stripKnown (tail) u43)
  have u630 : truth profile.values (Atom.pool 1 27) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 9 27) u2604) (fun tail => tail)
  have u2572 : truth profile.values (Atom.bad 1 17 59) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 100) u2570) u2571) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2573) u1971) u1970)
  have u624 : truth profile.values (Atom.cut 1 10 17) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step7783 profile) u630) u627) u625) (fun tail => stripKnown (stripKnown (tail) u626) u623)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 17 59) u2572) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 10 17) u624) u82

theorem step8297 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 48), false), ((Atom.cut 1 6 9), true), ((Atom.value 1 5), true), ((Atom.cut 1 7 8), true)] := by
  classical
  by_contra hfalse
  have inv49 : truth profile.values (Atom.value 0 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 48), false)) (List.Mem.head _) h)
  have inv580 : truth profile.values (Atom.cut 1 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 9), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv70 : truth profile.values (Atom.value 1 5) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 5), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv579 : truth profile.values (Atom.cut 1 7 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (step8269 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) inv70)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_left profile.values 1 5 10) (fun tail => stripKnown (tail) inv70)
  have u50 : truth profile.values (Atom.value 0 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 48 49 (by decide)) inv49) (fun tail => tail)
  have u2786 : truth profile.values (Atom.bad 0 48 63) = false :=
    forceHead (sat_bad_own profile.values 0 48 63) (fun tail => stripKnown (tail) inv49)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    forceHead (sat_bad_own profile.values 0 49 63) (fun tail => stripKnown (tail) u50)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = true :=
    forceHead (stripKnown (step8000 profile) u2786) (fun tail => stripKnown (tail) u1294)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = true :=
    forceHead (stripKnown (step7881 profile) u1809) (fun tail => stripKnown (tail) u1807)
  have u586 : truth profile.values (Atom.pool 1 15) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 15) u1293) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 63) u1808) (fun tail => tail)
  have u583 : truth profile.values (Atom.cut 1 3 12) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7776 profile) u586) u582) u581) inv579) inv580) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) u79)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 3 12) u583) u77

theorem step8298 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 32), true), ((Atom.value 1 34), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.head _) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u769 : truth profile.values (Atom.cut 1 21 32) = false :=
    forceHead (step8239 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u1139 : truth profile.values (Atom.cut 2 6 48) = false :=
    forceHead (step8105 profile) (fun tail => tail)
  have u1135 : truth profile.values (Atom.cut 2 22 32) = false :=
    forceHead (step8158 profile) (fun tail => tail)
  have u1138 : truth profile.values (Atom.cut 2 16 38) = false :=
    forceHead (step8131 profile) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8291 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv99) inv131) inv130) inv27)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (step8292 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u29) inv131) inv130) inv27)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_right profile.values 1 6 9) (fun tail => stripKnown (tail) u74)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (step8297 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u580) u70) u579)
  have u451 : truth profile.values (Atom.cut 0 9 48) = false :=
    forceHead (sat_cut_right profile.values 0 9 48) (fun tail => stripKnown (tail) u49)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_left profile.values 1 9 48) (fun tail => stripKnown (tail) u74)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u452 : truth profile.values (Atom.cut 0 8 49) = false :=
    forceHead (sat_cut_left profile.values 0 8 49) (fun tail => stripKnown (tail) u9)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (sat_cut_left profile.values 0 8 35) (fun tail => stripKnown (tail) u9)
  have u338 : truth profile.values (Atom.cut 0 8 33) = false :=
    forceHead (sat_cut_left profile.values 0 8 33) (fun tail => stripKnown (tail) u9)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (stripKnown (step7286 profile) u29) (fun tail => tail)
  have u2983 : truth profile.values (Atom.bad 0 24 30) = false :=
    forceHead (sat_bad_pool profile.values 0 24 30) (fun tail => stripKnown (tail) u292)
  have u2587 : truth profile.values (Atom.bad 0 10 30) = false :=
    forceHead (sat_bad_pool profile.values 0 10 30) (fun tail => stripKnown (tail) u292)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u448 : truth profile.values (Atom.cut 0 24 33) = false :=
    forceHead (sat_cut_left profile.values 0 24 33) (fun tail => stripKnown (tail) u25)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) inv99)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_left profile.values 0 2 20) (fun tail => stripKnown (tail) u3)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_left profile.values 0 4 18) (fun tail => stripKnown (tail) u5)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_right profile.values 0 6 16) (fun tail => stripKnown (tail) u17)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (sat_pool profile.values 0 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u243) u244) u245)
  have u3013 : truth profile.values (Atom.bad 0 0 22) = false :=
    forceHead (sat_bad_pool profile.values 0 0 22) (fun tail => stripKnown (tail) u246)
  have u450 : truth profile.values (Atom.cut 0 16 41) = false :=
    forceHead (sat_cut_left profile.values 0 16 41) (fun tail => stripKnown (tail) u17)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_right profile.values 2 20 33) (fun tail => stripKnown (tail) u162)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_right profile.values 2 17 36) (fun tail => stripKnown (tail) u165)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (step7831 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1129) u1128) u1130) u1127) u1133) u1131)
  have u2000 : truth profile.values (Atom.bad 2 20 53) = false :=
    forceHead (sat_bad_pool profile.values 2 20 53) (fun tail => stripKnown (tail) u1134)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_right profile.values 2 3 36) (fun tail => stripKnown (tail) u165)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u2321 : truth profile.values (Atom.bad 2 6 39) = false :=
    forceHead (sat_bad_pool profile.values 2 6 39) (fun tail => stripKnown (tail) u1050)
  have u1137 : truth profile.values (Atom.cut 2 18 36) = false :=
    forceHead (sat_cut_right profile.values 2 18 36) (fun tail => stripKnown (tail) u165)
  have u772 : truth profile.values (Atom.cut 1 16 37) = false :=
    forceHead (sat_cut_left profile.values 1 16 37) (fun tail => stripKnown (tail) u81)
  have u770 : truth profile.values (Atom.cut 1 20 33) = false :=
    forceHead (sat_cut_right profile.values 1 20 33) (fun tail => stripKnown (tail) u98)
  have u773 : truth profile.values (Atom.cut 1 5 48) = false :=
    forceHead (sat_cut_left profile.values 1 5 48) (fun tail => stripKnown (tail) u70)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u771 : truth profile.values (Atom.cut 1 17 36) = false :=
    forceHead (sat_cut_right profile.values 1 17 36) (fun tail => stripKnown (tail) u101)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u774 : truth profile.values (Atom.cut 1 4 49) = false :=
    forceHead (sat_cut_left profile.values 1 4 49) (fun tail => stripKnown (tail) u69)
  have u776 : truth profile.values (Atom.pool 1 53) = false :=
    forceHead (stripKnown (step7800 profile) u770) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u771) u773) u774) u769) u772)
  have u2589 : truth profile.values (Atom.bad 1 33 53) = false :=
    forceHead (sat_bad_pool profile.values 1 33 53) (fun tail => stripKnown (tail) u776)
  have u601 : truth profile.values (Atom.cut 1 6 16) = false :=
    forceHead (sat_cut_right profile.values 1 6 16) (fun tail => stripKnown (tail) u81)
  have u602 : truth profile.values (Atom.cut 1 4 18) = false :=
    forceHead (sat_cut_left profile.values 1 4 18) (fun tail => stripKnown (tail) u69)
  have u604 : truth profile.values (Atom.pool 1 22) = false :=
    forceHead (step7779 profile) (fun tail => stripKnown (stripKnown (tail) u602) u601)
  have u2298 : truth profile.values (Atom.bad 1 0 22) = false :=
    forceHead (sat_bad_pool profile.values 1 0 22) (fun tail => stripKnown (tail) u604)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_left profile.values 1 5 34) (fun tail => stripKnown (tail) u70)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u2460 : truth profile.values (Atom.bad 1 33 39) = false :=
    forceHead (sat_bad_pool profile.values 1 33 39) (fun tail => stripKnown (tail) u692)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u1141 : truth profile.values (Atom.cut 2 2 52) = false :=
    forceHead (sat_cut_left profile.values 2 2 52) (fun tail => stripKnown (tail) inv131)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) inv131)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_left profile.values 0 1 40) (fun tail => stripKnown (tail) u2)
  have u337 : truth profile.values (Atom.cut 0 9 32) = false :=
    forceHead (sat_cut_right profile.values 0 9 32) (fun tail => stripKnown (tail) inv33)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) inv33)
  have u447 : truth profile.values (Atom.cut 0 25 32) = false :=
    forceHead (sat_cut_right profile.values 0 25 32) (fun tail => stripKnown (tail) inv33)
  have u340 : truth profile.values (Atom.pool 0 41) = false :=
    forceHead (sat_pool profile.values 0 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u337) u338) u339)
  have u3012 : truth profile.values (Atom.bad 0 0 41) = false :=
    forceHead (sat_bad_pool profile.values 0 0 41) (fun tail => stripKnown (tail) u340)
  have u1142 : truth profile.values (Atom.pool 2 54) = true :=
    forceHead (stripKnown (step8296 profile) u49) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv33) inv99) inv131) inv130) inv27)
  have u2299 : truth profile.values (Atom.bad 2 22 63) = true :=
    forceHead (step8294 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u451) u3012) u447) u345) u809) u452) u348) u2983) u2587) u448) u705) u3013) u450) u2000) u2321) u2589) u2298) u2460) u704) u1007) inv27)
  have u1136 : truth profile.values (Atom.cut 2 20 34) = true :=
    forceHead (stripKnown (stripKnown (step7832 profile) u1137) u1139) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1138) u1135) u1142) u1141)
  have u151 : truth profile.values (Atom.value 2 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 22 63) u2299) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 20 34) u1136) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 2 20 22 (by decide)) u149) u151

theorem step8299 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 34), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8291 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv99) inv131) inv130) inv27)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (step8292 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u29) inv131) inv130) inv27)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_right profile.values 1 6 9) (fun tail => stripKnown (tail) u74)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (step8297 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u580) u70) u579)
  have u33 : truth profile.values (Atom.value 0 32) = true :=
    forceHead (step8298 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv99) inv131) inv130) inv27)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 32 48 (by decide)) u33) u49

theorem step8300 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.head _) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    forceHead (step8164 profile) (fun tail => tail)
  have u1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    forceHead (step8137 profile) (fun tail => tail)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (step8284 profile) (fun tail => stripKnown (tail) inv27)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    forceHead (sat_bad_pool profile.values 0 0 28) (fun tail => stripKnown (tail) u276)
  have u2823 : truth profile.values (Atom.bad 0 24 28) = false :=
    forceHead (sat_bad_pool profile.values 0 24 28) (fun tail => stripKnown (tail) u276)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_left profile.values 1 8 34) (fun tail => stripKnown (tail) u73)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (step7792 profile) (fun tail => stripKnown (stripKnown (tail) u699) u700)
  have u1672 : truth profile.values (Atom.bad 1 10 42) = false :=
    forceHead (sat_bad_pool profile.values 1 10 42) (fun tail => stripKnown (tail) u702)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_right profile.values 1 3 24) (fun tail => stripKnown (tail) u89)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) u81)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (sat_cut_left profile.values 0 2 29) (fun tail => stripKnown (tail) u3)
  have u270 : truth profile.values (Atom.cut 0 2 25) = false :=
    forceHead (sat_cut_left profile.values 0 2 25) (fun tail => stripKnown (tail) u3)
  have u417 : truth profile.values (Atom.cut 0 1 52) = false :=
    forceHead (sat_cut_left profile.values 0 1 52) (fun tail => stripKnown (tail) u2)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u271 : truth profile.values (Atom.cut 0 1 26) = false :=
    forceHead (sat_cut_left profile.values 0 1 26) (fun tail => stripKnown (tail) u2)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_left profile.values 0 3 28) (fun tail => stripKnown (tail) u4)
  have u269 : truth profile.values (Atom.cut 0 3 24) = false :=
    forceHead (sat_cut_left profile.values 0 3 24) (fun tail => stripKnown (tail) u4)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u1674 : truth profile.values (Atom.bad 2 32 42) = false :=
    forceHead (sat_bad_pool profile.values 2 32 42) (fun tail => stripKnown (tail) u1060)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_left profile.values 1 5 34) (fun tail => stripKnown (tail) u70)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_right profile.values 1 4 33) (fun tail => stripKnown (tail) u98)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2748 : truth profile.values (Atom.bad 1 3 39) = false :=
    forceHead (sat_bad_pool profile.values 1 3 39) (fun tail => stripKnown (tail) u692)
  have u2752 : truth profile.values (Atom.bad 1 35 39) = false :=
    forceHead (sat_bad_pool profile.values 1 35 39) (fun tail => stripKnown (tail) u692)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_right profile.values 2 20 33) (fun tail => stripKnown (tail) u162)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_right profile.values 2 3 36) (fun tail => stripKnown (tail) u165)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_right profile.values 2 17 36) (fun tail => stripKnown (tail) u165)
  have u1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    forceHead (sat_cut_right profile.values 2 24 36) (fun tail => stripKnown (tail) u165)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (step7831 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1129) u1128) u1130) u1127) u1133) u1131)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = false :=
    forceHead (sat_bad_pool profile.values 2 4 39) (fun tail => stripKnown (tail) u1050)
  have u1570 : truth profile.values (Atom.bad 2 36 39) = false :=
    forceHead (sat_bad_pool profile.values 2 36 39) (fun tail => stripKnown (tail) u1050)
  have u1673 : truth profile.values (Atom.bad 2 32 53) = false :=
    forceHead (sat_bad_pool profile.values 2 32 53) (fun tail => stripKnown (tail) u1134)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step8285 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_right profile.values 0 11 20) (fun tail => stripKnown (tail) u21)
  have u412 : truth profile.values (Atom.cut 0 20 33) = false :=
    forceHead (sat_cut_left profile.values 0 20 33) (fun tail => stripKnown (tail) u21)
  have u481 : truth profile.values (Atom.cut 0 20 40) = false :=
    forceHead (sat_cut_left profile.values 0 20 40) (fun tail => stripKnown (tail) u21)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u416 : truth profile.values (Atom.cut 0 4 49) = false :=
    forceHead (sat_cut_left profile.values 0 4 49) (fun tail => stripKnown (tail) u5)
  have u485 : truth profile.values (Atom.cut 0 4 56) = false :=
    forceHead (sat_cut_left profile.values 0 4 56) (fun tail => stripKnown (tail) u5)
  have u265 : truth profile.values (Atom.cut 0 11 16) = false :=
    forceHead (sat_cut_right profile.values 0 11 16) (fun tail => stripKnown (tail) u17)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (sat_cut_right profile.values 0 15 16) (fun tail => stripKnown (tail) u17)
  have u414 : truth profile.values (Atom.cut 0 16 37) = false :=
    forceHead (sat_cut_left profile.values 0 16 37) (fun tail => stripKnown (tail) u17)
  have u482 : truth profile.values (Atom.cut 0 16 44) = false :=
    forceHead (sat_cut_left profile.values 0 16 44) (fun tail => stripKnown (tail) u17)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (step8299 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv131) inv130) inv27)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 35 (by decide)) u99) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 38 (by decide)) u99) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 42 (by decide)) u99) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 50 (by decide)) u99) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u2753 : truth profile.values (Atom.bad 1 35 59) = false :=
    forceHead (sat_bad_own profile.values 1 35 59) (fun tail => stripKnown (tail) u100)
  have u1766 : truth profile.values (Atom.bad 1 38 63) = false :=
    forceHead (sat_bad_own profile.values 1 38 63) (fun tail => stripKnown (tail) u103)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (stripKnown (step7930 profile) u1433) (fun tail => stripKnown (tail) u2669)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 481) u2869) u2870) u2669) (fun tail => tail)
  have u2822 : truth profile.values (Atom.bad 0 24 59) = true :=
    forceHead (stripKnown (step7950 profile) u1562) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2823) u2753) u2752)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 255) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1766) u1767) u1768)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 273) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1666) u1667) u1668)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (step7873 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u1634)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 28 63) u1608) (fun tail => tail)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 24 59) u2822) (fun tail => tail)
  have u26 : truth profile.values (Atom.value 0 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 25 63) u1765) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 21 63) u1665) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u479 : truth profile.values (Atom.cut 0 28 32) = false :=
    forceHead (sat_cut_left profile.values 0 28 32) (fun tail => stripKnown (tail) u29)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (step8292 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u29) inv131) inv130) inv27)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 24 (by decide)) (fun tail => stripKnown (tail) u25)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (sat_cut_right profile.values 0 7 24) (fun tail => stripKnown (tail) u25)
  have u480 : truth profile.values (Atom.cut 0 24 36) = false :=
    forceHead (sat_cut_left profile.values 0 24 36) (fun tail => stripKnown (tail) u25)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_right profile.values 0 6 25) (fun tail => stripKnown (tail) u26)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 21 (by decide)) (fun tail => stripKnown (tail) u22)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (sat_cut_right profile.values 0 10 21) (fun tail => stripKnown (tail) u22)
  have u411 : truth profile.values (Atom.cut 0 21 32) = false :=
    forceHead (sat_cut_left profile.values 0 21 32) (fun tail => stripKnown (tail) u22)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (sat_cut_left profile.values 0 13 18) (fun tail => stripKnown (tail) u14)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u483 : truth profile.values (Atom.cut 0 12 48) = false :=
    forceHead (sat_cut_left profile.values 0 12 48) (fun tail => stripKnown (tail) u13)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_left profile.values 1 9 18) (fun tail => stripKnown (tail) u74)
  have u1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    forceHead (sat_cut_left profile.values 2 20 40) (fun tail => stripKnown (tail) u149)
  have u268 : truth profile.values (Atom.cut 0 8 19) = false :=
    forceHead (sat_cut_left profile.values 0 8 19) (fun tail => stripKnown (tail) u9)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (sat_cut_left profile.values 0 8 23) (fun tail => stripKnown (tail) u9)
  have u484 : truth profile.values (Atom.cut 0 8 52) = false :=
    forceHead (sat_cut_left profile.values 0 8 52) (fun tail => stripKnown (tail) u9)
  have u267 : truth profile.values (Atom.cut 0 9 18) = false :=
    forceHead (sat_cut_left profile.values 0 9 18) (fun tail => stripKnown (tail) u10)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u266 : truth profile.values (Atom.cut 0 10 17) = false :=
    forceHead (sat_cut_right profile.values 0 10 17) (fun tail => stripKnown (tail) u18)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_right profile.values 0 14 17) (fun tail => stripKnown (tail) u18)
  have u413 : truth profile.values (Atom.cut 0 17 36) = false :=
    forceHead (sat_cut_left profile.values 0 17 36) (fun tail => stripKnown (tail) u18)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (sat_cut_left profile.values 0 5 26) (fun tail => stripKnown (tail) u6)
  have u415 : truth profile.values (Atom.cut 0 5 48) = false :=
    forceHead (sat_cut_left profile.values 0 5 48) (fun tail => stripKnown (tail) u6)
  have u308 : truth profile.values (Atom.pool 0 31) = false :=
    forceHead (sat_pool profile.values 0 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307)
  have u1202 : truth profile.values (Atom.pool 2 60) = false :=
    forceHead (step7838 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1197) u1198) u1196) u1195)
  have u486 : truth profile.values (Atom.pool 0 60) = false :=
    forceHead (sat_pool profile.values 0 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u479) u480) u481) u482) u483) u484) u485)
  have u272 : truth profile.values (Atom.pool 0 27) = false :=
    forceHead (sat_pool profile.values 0 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u265) u266) u267) u268) u269) u270) u271)
  have u418 : truth profile.values (Atom.pool 0 53) = false :=
    forceHead (sat_pool profile.values 0 53) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u411) u412) u413) u414) u415) u416) u417)
  have u1669 : truth profile.values (Atom.bad 0 21 31) = false :=
    forceHead (sat_bad_pool profile.values 0 21 31) (fun tail => stripKnown (tail) u308)
  have u1571 : truth profile.values (Atom.bad 2 36 60) = false :=
    forceHead (sat_bad_pool profile.values 2 36 60) (fun tail => stripKnown (tail) u1202)
  have u2825 : truth profile.values (Atom.bad 0 24 60) = false :=
    forceHead (sat_bad_pool profile.values 0 24 60) (fun tail => stripKnown (tail) u486)
  have u2824 : truth profile.values (Atom.bad 0 24 27) = false :=
    forceHead (sat_bad_pool profile.values 0 24 27) (fun tail => stripKnown (tail) u272)
  have u1670 : truth profile.values (Atom.bad 0 21 53) = false :=
    forceHead (sat_bad_pool profile.values 0 21 53) (fun tail => stripKnown (tail) u418)
  have u2749 : truth profile.values (Atom.bad 1 3 27) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 508) u2824) u2825) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2748) u1571) u1570)
  have u1671 : truth profile.values (Atom.bad 1 10 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 516) u1669) u1670) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1672) u1673) u1674)
  have u630 : truth profile.values (Atom.pool 1 27) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 3 27) u2749) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 10 31) u1671) (fun tail => tail)
  have u624 : truth profile.values (Atom.cut 1 10 17) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step7783 profile) u630) u627) u625) (fun tail => stripKnown (stripKnown (tail) u626) u623)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 10 17) u624) u75

theorem step8301 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 2), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv131 : truth profile.values (Atom.value 2 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), false)) (List.Mem.head _) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (step8246 profile) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u2088 : truth profile.values (Atom.bad 2 34 50) = false :=
    forceHead (step8204 profile) (fun tail => tail)
  have u1609 : truth profile.values (Atom.bad 1 32 35) = false :=
    forceHead (step8255 profile) (fun tail => tail)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (step8284 profile) (fun tail => stripKnown (tail) inv27)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    forceHead (sat_bad_pool profile.values 0 0 28) (fun tail => stripKnown (tail) u276)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_left profile.values 1 8 34) (fun tail => stripKnown (tail) u73)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (step7792 profile) (fun tail => stripKnown (stripKnown (tail) u699) u700)
  have u2108 : truth profile.values (Atom.bad 1 8 42) = false :=
    forceHead (sat_bad_pool profile.values 1 8 42) (fun tail => stripKnown (tail) u702)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u2086 : truth profile.values (Atom.bad 1 16 50) = false :=
    forceHead (sat_bad_pool profile.values 1 16 50) (fun tail => stripKnown (tail) u756)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (sat_cut_left profile.values 0 2 29) (fun tail => stripKnown (tail) u3)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_left profile.values 0 3 28) (fun tail => stripKnown (tail) u4)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 3 (by decide)) inv131) (fun tail => tail)
  have u139 : truth profile.values (Atom.value 2 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 10 (by decide)) inv131) (fun tail => tail)
  have u147 : truth profile.values (Atom.value 2 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 18 (by decide)) inv131) (fun tail => tail)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 34 (by decide)) inv131) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 35 (by decide)) u132) (fun tail => tail)
  have u3180 : truth profile.values (Atom.bad 2 3 31) = false :=
    forceHead (sat_bad_own profile.values 2 3 31) (fun tail => stripKnown (tail) u132)
  have u3181 : truth profile.values (Atom.bad 2 3 35) = false :=
    forceHead (sat_bad_own profile.values 2 3 35) (fun tail => stripKnown (tail) u132)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 10 26 (by decide)) u139) (fun tail => tail)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 18 50 (by decide)) u147) (fun tail => tail)
  have u2087 : truth profile.values (Atom.bad 2 34 47) = false :=
    forceHead (sat_bad_own profile.values 2 34 47) (fun tail => stripKnown (tail) u163)
  have u2109 : truth profile.values (Atom.bad 2 34 55) = false :=
    forceHead (sat_bad_own profile.values 2 34 55) (fun tail => stripKnown (tail) u163)
  have u2110 : truth profile.values (Atom.bad 2 34 42) = false :=
    forceHead (sat_bad_own profile.values 2 34 42) (fun tail => stripKnown (tail) u163)
  have u2177 : truth profile.values (Atom.bad 2 34 59) = false :=
    forceHead (sat_bad_own profile.values 2 34 59) (fun tail => stripKnown (tail) u163)
  have u2178 : truth profile.values (Atom.bad 2 34 38) = false :=
    forceHead (sat_bad_own profile.values 2 34 38) (fun tail => stripKnown (tail) u163)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 26 58 (by decide)) u155) (fun tail => tail)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 611) u2870) u2869) (fun tail => stripKnown (tail) u3182)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 494) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1607) u1606) u3182)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 28 63) u1432) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7765 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u2166)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u479 : truth profile.values (Atom.cut 0 28 32) = false :=
    forceHead (sat_cut_left profile.values 0 28 32) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (sat_cut_left profile.values 0 5 26) (fun tail => stripKnown (tail) u6)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_left profile.values 1 12 17) (fun tail => stripKnown (tail) u77)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_left profile.values 1 12 48) (fun tail => stripKnown (tail) u77)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (step7759 profile) u77) u2097) u1606) (fun tail => stripKnown (stripKnown (tail) u3182) u2098)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_right profile.values 1 9 20) (fun tail => stripKnown (tail) u85)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_left profile.values 1 20 40) (fun tail => stripKnown (tail) u85)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u483 : truth profile.values (Atom.cut 0 12 48) = false :=
    forceHead (sat_cut_left profile.values 0 12 48) (fun tail => stripKnown (tail) u13)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_right profile.values 0 11 20) (fun tail => stripKnown (tail) u21)
  have u481 : truth profile.values (Atom.cut 0 20 40) = false :=
    forceHead (sat_cut_left profile.values 0 20 40) (fun tail => stripKnown (tail) u21)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (sat_cut_right profile.values 0 7 24) (fun tail => stripKnown (tail) u25)
  have u480 : truth profile.values (Atom.cut 0 24 36) = false :=
    forceHead (sat_cut_left profile.values 0 24 36) (fun tail => stripKnown (tail) u25)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u485 : truth profile.values (Atom.cut 0 4 56) = false :=
    forceHead (sat_cut_left profile.values 0 4 56) (fun tail => stripKnown (tail) u5)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_left profile.values 1 4 25) (fun tail => stripKnown (tail) u69)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) u69)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (stripKnown (step7784 profile) u639) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u638) u637) u636) u640)
  have u1650 : truth profile.values (Atom.bad 0 13 29) = false :=
    forceHead (sat_bad_pool profile.values 0 13 29) (fun tail => stripKnown (tail) u284)
  have u1714 : truth profile.values (Atom.bad 0 21 29) = false :=
    forceHead (sat_bad_pool profile.values 0 21 29) (fun tail => stripKnown (tail) u284)
  have u1913 : truth profile.values (Atom.bad 0 25 29) = false :=
    forceHead (sat_bad_pool profile.values 0 25 29) (fun tail => stripKnown (tail) u284)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (sat_cut_left profile.values 0 8 23) (fun tail => stripKnown (tail) u9)
  have u484 : truth profile.values (Atom.cut 0 8 52) = false :=
    forceHead (sat_cut_left profile.values 0 8 52) (fun tail => stripKnown (tail) u9)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (sat_cut_right profile.values 0 15 16) (fun tail => stripKnown (tail) u17)
  have u482 : truth profile.values (Atom.cut 0 16 44) = false :=
    forceHead (sat_cut_left profile.values 0 16 44) (fun tail => stripKnown (tail) u17)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u2085 : truth profile.values (Atom.bad 1 16 29) = false :=
    forceHead (sat_bad_pool profile.values 1 16 29) (fun tail => stripKnown (tail) u642)
  have u2107 : truth profile.values (Atom.bad 1 8 29) = false :=
    forceHead (sat_bad_pool profile.values 1 8 29) (fun tail => stripKnown (tail) u642)
  have u2175 : truth profile.values (Atom.bad 1 4 29) = false :=
    forceHead (sat_bad_pool profile.values 1 4 29) (fun tail => stripKnown (tail) u642)
  have u1610 : truth profile.values (Atom.bad 1 32 60) = false :=
    forceHead (sat_bad_pool profile.values 1 32 60) (fun tail => stripKnown (tail) u844)
  have u486 : truth profile.values (Atom.pool 0 60) = false :=
    forceHead (sat_pool profile.values 0 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u479) u480) u481) u482) u483) u484) u485)
  have u2176 : truth profile.values (Atom.bad 1 4 38) = false :=
    forceHead (sat_bad_pool profile.values 1 4 38) (fun tail => stripKnown (tail) u684)
  have u1649 : truth profile.values (Atom.bad 0 13 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 573) u1650) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2085) u2086) u2087) u2088)
  have u1713 : truth profile.values (Atom.bad 0 21 55) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 519) u1714) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2107) u2108) u2109) u2110)
  have u1912 : truth profile.values (Atom.bad 0 25 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 501) u1913) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2175) u2176) u2177) u2178)
  have u2671 : truth profile.values (Atom.bad 0 28 60) = false :=
    forceHead (sat_bad_pool profile.values 0 28 60) (fun tail => stripKnown (tail) u486)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 47) u1649) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 21 55) u1713) (fun tail => tail)
  have u26 : truth profile.values (Atom.value 0 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 25 59) u1912) (fun tail => tail)
  have u2670 : truth profile.values (Atom.bad 0 28 31) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 251) u2671) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1610) u1609) u3180) u3181)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (sat_cut_left profile.values 0 13 18) (fun tail => stripKnown (tail) u14)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 21 (by decide)) (fun tail => stripKnown (tail) u22)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (sat_cut_right profile.values 0 10 21) (fun tail => stripKnown (tail) u22)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_right profile.values 0 6 25) (fun tail => stripKnown (tail) u26)
  have u308 : truth profile.values (Atom.pool 0 31) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 28 31) u2670) (fun tail => tail)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_right profile.values 0 14 17) (fun tail => stripKnown (tail) u18)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 31) u308) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307

theorem step8302 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.head _) h)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 58 (by decide)) inv27) (fun tail => tail)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u2558 : truth profile.values (Atom.bad 0 58 59) = false :=
    forceHead (sat_bad_own profile.values 0 58 59) (fun tail => stripKnown (tail) u59)
  have u2559 : truth profile.values (Atom.bad 0 58 62) = false :=
    forceHead (sat_bad_own profile.values 0 58 62) (fun tail => stripKnown (tail) u59)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8277 profile) (fun tail => stripKnown (tail) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (step8301 profile) (fun tail => stripKnown (tail) inv27)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (stripKnown (step8300 profile) u131) (fun tail => stripKnown (tail) inv27)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) u130) (fun tail => tail)
  have u3079 : truth profile.values (Atom.bad 2 1 59) = false :=
    forceHead (sat_bad_own profile.values 2 1 59) (fun tail => stripKnown (tail) u130)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 37 (by decide)) u134) (fun tail => tail)
  have u2272 : truth profile.values (Atom.bad 1 4 62) = true :=
    forceHead (stripKnown (step7977 profile) u2559) (fun tail => stripKnown (stripKnown (tail) u3079) u2558)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    forceHead (sat_bad_own profile.values 2 37 63) (fun tail => stripKnown (tail) u166)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 4 62) u2272) (fun tail => tail)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) (fun tail => stripKnown (tail) u3136)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) u69)
  have u680 : truth profile.values (Atom.pool 1 37) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 37) u2157) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7788 profile) u680) u678) u677

theorem step8303 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 10), false)] := by
  classical
  by_contra hfalse
  have inv11 : truth profile.values (Atom.value 0 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 10), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 10 26 (by decide)) inv11) u27

theorem step8304 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 18), false)] := by
  classical
  by_contra hfalse
  have inv19 : truth profile.values (Atom.value 0 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 18), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 18 26 (by decide)) inv19) u27

theorem step8305 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 24), false)] := by
  classical
  by_contra hfalse
  have inv25 : truth profile.values (Atom.value 0 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 24), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 24 26 (by decide)) inv25) u27

theorem step8306 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 1 26), false)] := by
  classical
  by_contra hfalse
  have inv271 : truth profile.values (Atom.cut 0 1 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 26), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 1 26) inv271) u27

theorem step8307 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 4 26), false)] := by
  classical
  by_contra hfalse
  have inv290 : truth profile.values (Atom.cut 0 4 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 26), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 4 26) inv290) u27

theorem step8308 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 5 26), false)] := by
  classical
  by_contra hfalse
  have inv303 : truth profile.values (Atom.cut 0 5 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 26), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 5 26) inv303) u27

theorem step8309 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 26 32), false)] := by
  classical
  by_contra hfalse
  have inv455 : truth profile.values (Atom.cut 0 26 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 26 32), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 26 32) inv455) u27

theorem step8310 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 26 33), false)] := by
  classical
  by_contra hfalse
  have inv464 : truth profile.values (Atom.cut 0 26 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 26 33), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 26 33) inv464) u27

theorem step8311 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 26 36), false)] := by
  classical
  by_contra hfalse
  have inv505 : truth profile.values (Atom.cut 0 26 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 26 36), false)) (List.Mem.head _) h)
  have u27 : truth profile.values (Atom.value 0 26) = false :=
    forceHead (step8302 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 26 36) inv505) u27

theorem step8313 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), false)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 2 10 (by decide)) inv3) u11

theorem step8314 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 8), false)] := by
  classical
  by_contra hfalse
  have inv9 : truth profile.values (Atom.value 0 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 8), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 8 10 (by decide)) inv9) u11

theorem step8315 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 1 10), false)] := by
  classical
  by_contra hfalse
  have inv209 : truth profile.values (Atom.cut 0 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 10), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 1 10) inv209) u11

theorem step8316 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 4 10), false)] := by
  classical
  by_contra hfalse
  have inv218 : truth profile.values (Atom.cut 0 4 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 10), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 4 10) inv218) u11

theorem step8317 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 5 10), false)] := by
  classical
  by_contra hfalse
  have inv223 : truth profile.values (Atom.cut 0 5 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 10), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 5 10) inv223) u11

theorem step8318 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 16), false)] := by
  classical
  by_contra hfalse
  have inv261 : truth profile.values (Atom.cut 0 10 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 16), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 16) inv261) u11

theorem step8319 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 17), false)] := by
  classical
  by_contra hfalse
  have inv266 : truth profile.values (Atom.cut 0 10 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 17), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 17) inv266) u11

end BinaryPMMS
