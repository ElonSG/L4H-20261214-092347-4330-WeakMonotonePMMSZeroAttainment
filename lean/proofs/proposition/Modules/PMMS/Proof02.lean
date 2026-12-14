import PMMS.Allocation
import PMMS.Proof01

namespace BinaryPMMS

theorem step7313 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 33), true), ((Atom.pool 2 49), false)] := by
  classical
  by_contra hfalse
  have inv162 : truth profile.values (Atom.value 2 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), true)) (List.Mem.head _) h)
  have inv1110 : truth profile.values (Atom.pool 2 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 49), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 33 (by decide)) (fun tail => stripKnown (tail) inv162)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 33 (by decide)) (fun tail => stripKnown (tail) inv162)
  have u1108 : truth profile.values (Atom.cut 2 16 33) = false :=
    forceHead (sat_cut_right profile.values 2 16 33) (fun tail => stripKnown (tail) inv162)
  have u1109 : truth profile.values (Atom.cut 2 1 48) = false :=
    forceHead (sat_cut_left profile.values 2 1 48) (fun tail => stripKnown (tail) u130)
  have u1107 : truth profile.values (Atom.cut 2 17 32) = false :=
    forceHead (sat_cut_right profile.values 2 17 32) (fun tail => stripKnown (tail) u161)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 49) inv1110) u1107) u1108) u1109

theorem step7314 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 14 63), true), ((Atom.bad 0 49 63), true), ((Atom.bad 1 16 28), true), ((Atom.bad 2 0 14), true), ((Atom.cut 0 2 12), true), ((Atom.bad 0 0 49), true), ((Atom.bad 1 16 51), true)] := by
  classical
  by_contra hfalse
  have inv1808 : truth profile.values (Atom.bad 1 14 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 14 63), true)) (List.Mem.head _) h)
  have inv1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv219 : truth profile.values (Atom.cut 0 2 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 39) inv1807) inv1808) (fun tail => stripKnown (tail) inv1810)
  have u1110 : truth profile.values (Atom.pool 2 49) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 49) u1809) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (step7313 profile) (fun tail => stripKnown (tail) u1110)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) u162) (fun tail => tail)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 49 (by decide)) u162) (fun tail => tail)
  have u3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    forceHead (sat_bad_own profile.values 2 35 47) (fun tail => stripKnown (tail) u164)
  have u3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    forceHead (sat_bad_own profile.values 2 35 51) (fun tail => stripKnown (tail) u164)
  have u3046 : truth profile.values (Atom.bad 2 49 63) = false :=
    forceHead (sat_bad_own profile.values 2 49 63) (fun tail => stripKnown (tail) u178)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (step7294 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u3188) inv1595) inv1594) u3187)
  have u3025 : truth profile.values (Atom.bad 0 0 14) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 689) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv3024) inv1808) u3046)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u220 : truth profile.values (Atom.pool 0 14) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 14) u3025) (fun tail => tail)
  have u218 : truth profile.values (Atom.cut 0 4 10) = false :=
    forceHead (sat_cut_left profile.values 0 4 10) (fun tail => stripKnown (tail) u5)
  have u217 : truth profile.values (Atom.cut 0 6 8) = false :=
    forceHead (sat_cut_right profile.values 0 6 8) (fun tail => stripKnown (tail) u9)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 14) u220) u217) u218) inv219

theorem step7315 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 16), false), ((Atom.bad 0 0 25), true), ((Atom.bad 0 0 21), true), ((Atom.bad 2 0 24), true), ((Atom.cut 2 4 35), true), ((Atom.bad 0 0 42), true), ((Atom.bad 0 0 38), true), ((Atom.bad 0 39 63), true)] := by
  classical
  by_contra hfalse
  have inv81 : truth profile.values (Atom.value 1 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), false)) (List.Mem.head _) h)
  have inv3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 25), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 39 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 17 (by decide)) inv81) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 24 (by decide)) inv81) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 21 (by decide)) u82) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 25 (by decide)) u82) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = false :=
    forceHead (sat_bad_own profile.values 1 21 63) (fun tail => stripKnown (tail) u86)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) inv1309) u1310) (fun tail => stripKnown (tail) inv1312)
  have u2144 : truth profile.values (Atom.bad 2 42 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 637) inv2972) inv2973) u2475) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) inv3008) inv3009) u2411) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u171 : truth profile.values (Atom.value 2 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 42 63) u2144) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 38 63) u2284) (fun tail => tail)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 42 (by decide)) (fun tail => stripKnown (tail) u171)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 42 (by decide)) (fun tail => stripKnown (tail) u171)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 38 (by decide)) (fun tail => stripKnown (tail) u167)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 38 (by decide)) (fun tail => stripKnown (tail) u167)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_right profile.values 2 1 38) (fun tail => stripKnown (tail) u167)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 10 (by decide)) (fun tail => stripKnown (tail) u139)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 34 (by decide)) (fun tail => stripKnown (tail) u163)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_right profile.values 2 3 36) (fun tail => stripKnown (tail) u165)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_right profile.values 2 7 32) (fun tail => stripKnown (tail) u161)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 39) u1050) u1043) u1044) u1045) inv1046) u1047) u1048) u1049

theorem step7317 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 48), true), ((Atom.value 0 34), true), ((Atom.pool 0 51), false), ((Atom.value 0 33), true)] := by
  classical
  by_contra hfalse
  have inv49 : truth profile.values (Atom.value 0 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 48), true)) (List.Mem.head _) h)
  have inv35 : truth profile.values (Atom.value 0 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 34 (by decide)) (fun tail => stripKnown (tail) inv35)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_left profile.values 0 2 49) (fun tail => stripKnown (tail) u3)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_right profile.values 0 17 34) (fun tail => stripKnown (tail) inv35)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_right profile.values 0 18 33) (fun tail => stripKnown (tail) inv34)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 48 (by decide)) (fun tail => stripKnown (tail) inv49)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_right profile.values 0 3 48) (fun tail => stripKnown (tail) inv49)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_left profile.values 0 16 35) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 51) inv406) u399) u400) u401) u402) u403) u404) u405

theorem step7318 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 38), true), ((Atom.pool 2 39), false), ((Atom.cut 2 4 35), true)] := by
  classical
  by_contra hfalse
  have inv167 : truth profile.values (Atom.value 2 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 38), true)) (List.Mem.head _) h)
  have inv1050 : truth profile.values (Atom.pool 2 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 39), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 38 (by decide)) (fun tail => stripKnown (tail) inv167)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 38 (by decide)) (fun tail => stripKnown (tail) inv167)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 38 (by decide)) (fun tail => stripKnown (tail) inv167)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_right profile.values 2 1 38) (fun tail => stripKnown (tail) inv167)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 6 (by decide)) (fun tail => stripKnown (tail) u135)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 34 (by decide)) (fun tail => stripKnown (tail) u163)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_right profile.values 2 3 36) (fun tail => stripKnown (tail) u165)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_right profile.values 2 7 32) (fun tail => stripKnown (tail) u161)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 39) inv1050) u1043) u1044) u1045) inv1046) u1047) u1048) u1049

theorem step7319 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 16 32), false), ((Atom.bad 2 0 24), true), ((Atom.cut 2 4 35), true), ((Atom.bad 0 0 38), true), ((Atom.bad 0 39 63), true), ((Atom.value 0 33), true), ((Atom.bad 1 16 24), true), ((Atom.bad 2 15 31), true), ((Atom.bad 2 15 47), true)] := by
  classical
  by_contra hfalse
  have inv747 : truth profile.values (Atom.cut 1 16 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 32), false)) (List.Mem.head _) h)
  have inv1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 39 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1351 : truth profile.values (Atom.bad 1 16 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 31), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_right profile.values 0 16 32) (fun tail => stripKnown (tail) u33)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  have u2791 : truth profile.values (Atom.bad 0 16 48) = false :=
    forceHead (sat_bad_pool profile.values 0 16 48) (fun tail => stripKnown (tail) u390)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_left profile.values 0 1 24) (fun tail => stripKnown (tail) u2)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 16 32) inv747) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 16 32) inv747) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 17 (by decide)) u81) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 24 (by decide)) u81) (fun tail => tail)
  have u1350 : truth profile.values (Atom.bad 1 16 55) = false :=
    forceHead (sat_bad_own profile.values 1 16 55) (fun tail => stripKnown (tail) u81)
  have u1289 : truth profile.values (Atom.bad 1 32 47) = false :=
    forceHead (sat_bad_own profile.values 1 32 47) (fun tail => stripKnown (tail) u97)
  have u1290 : truth profile.values (Atom.bad 1 32 48) = false :=
    forceHead (sat_bad_own profile.values 1 32 48) (fun tail => stripKnown (tail) u97)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 25 (by decide)) u82) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u2790 : truth profile.values (Atom.bad 0 16 31) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 323) u2791) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1290) u1289) inv3240) inv3241)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) inv1309) u1310) (fun tail => stripKnown (tail) inv1312)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 16 31) u2790) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u255 : truth profile.values (Atom.cut 0 8 16) = false :=
    forceHead (sat_cut_right profile.values 0 8 16) (fun tail => stripKnown (tail) u17)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (sat_cut_right profile.values 0 9 16) (fun tail => stripKnown (tail) u17)
  have u256 : truth profile.values (Atom.pool 0 24) = false :=
    forceHead (sat_pool profile.values 0 24) (fun tail => stripKnown (tail) u255)
  have u2779 : truth profile.values (Atom.bad 0 8 24) = false :=
    forceHead (sat_bad_pool profile.values 0 8 24) (fun tail => stripKnown (tail) u256)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step7318 profile) (fun tail => stripKnown (stripKnown (tail) u1050) inv1046)
  have u168 : truth profile.values (Atom.value 2 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 39 (by decide)) u167) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u3233 : truth profile.values (Atom.bad 2 39 47) = false :=
    forceHead (sat_bad_own profile.values 2 39 47) (fun tail => stripKnown (tail) u168)
  have u3234 : truth profile.values (Atom.bad 2 39 55) = false :=
    forceHead (sat_bad_own profile.values 2 39 55) (fun tail => stripKnown (tail) u168)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 619) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv3009) u2411) u2284)
  have u2778 : truth profile.values (Atom.bad 0 8 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 593) u2779) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1351) u1350) u3233) u3234)
  have u260 : truth profile.values (Atom.pool 0 25) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 25) u3008) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 8 47) u2778) (fun tail => tail)
  have u258 : truth profile.values (Atom.cut 0 8 17) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 25) u260) u257) (fun tail => stripKnown (tail) u259)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 17) u258) u9

theorem step7321 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 51), true), ((Atom.pool 2 39), false), ((Atom.cut 2 4 35), true)] := by
  classical
  by_contra hfalse
  have inv180 : truth profile.values (Atom.value 2 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 51), true)) (List.Mem.head _) h)
  have inv1050 : truth profile.values (Atom.pool 2 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 39), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u148 : truth profile.values (Atom.value 2 19) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 19 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 35 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 33 (by decide)) (fun tail => stripKnown (tail) u162)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 39) inv1050) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) inv1046) u1047) u1048) u1049)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 7 32) u1043) u161

theorem step7322 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 25), true), ((Atom.pool 1 15), false), ((Atom.bad 0 49 63), true), ((Atom.bad 2 0 14), true), ((Atom.cut 0 2 12), true), ((Atom.bad 0 0 49), true), ((Atom.cut 1 5 10), true), ((Atom.cut 1 7 8), true), ((Atom.cut 1 2 13), true), ((Atom.bad 1 16 51), true)] := by
  classical
  by_contra hfalse
  have inv90 : truth profile.values (Atom.value 1 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 25), true)) (List.Mem.head _) h)
  have inv586 : truth profile.values (Atom.pool 1 15) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 15), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv219 : truth profile.values (Atom.cut 0 2 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv581 : truth profile.values (Atom.cut 1 5 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv579 : truth profile.values (Atom.cut 1 7 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv584 : truth profile.values (Atom.cut 1 2 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 25 (by decide)) (fun tail => stripKnown (tail) inv90)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 25 (by decide)) (fun tail => stripKnown (tail) inv90)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_right profile.values 1 6 9) (fun tail => stripKnown (tail) u74)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u585 : truth profile.values (Atom.cut 1 1 14) = false :=
    forceHead (sat_cut_left profile.values 1 1 14) (fun tail => stripKnown (tail) u66)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = true :=
    forceHead (step7314 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1807) u1595) inv1810) inv219) inv3024) inv1594)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 63) u1808) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_right profile.values 1 3 12) (fun tail => stripKnown (tail) u77)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 15) inv586) inv579) u580) inv581) u582) u583) inv584) u585

theorem step7323 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), true), ((Atom.cut 1 6 32), true), ((Atom.bad 0 25 63), true), ((Atom.bad 2 38 63), true), ((Atom.bad 0 49 63), true), ((Atom.bad 2 0 14), true), ((Atom.cut 0 2 12), true), ((Atom.bad 0 0 49), true), ((Atom.cut 1 8 17), true), ((Atom.cut 1 2 36), true), ((Atom.bad 1 16 51), true)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), true)) (List.Mem.head _) h)
  have inv681 : truth profile.values (Atom.cut 1 6 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1765 : truth profile.values (Atom.bad 0 25 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 25 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 38 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv219 : truth profile.values (Atom.cut 0 2 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv616 : truth profile.values (Atom.cut 1 8 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv683 : truth profile.values (Atom.cut 1 2 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (sat_cut_right profile.values 1 1 24) (fun tail => stripKnown (tail) inv89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) inv89) (fun tail => tail)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (sat_pool profile.values 1 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u615) inv616) u617)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = true :=
    forceHead (step7314 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1807) u1595) inv1810) inv219) inv3024) inv1594)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 510) inv1765) u2282) (fun tail => stripKnown (tail) inv2284)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 63) u1808) (fun tail => tail)
  have u684 : truth profile.values (Atom.pool 1 38) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 38) u2283) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u682 : truth profile.values (Atom.cut 1 4 34) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 1 38) u684) inv681) (fun tail => stripKnown (tail) inv683)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 4 34) u682) u69

theorem step7324 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 39), false), ((Atom.bad 1 25 63), true), ((Atom.bad 1 32 48), true), ((Atom.bad 0 49 63), true), ((Atom.bad 2 0 14), true), ((Atom.bad 2 0 28), true), ((Atom.cut 2 4 35), true), ((Atom.bad 0 0 38), true), ((Atom.bad 0 35 63), true), ((Atom.cut 0 2 12), true), ((Atom.value 0 33), true), ((Atom.value 1 8), true), ((Atom.cut 1 2 36), true), ((Atom.pool 1 51), true), ((Atom.bad 2 15 31), true), ((Atom.bad 2 15 47), true)] := by
  classical
  by_contra hfalse
  have inv1050 : truth profile.values (Atom.pool 2 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 39), false)) (List.Mem.head _) h)
  have inv2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 25 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1290 : truth profile.values (Atom.bad 1 32 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 32 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv219 : truth profile.values (Atom.cut 0 2 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv683 : truth profile.values (Atom.cut 1 2 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv764 : truth profile.values (Atom.pool 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 31), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_right profile.values 0 16 32) (fun tail => stripKnown (tail) u33)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  have u2791 : truth profile.values (Atom.bad 0 16 48) = false :=
    forceHead (sat_bad_pool profile.values 0 16 48) (fun tail => stripKnown (tail) u390)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) inv34)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    forceHead (sat_bad_pool profile.values 0 0 49) (fun tail => stripKnown (tail) u394)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_right profile.values 0 2 33) (fun tail => stripKnown (tail) inv34)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_left profile.values 0 1 24) (fun tail => stripKnown (tail) u2)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_right profile.values 1 4 8) (fun tail => stripKnown (tail) inv73)
  have u570 : truth profile.values (Atom.pool 1 12) = false :=
    forceHead (sat_pool profile.values 1 12) (fun tail => stripKnown (tail) u569)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = false :=
    forceHead (sat_bad_pool profile.values 1 0 12) (fun tail => stripKnown (tail) u570)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) inv73)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) inv764)
  have u1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    forceHead (sat_bad_pool profile.values 1 0 51) (fun tail => stripKnown (tail) inv764)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step7318 profile) (fun tail => stripKnown (stripKnown (tail) inv1050) inv1046)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (step7321 profile) (fun tail => stripKnown (stripKnown (tail) inv1050) inv1046)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u2676 : truth profile.values (Atom.bad 0 12 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 656) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1585) u1584) u3192)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 12 63) u2676) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) u5)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (sat_cut_left profile.values 0 8 17) (fun tail => stripKnown (tail) u9)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_left profile.values 0 12 16) (fun tail => stripKnown (tail) u13)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) u274) u275)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    forceHead (sat_bad_pool profile.values 0 0 28) (fun tail => stripKnown (tail) u276)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 619) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv3009) inv2411) u2284)
  have u260 : truth profile.values (Atom.pool 0 25) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 25) u3008) (fun tail => tail)
  have u257 : truth profile.values (Atom.cut 0 9 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 25) u260) (fun tail => stripKnown (stripKnown (tail) u258) u259)
  have u10 : truth profile.values (Atom.value 0 9) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 9 16) u257) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 9 16) u257) (fun tail => tail)
  have u26 : truth profile.values (Atom.value 0 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 25 (by decide)) u10) (fun tail => tail)
  have u2790 : truth profile.values (Atom.bad 0 16 31) = false :=
    forceHead (sat_bad_own profile.values 0 16 31) (fun tail => stripKnown (tail) u17)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = false :=
    forceHead (sat_bad_own profile.values 0 25 63) (fun tail => stripKnown (tail) u26)
  have u1289 : truth profile.values (Atom.bad 1 32 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 323) u2791) u2790) inv1290) (fun tail => stripKnown (stripKnown (tail) inv3240) inv3241)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 47) u1289) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_right profile.values 1 6 32) (fun tail => stripKnown (tail) u97)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7323 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u681) u1765) u2284) inv1807) inv1810) inv219) u3024) u616) inv683) u1594)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) u89) (fun tail => tail)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 117) inv1431) u1432) (fun tail => stripKnown (tail) inv1434)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 611) u2870) u2869) u1432) (fun tail => tail)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 35 63) u3182) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_right profile.values 2 2 33) (fun tail => stripKnown (tail) u162)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_right profile.values 2 1 34) (fun tail => stripKnown (tail) u163)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 35) u1032) u1029) u1030) u1031

theorem step7325 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 34), true), ((Atom.pool 0 51), false), ((Atom.value 0 33), true), ((Atom.cut 1 5 10), true), ((Atom.value 1 8), true), ((Atom.value 1 2), true), ((Atom.pool 1 51), true), ((Atom.bad 2 15 31), true), ((Atom.bad 2 15 47), true)] := by
  classical
  by_contra hfalse
  have inv35 : truth profile.values (Atom.value 0 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), true)) (List.Mem.head _) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv581 : truth profile.values (Atom.cut 1 5 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv764 : truth profile.values (Atom.pool 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 31), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have u3239 : truth profile.values (Atom.bad 2 15 63) = false :=
    forceHead (step7311 profile) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) inv34)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    forceHead (sat_bad_pool profile.values 0 0 49) (fun tail => stripKnown (tail) u394)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_right profile.values 0 6 32) (fun tail => stripKnown (tail) u33)
  have u613 : truth profile.values (Atom.cut 1 8 16) = false :=
    forceHead (sat_cut_left profile.values 1 8 16) (fun tail => stripKnown (tail) inv73)
  have u614 : truth profile.values (Atom.pool 1 24) = false :=
    forceHead (sat_pool profile.values 1 24) (fun tail => stripKnown (tail) u613)
  have u1351 : truth profile.values (Atom.bad 1 16 24) = false :=
    forceHead (sat_bad_pool profile.values 1 16 24) (fun tail => stripKnown (tail) u614)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_right profile.values 1 4 8) (fun tail => stripKnown (tail) inv73)
  have u570 : truth profile.values (Atom.pool 1 12) = false :=
    forceHead (sat_pool profile.values 1 12) (fun tail => stripKnown (tail) u569)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = false :=
    forceHead (sat_bad_pool profile.values 1 0 12) (fun tail => stripKnown (tail) u570)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) inv73)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (sat_cut_left profile.values 1 2 36) (fun tail => stripKnown (tail) inv67)
  have u584 : truth profile.values (Atom.cut 1 2 13) = false :=
    forceHead (sat_cut_left profile.values 1 2 13) (fun tail => stripKnown (tail) inv67)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) inv764)
  have u1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    forceHead (sat_bad_pool profile.values 1 0 51) (fun tail => stripKnown (tail) inv764)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 34 (by decide)) (fun tail => stripKnown (tail) inv35)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_right profile.values 0 4 34) (fun tail => stripKnown (tail) inv35)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (step7296 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv35) inv406) inv34) u399)
  have u219 : truth profile.values (Atom.cut 0 2 12) = false :=
    forceHead (sat_cut_left profile.values 0 2 12) (fun tail => stripKnown (tail) u3)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (sat_cut_left profile.values 0 2 36) (fun tail => stripKnown (tail) u3)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 35 39 (by decide)) u36) (fun tail => tail)
  have u52 : truth profile.values (Atom.value 0 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 35 51 (by decide)) u36) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1417 : truth profile.values (Atom.bad 0 51 63) = false :=
    forceHead (sat_bad_own profile.values 0 51 63) (fun tail => stripKnown (tail) u52)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 72) u1417) u1584) u1585) (fun tail => tail)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 12 63) u1586) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 12 (by decide)) (fun tail => stripKnown (tail) u141)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 12 (by decide)) (fun tail => stripKnown (tail) u141)
  have u935 : truth profile.values (Atom.cut 2 2 12) = false :=
    forceHead (sat_cut_right profile.values 2 2 12) (fun tail => stripKnown (tail) u141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u934 : truth profile.values (Atom.cut 2 4 10) = false :=
    forceHead (sat_cut_left profile.values 2 4 10) (fun tail => stripKnown (tail) u133)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u933 : truth profile.values (Atom.cut 2 6 8) = false :=
    forceHead (sat_cut_right profile.values 2 6 8) (fun tail => stripKnown (tail) u137)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u936 : truth profile.values (Atom.pool 2 14) = false :=
    forceHead (sat_pool profile.values 2 14) (fun tail => stripKnown (stripKnown (stripKnown (tail) u933) u934) u935)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    forceHead (sat_bad_pool profile.values 2 0 14) (fun tail => stripKnown (tail) u936)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u49 : truth profile.values (Atom.value 0 48) = true :=
    forceHead (step7317 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv35) inv406) inv34)
  have u2786 : truth profile.values (Atom.bad 0 48 63) = false :=
    forceHead (sat_bad_own profile.values 0 48 63) (fun tail => stripKnown (tail) u49)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (step7319 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1312) u1046) u3009) u1309) inv34) u1351) inv3240) inv3241)
  have u50 : truth profile.values (Atom.value 0 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 48 49 (by decide)) u49) (fun tail => tail)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    forceHead (sat_bad_own profile.values 0 49 63) (fun tail => stripKnown (tail) u50)
  have u1290 : truth profile.values (Atom.bad 1 32 48) = false :=
    forceHead (sat_bad_pool profile.values 1 32 48) (fun tail => stripKnown (tail) u748)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (sat_bad_pool profile.values 1 0 48) (fun tail => stripKnown (tail) u748)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 80) u2786) u1294) (fun tail => stripKnown (tail) u3239)
  have u586 : truth profile.values (Atom.pool 1 15) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 15) u1293) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (step7322 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u586) u1807) u1810) u219) u3024) inv581) u579) u584) u1594)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (step7324 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2411) u1290) u1807) u1810) u1434) u1046) u3009) u1431) u219) inv34) inv73) u683) inv764) inv3240) inv3241)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) u1309) (fun tail => stripKnown (stripKnown (tail) u1311) u1312)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 63) u1310) (fun tail => tail)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = true :=
    forceHead (step7314 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1807) u1595) u1810) u219) u3024) u1594)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 63) u1808) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u585 : truth profile.values (Atom.cut 1 1 14) = false :=
    forceHead (sat_cut_right profile.values 1 1 14) (fun tail => stripKnown (tail) u79)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_left profile.values 1 6 9) (fun tail => stripKnown (tail) u71)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_right profile.values 1 3 12) (fun tail => stripKnown (tail) u77)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 15) u586) u579) u580) inv581) u582) u583) u584) u585

theorem step7326 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 49 63), true), ((Atom.value 0 2), true), ((Atom.value 1 24), true), ((Atom.bad 2 0 14), true), ((Atom.cut 2 8 38), true), ((Atom.cut 2 8 21), true), ((Atom.cut 2 4 42), true), ((Atom.cut 2 4 25), true), ((Atom.cut 2 12 34), true), ((Atom.cut 2 12 17), true), ((Atom.bad 0 46 63), true), ((Atom.bad 0 38 63), true), ((Atom.pool 0 51), false), ((Atom.value 0 33), true), ((Atom.value 1 10), true), ((Atom.value 1 8), true), ((Atom.value 1 2), true), ((Atom.pool 1 51), true)] := by
  classical
  by_contra hfalse
  have inv1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 63), true)) (List.Mem.head _) h)
  have inv3 : truth profile.values (Atom.value 0 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv89 : truth profile.values (Atom.value 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv996 : truth profile.values (Atom.cut 2 8 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv998 : truth profile.values (Atom.cut 2 4 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv994 : truth profile.values (Atom.cut 2 12 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv2382 : truth profile.values (Atom.bad 0 46 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 46 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv764 : truth profile.values (Atom.pool 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have u3239 : truth profile.values (Atom.bad 2 15 63) = false :=
    forceHead (step7311 profile) (fun tail => tail)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_left profile.values 0 2 49) (fun tail => stripKnown (tail) inv3)
  have u219 : truth profile.values (Atom.cut 0 2 12) = false :=
    forceHead (sat_cut_left profile.values 0 2 12) (fun tail => stripKnown (tail) inv3)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_left profile.values 1 16 32) (fun tail => stripKnown (tail) u81)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (sat_bad_pool profile.values 1 0 48) (fun tail => stripKnown (tail) u748)
  have u587 : truth profile.values (Atom.cut 1 1 16) = false :=
    forceHead (sat_cut_right profile.values 1 1 16) (fun tail => stripKnown (tail) u81)
  have u588 : truth profile.values (Atom.pool 1 17) = false :=
    forceHead (sat_pool profile.values 1 17) (fun tail => stripKnown (tail) u587)
  have u2350 : truth profile.values (Atom.bad 1 0 17) = false :=
    forceHead (sat_bad_pool profile.values 1 0 17) (fun tail => stripKnown (tail) u588)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) inv73)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (sat_cut_right profile.values 1 1 24) (fun tail => stripKnown (tail) inv89)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (sat_pool profile.values 1 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u615) u616) u617)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) inv89) (fun tail => tail)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) inv34)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    forceHead (sat_bad_pool profile.values 0 0 49) (fun tail => stripKnown (tail) u394)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_right profile.values 0 18 33) (fun tail => stripKnown (tail) inv34)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_left profile.values 1 10 36) (fun tail => stripKnown (tail) inv75)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) inv75)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_left profile.values 1 8 38) (fun tail => stripKnown (tail) inv73)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) inv73)
  have u729 : truth profile.values (Atom.cut 1 2 44) = false :=
    forceHead (sat_cut_left profile.values 1 2 44) (fun tail => stripKnown (tail) inv67)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (sat_cut_left profile.values 1 2 36) (fun tail => stripKnown (tail) inv67)
  have u584 : truth profile.values (Atom.cut 1 2 13) = false :=
    forceHead (sat_cut_left profile.values 1 2 13) (fun tail => stripKnown (tail) inv67)
  have u2022 : truth profile.values (Atom.bad 1 34 51) = false :=
    forceHead (sat_bad_pool profile.values 1 34 51) (fun tail => stripKnown (tail) inv764)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) inv764)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = true :=
    forceHead (step7314 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1807) u1595) inv1810) u219) u3024) u1594)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 63) u1808) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u585 : truth profile.values (Atom.cut 1 1 14) = false :=
    forceHead (sat_cut_right profile.values 1 1 14) (fun tail => stripKnown (tail) u79)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (sat_cut_left profile.values 1 14 32) (fun tail => stripKnown (tail) u79)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_left profile.values 1 6 9) (fun tail => stripKnown (tail) u71)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_left profile.values 1 6 32) (fun tail => stripKnown (tail) u71)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_right profile.values 1 3 12) (fun tail => stripKnown (tail) u77)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_left profile.values 1 12 34) (fun tail => stripKnown (tail) u77)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u586 : truth profile.values (Atom.pool 1 15) = false :=
    forceHead (sat_pool profile.values 1 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u579) u580) u581) u582) u583) u584) u585)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (sat_pool profile.values 1 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u723) u724) u725) u726) u727) u728) u729)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = false :=
    forceHead (sat_bad_pool profile.values 1 0 15) (fun tail => stripKnown (tail) u586)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u2023 : truth profile.values (Atom.bad 1 34 46) = false :=
    forceHead (sat_bad_pool profile.values 1 34 46) (fun tail => stripKnown (tail) u730)
  have u2351 : truth profile.values (Atom.bad 1 0 46) = false :=
    forceHead (sat_bad_pool profile.values 1 0 46) (fun tail => stripKnown (tail) u730)
  have u2786 : truth profile.values (Atom.bad 0 48 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 80) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1294) u1293) u3239)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 218) inv2410) u2283) u2282) (fun tail => tail)
  have u3043 : truth profile.values (Atom.bad 2 17 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 164) inv2382) u2351) u2350) (fun tail => tail)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 48 63) u2786) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 25 63) u3075) (fun tail => tail)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 17 63) u3043) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 48 (by decide)) (fun tail => stripKnown (tail) u49)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_right profile.values 0 3 48) (fun tail => stripKnown (tail) u49)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 17 (by decide)) (fun tail => stripKnown (tail) u146)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 17 (by decide)) (fun tail => stripKnown (tail) u146)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_left profile.values 0 16 35) (fun tail => stripKnown (tail) u17)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_right profile.values 2 5 24) (fun tail => stripKnown (tail) u153)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_right profile.values 2 13 16) (fun tail => stripKnown (tail) u145)
  have u401 : truth profile.values (Atom.cut 0 17 34) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 51) inv406) u399) u400) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u402) u403) u404) u405)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) inv994) u995) inv996) u997) inv998) u999)
  have u18 : truth profile.values (Atom.value 0 17) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 17 34) u401) (fun tail => tail)
  have u2024 : truth profile.values (Atom.bad 2 12 29) = false :=
    forceHead (sat_bad_pool profile.values 2 12 29) (fun tail => stripKnown (tail) u1000)
  have u26 : truth profile.values (Atom.value 0 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 17 25 (by decide)) u18) (fun tail => tail)
  have u1811 : truth profile.values (Atom.bad 0 17 63) = false :=
    forceHead (sat_bad_own profile.values 0 17 63) (fun tail => stripKnown (tail) u18)
  have u2020 : truth profile.values (Atom.bad 0 17 51) = false :=
    forceHead (sat_bad_own profile.values 0 17 51) (fun tail => stripKnown (tail) u18)
  have u2021 : truth profile.values (Atom.bad 0 17 29) = false :=
    forceHead (sat_bad_own profile.values 0 17 29) (fun tail => stripKnown (tail) u18)
  have u2025 : truth profile.values (Atom.bad 2 12 46) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 318) u2020) u2021) u2022) u2023) u2024) (fun tail => tail)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = false :=
    forceHead (sat_bad_own profile.values 0 25 63) (fun tail => stripKnown (tail) u26)
  have u2352 : truth profile.values (Atom.bad 2 46 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 564) u1811) u2350) u2351) (fun tail => tail)
  have u1088 : truth profile.values (Atom.pool 2 46) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 12 46) u2025) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step7323 profile) inv89) u681) u1765) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv1807) inv1810) u219) u3024) u616) u683) u1594)
  have u175 : truth profile.values (Atom.value 2 46) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 46 63) u2352) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 38 63) u2284) (fun tail => tail)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 46 (by decide)) (fun tail => stripKnown (tail) u175)
  have u173 : truth profile.values (Atom.value 2 44) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 44 46 (by decide)) (fun tail => stripKnown (tail) u175)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 38 (by decide)) (fun tail => stripKnown (tail) u167)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 38 (by decide)) (fun tail => stripKnown (tail) u167)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (sat_cut_left profile.values 2 14 32) (fun tail => stripKnown (tail) u143)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_right profile.values 2 2 44) (fun tail => stripKnown (tail) u173)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_right profile.values 2 10 36) (fun tail => stripKnown (tail) u165)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 46) u1088) u1081) inv1082) u1083) inv1084) u1085) inv1086) u1087

theorem step7327 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), true), ((Atom.value 1 24), true), ((Atom.bad 2 0 14), true), ((Atom.cut 2 8 38), true), ((Atom.cut 2 8 21), true), ((Atom.cut 2 4 42), true), ((Atom.cut 2 4 25), true), ((Atom.cut 2 12 34), true), ((Atom.cut 2 12 17), true), ((Atom.bad 0 46 63), true), ((Atom.bad 0 38 63), true), ((Atom.pool 0 51), false), ((Atom.value 0 33), true), ((Atom.value 1 10), true), ((Atom.value 1 8), true), ((Atom.value 1 2), true), ((Atom.pool 1 51), true)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), true)) (List.Mem.head _) h)
  have inv89 : truth profile.values (Atom.value 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv996 : truth profile.values (Atom.cut 2 8 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv998 : truth profile.values (Atom.cut 2 4 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv994 : truth profile.values (Atom.cut 2 12 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv2382 : truth profile.values (Atom.bad 0 46 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 46 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv764 : truth profile.values (Atom.pool 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_right profile.values 0 18 33) (fun tail => stripKnown (tail) inv34)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_left profile.values 0 2 49) (fun tail => stripKnown (tail) inv3)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = true :=
    forceHead (step7326 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv3) inv89) inv1810) inv1084) inv996) inv1086) inv998) inv1082) inv994) inv2382) inv2410) inv406) inv34) inv75) inv73) inv67) inv764)
  have u50 : truth profile.values (Atom.value 0 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 49 63) u1807) (fun tail => tail)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 17 (by decide)) (fun tail => stripKnown (tail) u18)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_left profile.values 0 17 34) (fun tail => stripKnown (tail) u18)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_right profile.values 0 3 48) (fun tail => stripKnown (tail) u49)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_left profile.values 0 16 35) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 51) inv406) u399) u400) u401) u402) u403) u404) u405

theorem step7328 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 49), true), ((Atom.pool 0 51), false), ((Atom.value 0 33), true)] := by
  classical
  by_contra hfalse
  have inv50 : truth profile.values (Atom.value 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 49), true)) (List.Mem.head _) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_right profile.values 0 18 33) (fun tail => stripKnown (tail) inv34)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 49 (by decide)) (fun tail => stripKnown (tail) inv50)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 49 (by decide)) (fun tail => stripKnown (tail) inv50)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_right profile.values 0 2 49) (fun tail => stripKnown (tail) inv50)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 17 (by decide)) (fun tail => stripKnown (tail) u18)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_left profile.values 0 17 34) (fun tail => stripKnown (tail) u18)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_right profile.values 0 3 48) (fun tail => stripKnown (tail) u49)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_left profile.values 0 16 35) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 51) inv406) u399) u400) u401) u402) u403) u404) u405

theorem step7330 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 51), true), ((Atom.bad 0 10 14), true), ((Atom.bad 0 10 59), true), ((Atom.bad 1 8 25), true), ((Atom.bad 0 49 63), true), ((Atom.bad 2 0 14), true), ((Atom.bad 2 0 12), true), ((Atom.cut 2 8 51), true), ((Atom.cut 2 8 17), true), ((Atom.cut 2 4 51), true), ((Atom.cut 2 4 49), true), ((Atom.bad 0 51 63), true), ((Atom.bad 0 38 46), true), ((Atom.bad 0 38 55), true), ((Atom.bad 1 4 14), true), ((Atom.cut 1 10 36), true), ((Atom.cut 1 8 38), true), ((Atom.cut 1 2 44), true)] := by
  classical
  by_contra hfalse
  have inv180 : truth profile.values (Atom.value 2 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 51), true)) (List.Mem.head _) h)
  have inv2575 : truth profile.values (Atom.bad 0 10 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 10 14), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2574 : truth profile.values (Atom.bad 0 10 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 10 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2315 : truth profile.values (Atom.bad 1 8 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1420 : truth profile.values (Atom.bad 2 0 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1190 : truth profile.values (Atom.cut 2 8 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv974 : truth profile.values (Atom.cut 2 8 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1154 : truth profile.values (Atom.cut 2 4 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1132 : truth profile.values (Atom.cut 2 4 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1417 : truth profile.values (Atom.bad 0 51 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 51 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv2443 : truth profile.values (Atom.bad 0 38 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv2442 : truth profile.values (Atom.bad 0 38 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv2240 : truth profile.values (Atom.bad 1 4 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv725 : truth profile.values (Atom.cut 1 10 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv726 : truth profile.values (Atom.cut 1 8 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv729 : truth profile.values (Atom.cut 1 2 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have u148 : truth profile.values (Atom.value 2 19) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 19 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 35 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u178 : truth profile.values (Atom.value 2 49) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 49 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u179 : truth profile.values (Atom.value 2 50) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 50 51 (by decide)) (fun tail => stripKnown (tail) inv180)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 17 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u147 : truth profile.values (Atom.value 2 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 18 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (sat_cut_left profile.values 2 19 32) (fun tail => stripKnown (tail) u148)
  have u1147 : truth profile.values (Atom.cut 2 19 36) = false :=
    forceHead (sat_cut_left profile.values 2 19 36) (fun tail => stripKnown (tail) u148)
  have u1183 : truth profile.values (Atom.cut 2 19 40) = false :=
    forceHead (sat_cut_left profile.values 2 19 40) (fun tail => stripKnown (tail) u148)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (sat_cut_right profile.values 2 16 35) (fun tail => stripKnown (tail) u164)
  have u1146 : truth profile.values (Atom.cut 2 20 35) = false :=
    forceHead (sat_cut_right profile.values 2 20 35) (fun tail => stripKnown (tail) u164)
  have u1182 : truth profile.values (Atom.cut 2 24 35) = false :=
    forceHead (sat_cut_right profile.values 2 24 35) (fun tail => stripKnown (tail) u164)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 48 49 (by decide)) (fun tail => stripKnown (tail) u178)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_right profile.values 2 2 49) (fun tail => stripKnown (tail) u178)
  have u1152 : truth profile.values (Atom.cut 2 6 49) = false :=
    forceHead (sat_cut_right profile.values 2 6 49) (fun tail => stripKnown (tail) u178)
  have u1188 : truth profile.values (Atom.cut 2 10 49) = false :=
    forceHead (sat_cut_right profile.values 2 10 49) (fun tail => stripKnown (tail) u178)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_right profile.values 2 1 50) (fun tail => stripKnown (tail) u179)
  have u1153 : truth profile.values (Atom.cut 2 5 50) = false :=
    forceHead (sat_cut_right profile.values 2 5 50) (fun tail => stripKnown (tail) u179)
  have u1189 : truth profile.values (Atom.cut 2 9 50) = false :=
    forceHead (sat_cut_right profile.values 2 9 50) (fun tail => stripKnown (tail) u179)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (sat_cut_left profile.values 2 3 48) (fun tail => stripKnown (tail) u132)
  have u1155 : truth profile.values (Atom.cut 2 3 52) = false :=
    forceHead (sat_cut_left profile.values 2 3 52) (fun tail => stripKnown (tail) u132)
  have u1191 : truth profile.values (Atom.cut 2 3 56) = false :=
    forceHead (sat_cut_left profile.values 2 3 56) (fun tail => stripKnown (tail) u132)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 17 (by decide)) (fun tail => stripKnown (tail) u146)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_left profile.values 2 17 34) (fun tail => stripKnown (tail) u146)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_left profile.values 2 17 36) (fun tail => stripKnown (tail) u146)
  have u1149 : truth profile.values (Atom.cut 2 17 38) = false :=
    forceHead (sat_cut_left profile.values 2 17 38) (fun tail => stripKnown (tail) u146)
  have u1185 : truth profile.values (Atom.cut 2 17 42) = false :=
    forceHead (sat_cut_left profile.values 2 17 42) (fun tail => stripKnown (tail) u146)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_left profile.values 2 18 33) (fun tail => stripKnown (tail) u147)
  have u1148 : truth profile.values (Atom.cut 2 18 37) = false :=
    forceHead (sat_cut_left profile.values 2 18 37) (fun tail => stripKnown (tail) u147)
  have u1184 : truth profile.values (Atom.cut 2 18 41) = false :=
    forceHead (sat_cut_left profile.values 2 18 41) (fun tail => stripKnown (tail) u147)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 33 (by decide)) (fun tail => stripKnown (tail) u162)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_right profile.values 2 20 33) (fun tail => stripKnown (tail) u162)
  have u1144 : truth profile.values (Atom.cut 2 22 33) = false :=
    forceHead (sat_cut_right profile.values 2 22 33) (fun tail => stripKnown (tail) u162)
  have u1180 : truth profile.values (Atom.cut 2 26 33) = false :=
    forceHead (sat_cut_right profile.values 2 26 33) (fun tail => stripKnown (tail) u162)
  have u1110 : truth profile.values (Atom.pool 2 49) = false :=
    forceHead (stripKnown (step7313 profile) u162) (fun tail => tail)
  have u1145 : truth profile.values (Atom.cut 2 21 34) = false :=
    forceHead (sat_cut_right profile.values 2 21 34) (fun tail => stripKnown (tail) u163)
  have u1181 : truth profile.values (Atom.cut 2 25 34) = false :=
    forceHead (sat_cut_right profile.values 2 25 34) (fun tail => stripKnown (tail) u163)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (sat_cut_right profile.values 2 5 48) (fun tail => stripKnown (tail) u177)
  have u1151 : truth profile.values (Atom.cut 2 7 48) = false :=
    forceHead (sat_cut_right profile.values 2 7 48) (fun tail => stripKnown (tail) u177)
  have u1187 : truth profile.values (Atom.cut 2 11 48) = false :=
    forceHead (sat_cut_right profile.values 2 11 48) (fun tail => stripKnown (tail) u177)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) u130)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) u130)
  have u1157 : truth profile.values (Atom.cut 2 1 54) = false :=
    forceHead (sat_cut_left profile.values 2 1 54) (fun tail => stripKnown (tail) u130)
  have u1193 : truth profile.values (Atom.cut 2 1 58) = false :=
    forceHead (sat_cut_left profile.values 2 1 58) (fun tail => stripKnown (tail) u130)
  have u1156 : truth profile.values (Atom.cut 2 2 53) = false :=
    forceHead (sat_cut_left profile.values 2 2 53) (fun tail => stripKnown (tail) u131)
  have u1192 : truth profile.values (Atom.cut 2 2 57) = false :=
    forceHead (sat_cut_left profile.values 2 2 57) (fun tail => stripKnown (tail) u131)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (sat_cut_right profile.values 2 9 16) (fun tail => stripKnown (tail) u145)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (sat_cut_left profile.values 2 16 37) (fun tail => stripKnown (tail) u145)
  have u1150 : truth profile.values (Atom.cut 2 16 39) = false :=
    forceHead (sat_cut_left profile.values 2 16 39) (fun tail => stripKnown (tail) u145)
  have u1186 : truth profile.values (Atom.cut 2 16 43) = false :=
    forceHead (sat_cut_left profile.values 2 16 43) (fun tail => stripKnown (tail) u145)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (sat_cut_right profile.values 2 21 32) (fun tail => stripKnown (tail) u161)
  have u1143 : truth profile.values (Atom.cut 2 23 32) = false :=
    forceHead (sat_cut_right profile.values 2 23 32) (fun tail => stripKnown (tail) u161)
  have u1179 : truth profile.values (Atom.cut 2 27 32) = false :=
    forceHead (sat_cut_right profile.values 2 27 32) (fun tail => stripKnown (tail) u161)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (sat_pool profile.values 2 53) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1127) u1128) u1129) u1130) u1131) inv1132) u1133)
  have u1158 : truth profile.values (Atom.pool 2 55) = false :=
    forceHead (sat_pool profile.values 2 55) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1143) u1144) u1145) u1146) u1147) u1148) u1149) u1150) u1151) u1152) u1153) inv1154) u1155) u1156) u1157)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (sat_bad_pool profile.values 2 0 49) (fun tail => stripKnown (tail) u1110)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (sat_pool profile.values 2 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u973) inv974) u975)
  have u1194 : truth profile.values (Atom.pool 2 59) = false :=
    forceHead (sat_pool profile.values 2 59) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1179) u1180) u1181) u1182) u1183) u1184) u1185) u1186) u1187) u1188) u1189) inv1190) u1191) u1192) u1193)
  have u1419 : truth profile.values (Atom.bad 2 0 51) = false :=
    forceHead (sat_bad_pool profile.values 2 0 51) (fun tail => stripKnown (tail) u1122)
  have u3096 : truth profile.values (Atom.bad 2 49 53) = false :=
    forceHead (sat_bad_pool profile.values 2 49 53) (fun tail => stripKnown (tail) u1134)
  have u3059 : truth profile.values (Atom.bad 2 17 55) = false :=
    forceHead (sat_bad_pool profile.values 2 17 55) (fun tail => stripKnown (tail) u1158)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 39) inv1807) (fun tail => stripKnown (stripKnown (tail) u1809) inv1810)
  have u3060 : truth profile.values (Atom.bad 2 17 25) = false :=
    forceHead (sat_bad_pool profile.values 2 17 25) (fun tail => stripKnown (tail) u976)
  have u3095 : truth profile.values (Atom.bad 2 49 59) = false :=
    forceHead (sat_bad_pool profile.values 2 49 59) (fun tail => stripKnown (tail) u1194)
  have u1418 : truth profile.values (Atom.bad 1 12 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 36) inv1417) (fun tail => stripKnown (stripKnown (tail) u1419) inv1420)
  have u2239 : truth profile.values (Atom.bad 1 4 53) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 659) inv2575) inv2574) inv2240) (fun tail => stripKnown (stripKnown (tail) u3095) u3096)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 63) u1808) (fun tail => tail)
  have u2316 : truth profile.values (Atom.bad 1 8 46) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 191) inv2443) inv2442) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2315) u3059) u3060)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 63) u1418) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 4 53) u2239) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (sat_cut_left profile.values 1 14 32) (fun tail => stripKnown (tail) u79)
  have u730 : truth profile.values (Atom.pool 1 46) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 8 46) u2316) (fun tail => tail)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_left profile.values 1 12 34) (fun tail => stripKnown (tail) u77)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 46) u730) u723) u724) inv725) inv726) u727) u728) inv729

theorem step7331 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), true), ((Atom.bad 0 58 63), true), ((Atom.bad 0 46 63), true), ((Atom.bad 0 51 63), true), ((Atom.bad 0 42 63), true), ((Atom.bad 0 38 46), true), ((Atom.bad 0 38 55), true), ((Atom.bad 0 38 63), true), ((Atom.pool 0 51), false), ((Atom.value 0 33), true), ((Atom.value 1 10), true), ((Atom.value 1 8), true), ((Atom.value 1 2), true), ((Atom.pool 1 51), true)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), true)) (List.Mem.head _) h)
  have inv2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 58 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2382 : truth profile.values (Atom.bad 0 46 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 46 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1417 : truth profile.values (Atom.bad 0 51 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 51 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 42 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2443 : truth profile.values (Atom.bad 0 38 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2442 : truth profile.values (Atom.bad 0 38 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv764 : truth profile.values (Atom.pool 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have u50 : truth profile.values (Atom.value 0 49) = true :=
    forceHead (step7328 profile) (fun tail => stripKnown (stripKnown (tail) inv406) inv34)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    forceHead (sat_bad_own profile.values 0 49 63) (fun tail => stripKnown (tail) u50)
  have u1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    forceHead (sat_bad_pool profile.values 1 0 51) (fun tail => stripKnown (tail) inv764)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_right profile.values 1 4 8) (fun tail => stripKnown (tail) inv73)
  have u570 : truth profile.values (Atom.pool 1 12) = false :=
    forceHead (sat_pool profile.values 1 12) (fun tail => stripKnown (tail) u569)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = false :=
    forceHead (sat_bad_pool profile.values 1 0 12) (fun tail => stripKnown (tail) u570)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 72) inv1417) u1584) u1585) (fun tail => tail)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 12 63) u1586) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 12 (by decide)) (fun tail => stripKnown (tail) u141)
  have u1033 : truth profile.values (Atom.cut 2 4 32) = false :=
    forceHead (sat_cut_left profile.values 2 4 32) (fun tail => stripKnown (tail) u133)
  have u1034 : truth profile.values (Atom.pool 2 36) = false :=
    forceHead (sat_pool profile.values 2 36) (fun tail => stripKnown (tail) u1033)
  have u1378 : truth profile.values (Atom.bad 2 0 36) = false :=
    forceHead (sat_bad_pool profile.values 2 0 36) (fun tail => stripKnown (tail) u1034)
  have u935 : truth profile.values (Atom.cut 2 2 12) = false :=
    forceHead (sat_cut_right profile.values 2 2 12) (fun tail => stripKnown (tail) u141)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 12 (by decide)) (fun tail => stripKnown (tail) u141)
  have u933 : truth profile.values (Atom.cut 2 6 8) = false :=
    forceHead (sat_cut_right profile.values 2 6 8) (fun tail => stripKnown (tail) u137)
  have u934 : truth profile.values (Atom.cut 2 4 10) = false :=
    forceHead (sat_cut_left profile.values 2 4 10) (fun tail => stripKnown (tail) u133)
  have u936 : truth profile.values (Atom.pool 2 14) = false :=
    forceHead (sat_pool profile.values 2 14) (fun tail => stripKnown (stripKnown (stripKnown (tail) u933) u934) u935)
  have u1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    forceHead (sat_bad_pool profile.values 2 0 14) (fun tail => stripKnown (tail) u936)
  have u927 : truth profile.values (Atom.cut 2 4 8) = false :=
    forceHead (sat_cut_left profile.values 2 4 8) (fun tail => stripKnown (tail) u133)
  have u928 : truth profile.values (Atom.pool 2 12) = false :=
    forceHead (sat_pool profile.values 2 12) (fun tail => stripKnown (tail) u927)
  have u1420 : truth profile.values (Atom.bad 2 0 12) = false :=
    forceHead (sat_bad_pool profile.values 2 0 12) (fun tail => stripKnown (tail) u928)
  have u911 : truth profile.values (Atom.cut 2 1 4) = false :=
    forceHead (sat_cut_right profile.values 2 1 4) (fun tail => stripKnown (tail) u133)
  have u912 : truth profile.values (Atom.pool 2 5) = false :=
    forceHead (sat_pool profile.values 2 5) (fun tail => stripKnown (tail) u911)
  have u1681 : truth profile.values (Atom.bad 2 0 5) = false :=
    forceHead (sat_bad_pool profile.values 2 0 5) (fun tail => stripKnown (tail) u912)
  have u1071 : truth profile.values (Atom.cut 2 4 40) = false :=
    forceHead (sat_cut_left profile.values 2 4 40) (fun tail => stripKnown (tail) u133)
  have u1070 : truth profile.values (Atom.cut 2 8 36) = false :=
    forceHead (sat_cut_left profile.values 2 8 36) (fun tail => stripKnown (tail) u137)
  have u1069 : truth profile.values (Atom.cut 2 12 32) = false :=
    forceHead (sat_cut_left profile.values 2 12 32) (fun tail => stripKnown (tail) u141)
  have u1072 : truth profile.values (Atom.pool 2 44) = false :=
    forceHead (sat_pool profile.values 2 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1069) u1070) u1071)
  have u1474 : truth profile.values (Atom.bad 2 8 44) = false :=
    forceHead (sat_bad_pool profile.values 2 8 44) (fun tail => stripKnown (tail) u1072)
  have u1190 : truth profile.values (Atom.cut 2 8 51) = false :=
    forceHead (sat_cut_left profile.values 2 8 51) (fun tail => stripKnown (tail) u137)
  have u1176 : truth profile.values (Atom.cut 2 8 50) = false :=
    forceHead (sat_cut_left profile.values 2 8 50) (fun tail => stripKnown (tail) u137)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (sat_cut_left profile.values 2 8 38) (fun tail => stripKnown (tail) u137)
  have u1058 : truth profile.values (Atom.cut 2 8 34) = false :=
    forceHead (sat_cut_left profile.values 2 8 34) (fun tail => stripKnown (tail) u137)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (sat_cut_left profile.values 2 8 19) (fun tail => stripKnown (tail) u137)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (sat_cut_left profile.values 2 8 18) (fun tail => stripKnown (tail) u137)
  have u974 : truth profile.values (Atom.cut 2 8 17) = false :=
    forceHead (sat_cut_left profile.values 2 8 17) (fun tail => stripKnown (tail) u137)
  have u923 : truth profile.values (Atom.cut 2 3 8) = false :=
    forceHead (sat_cut_right profile.values 2 3 8) (fun tail => stripKnown (tail) u137)
  have u1154 : truth profile.values (Atom.cut 2 4 51) = false :=
    forceHead (sat_cut_left profile.values 2 4 51) (fun tail => stripKnown (tail) u133)
  have u1132 : truth profile.values (Atom.cut 2 4 49) = false :=
    forceHead (sat_cut_left profile.values 2 4 49) (fun tail => stripKnown (tail) u133)
  have u1125 : truth profile.values (Atom.cut 2 4 48) = false :=
    forceHead (sat_cut_left profile.values 2 4 48) (fun tail => stripKnown (tail) u133)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (sat_cut_left profile.values 2 4 42) (fun tail => stripKnown (tail) u133)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u956 : truth profile.values (Atom.cut 2 4 17) = false :=
    forceHead (sat_cut_left profile.values 2 4 17) (fun tail => stripKnown (tail) u133)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (sat_cut_left profile.values 2 12 34) (fun tail => stripKnown (tail) u141)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) inv34)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    forceHead (sat_bad_pool profile.values 0 0 49) (fun tail => stripKnown (tail) u394)
  have u577 : truth profile.values (Atom.cut 1 2 12) = false :=
    forceHead (sat_cut_left profile.values 1 2 12) (fun tail => stripKnown (tail) inv67)
  have u575 : truth profile.values (Atom.cut 1 6 8) = false :=
    forceHead (sat_cut_right profile.values 1 6 8) (fun tail => stripKnown (tail) inv73)
  have u576 : truth profile.values (Atom.cut 1 4 10) = false :=
    forceHead (sat_cut_right profile.values 1 4 10) (fun tail => stripKnown (tail) inv75)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (sat_pool profile.values 1 14) (fun tail => stripKnown (stripKnown (stripKnown (tail) u575) u576) u577)
  have u2240 : truth profile.values (Atom.bad 1 4 14) = false :=
    forceHead (sat_bad_pool profile.values 1 4 14) (fun tail => stripKnown (tail) u578)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_left profile.values 1 10 36) (fun tail => stripKnown (tail) inv75)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) inv75)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_left profile.values 1 8 48) (fun tail => stripKnown (tail) inv73)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_left profile.values 1 8 38) (fun tail => stripKnown (tail) inv73)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_left profile.values 1 8 36) (fun tail => stripKnown (tail) inv73)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) inv73)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) inv73)
  have u798 : truth profile.values (Atom.cut 1 2 53) = false :=
    forceHead (sat_cut_left profile.values 1 2 53) (fun tail => stripKnown (tail) inv67)
  have u729 : truth profile.values (Atom.cut 1 2 44) = false :=
    forceHead (sat_cut_left profile.values 1 2 44) (fun tail => stripKnown (tail) inv67)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (sat_cut_left profile.values 1 2 36) (fun tail => stripKnown (tail) inv67)
  have u584 : truth profile.values (Atom.cut 1 2 13) = false :=
    forceHead (sat_cut_left profile.values 1 2 13) (fun tail => stripKnown (tail) inv67)
  have u558 : truth profile.values (Atom.cut 1 2 5) = false :=
    forceHead (sat_cut_left profile.values 1 2 5) (fun tail => stripKnown (tail) inv67)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) inv764)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (sat_cut_right profile.values 1 1 24) (fun tail => stripKnown (tail) inv89)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (sat_cut_left profile.values 1 24 32) (fun tail => stripKnown (tail) inv89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) inv89) (fun tail => tail)
  have u587 : truth profile.values (Atom.cut 1 1 16) = false :=
    forceHead (sat_cut_right profile.values 1 1 16) (fun tail => stripKnown (tail) u81)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_left profile.values 1 16 32) (fun tail => stripKnown (tail) u81)
  have u792 : truth profile.values (Atom.cut 1 16 39) = false :=
    forceHead (sat_cut_left profile.values 1 16 39) (fun tail => stripKnown (tail) u81)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) u81)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (sat_pool profile.values 1 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u615) u616) u617)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u588 : truth profile.values (Atom.pool 1 17) = false :=
    forceHead (sat_pool profile.values 1 17) (fun tail => stripKnown (tail) u587)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u2315 : truth profile.values (Atom.bad 1 8 25) = false :=
    forceHead (sat_bad_pool profile.values 1 8 25) (fun tail => stripKnown (tail) u618)
  have u2350 : truth profile.values (Atom.bad 1 0 17) = false :=
    forceHead (sat_bad_pool profile.values 1 0 17) (fun tail => stripKnown (tail) u588)
  have u1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    forceHead (sat_bad_pool profile.values 1 0 48) (fun tail => stripKnown (tail) u748)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = false :=
    forceHead (sat_bad_pool profile.values 1 0 56) (fun tail => stripKnown (tail) u804)
  have u3 : truth profile.values (Atom.value 0 2) = true :=
    forceHead (step7327 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv89) u1810) u1084) u996) u1086) u998) u1082) u994) inv2382) inv2410) inv406) inv34) inv75) inv73) inv67) inv764)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 3 (by decide)) u3) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 6 (by decide)) u3) (fun tail => tail)
  have u11 : truth profile.values (Atom.value 0 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 10 (by decide)) u3) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 11 (by decide)) u4) (fun tail => tail)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) u4) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 14 (by decide)) u7) (fun tail => tail)
  have u27 : truth profile.values (Atom.value 0 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 10 26 (by decide)) u11) (fun tail => tail)
  have u2574 : truth profile.values (Atom.bad 0 10 59) = false :=
    forceHead (sat_bad_own profile.values 0 10 59) (fun tail => stripKnown (tail) u11)
  have u2575 : truth profile.values (Atom.bad 0 10 14) = false :=
    forceHead (sat_bad_own profile.values 0 10 14) (fun tail => stripKnown (tail) u11)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u28 : truth profile.values (Atom.value 0 27) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 11 27 (by decide)) u12) (fun tail => tail)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u1469 : truth profile.values (Atom.bad 0 19 55) = false :=
    forceHead (sat_bad_own profile.values 0 19 55) (fun tail => stripKnown (tail) u20)
  have u1470 : truth profile.values (Atom.bad 0 19 27) = false :=
    forceHead (sat_bad_own profile.values 0 19 27) (fun tail => stripKnown (tail) u20)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    forceHead (sat_bad_own profile.values 0 14 63) (fun tail => stripKnown (tail) u15)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) u27)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = false :=
    forceHead (sat_bad_own profile.values 0 15 63) (fun tail => stripKnown (tail) u16)
  have u1375 : truth profile.values (Atom.bad 0 27 63) = false :=
    forceHead (sat_bad_own profile.values 0 27 63) (fun tail => stripKnown (tail) u28)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (step7330 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2575) u2574) u2315) u1807) u1810) u1420) u1190) u974) u1154) u1132) inv1417) inv2443) inv2442) u2240) u725) u726) u729)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u2676 : truth profile.values (Atom.bad 0 12 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 656) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1585) u1584) u3192)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 12 63) u2676) (fun tail => tail)
  have u219 : truth profile.values (Atom.cut 0 2 12) = false :=
    forceHead (sat_cut_right profile.values 0 2 12) (fun tail => stripKnown (tail) u13)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = true :=
    forceHead (step7314 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1807) u1595) u1810) u219) u3024) u1594)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 63) u1808) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u585 : truth profile.values (Atom.cut 1 1 14) = false :=
    forceHead (sat_cut_right profile.values 1 1 14) (fun tail => stripKnown (tail) u79)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (sat_cut_left profile.values 1 14 32) (fun tail => stripKnown (tail) u79)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u559 : truth profile.values (Atom.cut 1 1 6) = false :=
    forceHead (sat_cut_right profile.values 1 1 6) (fun tail => stripKnown (tail) u71)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_left profile.values 1 6 9) (fun tail => stripKnown (tail) u71)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_left profile.values 1 6 32) (fun tail => stripKnown (tail) u71)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  have u794 : truth profile.values (Atom.cut 1 6 49) = false :=
    forceHead (sat_cut_left profile.values 1 6 49) (fun tail => stripKnown (tail) u71)
  have u583 : truth profile.values (Atom.cut 1 3 12) = false :=
    forceHead (sat_cut_right profile.values 1 3 12) (fun tail => stripKnown (tail) u77)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (sat_cut_left profile.values 1 12 32) (fun tail => stripKnown (tail) u77)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_left profile.values 1 12 34) (fun tail => stripKnown (tail) u77)
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_right profile.values 1 3 4) (fun tail => stripKnown (tail) u69)
  have u582 : truth profile.values (Atom.cut 1 4 11) = false :=
    forceHead (sat_cut_left profile.values 1 4 11) (fun tail => stripKnown (tail) u69)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_left profile.values 1 4 40) (fun tail => stripKnown (tail) u69)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u796 : truth profile.values (Atom.cut 1 4 51) = false :=
    forceHead (sat_cut_left profile.values 1 4 51) (fun tail => stripKnown (tail) u69)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (sat_pool profile.values 1 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u557) u558) u559)
  have u586 : truth profile.values (Atom.pool 1 15) = false :=
    forceHead (sat_pool profile.values 1 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u579) u580) u581) u582) u583) u584) u585)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (sat_pool profile.values 1 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u723) u724) u725) u726) u727) u728) u729)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    forceHead (sat_bad_pool profile.values 1 0 7) (fun tail => stripKnown (tail) u560)
  have u1293 : truth profile.values (Atom.bad 1 0 15) = false :=
    forceHead (sat_bad_pool profile.values 1 0 15) (fun tail => stripKnown (tail) u586)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u1472 : truth profile.values (Atom.bad 1 36 44) = false :=
    forceHead (sat_bad_pool profile.values 1 36 44) (fun tail => stripKnown (tail) u714)
  have u2351 : truth profile.values (Atom.bad 1 0 46) = false :=
    forceHead (sat_bad_pool profile.values 1 0 46) (fun tail => stripKnown (tail) u730)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 702) u1313) u1369) u1370) (fun tail => tail)
  have u1295 : truth profile.values (Atom.bad 2 48 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 648) u1277) u1293) u1294) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 218) inv2410) u2283) u2282) (fun tail => tail)
  have u3043 : truth profile.values (Atom.bad 2 17 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 164) inv2382) u2351) u2350) (fun tail => tail)
  have u185 : truth profile.values (Atom.value 2 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 56 63) u1371) (fun tail => tail)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 48 63) u1295) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 25 63) u3075) (fun tail => tail)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 17 63) u3043) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    forceHead (sat_cut_right profile.values 2 2 56) (fun tail => stripKnown (tail) u185)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 48 (by decide)) (fun tail => stripKnown (tail) u177)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 48 (by decide)) (fun tail => stripKnown (tail) u177)
  have u1109 : truth profile.values (Atom.cut 2 1 48) = false :=
    forceHead (sat_cut_right profile.values 2 1 48) (fun tail => stripKnown (tail) u177)
  have u1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    forceHead (sat_cut_right profile.values 2 10 48) (fun tail => stripKnown (tail) u177)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_right profile.values 2 2 25) (fun tail => stripKnown (tail) u154)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 17 (by decide)) (fun tail => stripKnown (tail) u146)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_right profile.values 2 10 17) (fun tail => stripKnown (tail) u146)
  have u1107 : truth profile.values (Atom.cut 2 17 32) = false :=
    forceHead (sat_cut_left profile.values 2 17 32) (fun tail => stripKnown (tail) u146)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_right profile.values 2 2 24) (fun tail => stripKnown (tail) u153)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_right profile.values 2 3 24) (fun tail => stripKnown (tail) u153)
  have u1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    forceHead (sat_cut_left profile.values 2 24 34) (fun tail => stripKnown (tail) u153)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_right profile.values 2 2 40) (fun tail => stripKnown (tail) u169)
  have u1173 : truth profile.values (Atom.cut 2 18 40) = false :=
    forceHead (sat_cut_right profile.values 2 18 40) (fun tail => stripKnown (tail) u169)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (sat_cut_right profile.values 2 5 16) (fun tail => stripKnown (tail) u145)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_right profile.values 2 10 16) (fun tail => stripKnown (tail) u145)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (sat_cut_right profile.values 2 11 16) (fun tail => stripKnown (tail) u145)
  have u1108 : truth profile.values (Atom.cut 2 16 33) = false :=
    forceHead (sat_cut_left profile.values 2 16 33) (fun tail => stripKnown (tail) u145)
  have u1124 : truth profile.values (Atom.cut 2 16 36) = false :=
    forceHead (sat_cut_left profile.values 2 16 36) (fun tail => stripKnown (tail) u145)
  have u1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    forceHead (sat_cut_left profile.values 2 16 42) (fun tail => stripKnown (tail) u145)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_right profile.values 2 5 32) (fun tail => stripKnown (tail) u161)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (sat_cut_right profile.values 2 10 32) (fun tail => stripKnown (tail) u161)
  have u1123 : truth profile.values (Atom.cut 2 20 32) = false :=
    forceHead (sat_cut_right profile.values 2 20 32) (fun tail => stripKnown (tail) u161)
  have u1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    forceHead (sat_cut_right profile.values 2 26 32) (fun tail => stripKnown (tail) u161)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_right profile.values 2 2 9) (fun tail => stripKnown (tail) u138)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) u130)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) u130)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) u130)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (sat_pool profile.values 2 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u955) u956) u957)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (sat_pool profile.values 2 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u977) u978) u979)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (sat_pool profile.values 2 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u982) u983) u984) u985) u986) u987)
  have u1110 : truth profile.values (Atom.pool 2 49) = false :=
    forceHead (sat_pool profile.values 2 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1107) u1108) u1109)
  have u1178 : truth profile.values (Atom.pool 2 58) = false :=
    forceHead (sat_pool profile.values 2 58) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1171) u1172) u1173) u1174) u1175) u1176) u1177)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (sat_pool profile.values 2 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1057) u1058) u1059)
  have u1126 : truth profile.values (Atom.pool 2 52) = false :=
    forceHead (sat_pool profile.values 2 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1123) u1124) u1125)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (sat_pool profile.values 2 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u923) u924) u925)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1377 : truth profile.values (Atom.bad 2 0 27) = false :=
    forceHead (sat_bad_pool profile.values 2 0 27) (fun tail => stripKnown (tail) u988)
  have u1473 : truth profile.values (Atom.bad 2 8 27) = false :=
    forceHead (sat_bad_pool profile.values 2 8 27) (fun tail => stripKnown (tail) u988)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (sat_bad_pool profile.values 2 0 49) (fun tail => stripKnown (tail) u1110)
  have u1682 : truth profile.values (Atom.bad 2 0 58) = false :=
    forceHead (sat_bad_pool profile.values 2 0 58) (fun tail => stripKnown (tail) u1178)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (sat_bad_pool profile.values 2 0 52) (fun tail => stripKnown (tail) u1126)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = false :=
    forceHead (sat_bad_pool profile.values 2 0 11) (fun tail => stripKnown (tail) u926)
  have u1376 : truth profile.values (Atom.bad 1 36 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 252) u1375) (fun tail => stripKnown (stripKnown (tail) u1377) u1378)
  have u1471 : truth profile.values (Atom.bad 1 36 55) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 306) u1469) u1470) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1472) u1473) u1474)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 325) u2384) (fun tail => stripKnown (stripKnown (tail) u1810) u1809)
  have u2467 : truth profile.values (Atom.bad 1 5 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 10) inv2466) (fun tail => stripKnown (stripKnown (tail) u1682) u1681)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 91) inv2474) (fun tail => stripKnown (stripKnown (tail) u1668) u1667)
  have u1390 : truth profile.values (Atom.bad 1 52 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 333) u1389) (fun tail => stripKnown (stripKnown (tail) u1391) u1392)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 36 63) u1376) (fun tail => tail)
  have u800 : truth profile.values (Atom.pool 1 55) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 36 55) u1471) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 49 63) u2385) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 5 63) u2467) (fun tail => tail)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 21 63) u2475) (fun tail => tail)
  have u117 : truth profile.values (Atom.value 1 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 52 63) u1390) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 36 (by decide)) (fun tail => stripKnown (tail) u101)
  have u789 : truth profile.values (Atom.cut 1 19 36) = false :=
    forceHead (sat_cut_right profile.values 1 19 36) (fun tail => stripKnown (tail) u101)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u795 : truth profile.values (Atom.cut 1 5 50) = false :=
    forceHead (sat_cut_left profile.values 1 5 50) (fun tail => stripKnown (tail) u70)
  have u790 : truth profile.values (Atom.cut 1 18 37) = false :=
    forceHead (sat_cut_right profile.values 1 18 37) (fun tail => stripKnown (tail) u102)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u787 : truth profile.values (Atom.cut 1 21 34) = false :=
    forceHead (sat_cut_left profile.values 1 21 34) (fun tail => stripKnown (tail) u86)
  have u797 : truth profile.values (Atom.cut 1 3 52) = false :=
    forceHead (sat_cut_right profile.values 1 3 52) (fun tail => stripKnown (tail) u117)
  have u785 : truth profile.values (Atom.cut 1 23 32) = false :=
    forceHead (sat_cut_right profile.values 1 23 32) (fun tail => stripKnown (tail) u97)
  have u791 : truth profile.values (Atom.cut 1 17 38) = false :=
    forceHead (sat_cut_left profile.values 1 17 38) (fun tail => stripKnown (tail) u82)
  have u786 : truth profile.values (Atom.cut 1 22 33) = false :=
    forceHead (sat_cut_right profile.values 1 22 33) (fun tail => stripKnown (tail) u98)
  have u793 : truth profile.values (Atom.cut 1 7 48) = false :=
    forceHead (sat_cut_right profile.values 1 7 48) (fun tail => stripKnown (tail) u113)
  have u799 : truth profile.values (Atom.cut 1 1 54) = false :=
    forceHead (sat_cut_left profile.values 1 1 54) (fun tail => stripKnown (tail) u66)
  have u788 : truth profile.values (Atom.cut 1 20 35) = false :=
    forceHead (sat_cut_left profile.values 1 20 35) (fun tail => stripKnown (tail) u85)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 55) u800) u785) u786) u787) u788) u789) u790) u791) u792) u793) u794) u795) u796) u797) u798) u799

theorem step7332 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 51), false), ((Atom.value 0 33), true), ((Atom.value 1 10), true), ((Atom.value 1 8), true), ((Atom.value 1 2), true), ((Atom.pool 1 51), true), ((Atom.bad 2 15 31), true), ((Atom.bad 2 15 47), true)] := by
  classical
  by_contra hfalse
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.head _) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv75 : truth profile.values (Atom.value 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv764 : truth profile.values (Atom.pool 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 31), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_right profile.values 0 2 33) (fun tail => stripKnown (tail) inv34)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u581 : truth profile.values (Atom.cut 1 5 10) = false :=
    forceHead (sat_cut_right profile.values 1 5 10) (fun tail => stripKnown (tail) inv75)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_right profile.values 1 4 8) (fun tail => stripKnown (tail) inv73)
  have u570 : truth profile.values (Atom.pool 1 12) = false :=
    forceHead (sat_pool profile.values 1 12) (fun tail => stripKnown (tail) u569)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = false :=
    forceHead (sat_bad_pool profile.values 1 0 12) (fun tail => stripKnown (tail) u570)
  have u1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    forceHead (sat_bad_pool profile.values 1 0 51) (fun tail => stripKnown (tail) inv764)
  have u35 : truth profile.values (Atom.value 0 34) = true :=
    forceHead (step7325 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv406) inv34) u581) inv73) inv67) inv764) inv3240) inv3241)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 35 (by decide)) u35) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 38 (by decide)) u35) (fun tail => tail)
  have u43 : truth profile.values (Atom.value 0 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 42 (by decide)) u35) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 35 39 (by decide)) u36) (fun tail => tail)
  have u52 : truth profile.values (Atom.value 0 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 35 51 (by decide)) u36) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u47 : truth profile.values (Atom.value 0 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 38 46 (by decide)) u39) (fun tail => tail)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    forceHead (sat_bad_own profile.values 0 38 63) (fun tail => stripKnown (tail) u39)
  have u2442 : truth profile.values (Atom.bad 0 38 55) = false :=
    forceHead (sat_bad_own profile.values 0 38 55) (fun tail => stripKnown (tail) u39)
  have u2443 : truth profile.values (Atom.bad 0 38 46) = false :=
    forceHead (sat_bad_own profile.values 0 38 46) (fun tail => stripKnown (tail) u39)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 42 58 (by decide)) u43) (fun tail => tail)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    forceHead (sat_bad_own profile.values 0 42 63) (fun tail => stripKnown (tail) u43)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1417 : truth profile.values (Atom.bad 0 51 63) = false :=
    forceHead (sat_bad_own profile.values 0 51 63) (fun tail => stripKnown (tail) u52)
  have u2382 : truth profile.values (Atom.bad 0 46 63) = false :=
    forceHead (sat_bad_own profile.values 0 46 63) (fun tail => stripKnown (tail) u47)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 72) u1417) u1584) u1585) (fun tail => tail)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 12 63) u1586) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 12 (by decide)) (fun tail => stripKnown (tail) u141)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 12 (by decide)) (fun tail => stripKnown (tail) u141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7331 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2466) u2382) u1417) u2474) u2443) u2442) u2410) inv406) inv34) inv75) inv73) inv67) inv764)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) u89) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) u1309) u1310) (fun tail => stripKnown (tail) u1312)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 117) u1431) u1432) (fun tail => stripKnown (tail) u1434)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (step7321 profile) (fun tail => stripKnown (stripKnown (tail) u1050) u1046)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u2676 : truth profile.values (Atom.bad 0 12 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 656) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1585) u1584) u3192)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 12 63) u2676) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_left profile.values 0 12 16) (fun tail => stripKnown (tail) u13)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) u5)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) u274) u275)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    forceHead (sat_bad_pool profile.values 0 0 28) (fun tail => stripKnown (tail) u276)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 611) u2870) u2869) u1432) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 35 63) u3182) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_right profile.values 2 2 33) (fun tail => stripKnown (tail) u162)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_right profile.values 2 1 34) (fun tail => stripKnown (tail) u163)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 35) u1032) u1029) u1030) u1031

theorem step7333 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), false), ((Atom.bad 0 0 28), true), ((Atom.value 2 12), true), ((Atom.bad 0 39 63), true), ((Atom.bad 0 0 35), true)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), false)) (List.Mem.head _) h)
  have inv2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 39 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 12 (by decide)) (fun tail => stripKnown (tail) inv141)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 12 (by decide)) (fun tail => stripKnown (tail) inv141)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) inv89) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) inv89)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) inv1309) u1310) (fun tail => stripKnown (tail) u1312)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 611) inv2870) inv2869) u1432) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 35 63) u3182) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 33 (by decide)) (fun tail => stripKnown (tail) u162)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 39) u1050) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1046) u1047) u1048) u1049)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 7 32) u1043) u161

theorem step7336 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 15 31), false)] := by
  classical
  by_contra hfalse
  have inv3240 : truth profile.values (Atom.bad 2 15 31) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 31), false)) (List.Mem.head _) h)
  have u144 : truth profile.values (Atom.value 2 15) = true :=
    forceHead (step7308 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 2 15 31) inv3240) u144

theorem step7337 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 15 47), false)] := by
  classical
  by_contra hfalse
  have inv3241 : truth profile.values (Atom.bad 2 15 47) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 47), false)) (List.Mem.head _) h)
  have u144 : truth profile.values (Atom.value 2 15) = true :=
    forceHead (step7308 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 2 15 47) inv3241) u144

theorem step7339 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 17), false), ((Atom.bad 0 0 49), true), ((Atom.cut 1 4 34), true), ((Atom.bad 0 0 14), true), ((Atom.bad 0 38 63), true), ((Atom.cut 1 2 36), true), ((Atom.bad 1 0 25), true)] := by
  classical
  by_contra hfalse
  have inv146 : truth profile.values (Atom.value 2 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 17), false)) (List.Mem.head _) h)
  have inv3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 49), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv682 : truth profile.values (Atom.cut 1 4 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3025 : truth profile.values (Atom.bad 0 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv683 : truth profile.values (Atom.cut 1 2 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 25 (by decide)) inv146) (fun tail => tail)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 49 (by decide)) inv146) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) u154)
  have u3046 : truth profile.values (Atom.bad 2 49 63) = false :=
    forceHead (sat_bad_own profile.values 2 49 63) (fun tail => stripKnown (tail) u178)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 218) inv2410) (fun tail => stripKnown (stripKnown (tail) inv2282) u3075)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 689) inv3025) inv3024) (fun tail => stripKnown (tail) u3046)
  have u684 : truth profile.values (Atom.pool 1 38) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 38) u2283) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 14 63) u1808) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 1 38) u684) (fun tail => stripKnown (stripKnown (tail) inv682) inv683)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 6 32) u681) u71

theorem step7342 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 16), false), ((Atom.value 1 32), false)] := by
  classical
  by_contra hfalse
  have inv17 : truth profile.values (Atom.value 0 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 16), false)) (List.Mem.head _) h)
  have inv97 : truth profile.values (Atom.value 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    forceHead (step7337 profile) (fun tail => tail)
  have u3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    forceHead (step7336 profile) (fun tail => tail)
  have u1290 : truth profile.values (Atom.bad 1 32 48) = false :=
    forceHead (sat_bad_own profile.values 1 32 48) (fun tail => stripKnown (tail) inv97)
  have u1289 : truth profile.values (Atom.bad 1 32 47) = false :=
    forceHead (sat_bad_own profile.values 1 32 47) (fun tail => stripKnown (tail) inv97)
  have u2790 : truth profile.values (Atom.bad 0 16 31) = false :=
    forceHead (sat_bad_own profile.values 0 16 31) (fun tail => stripKnown (tail) inv17)
  have u2791 : truth profile.values (Atom.bad 0 16 48) = false :=
    forceHead (sat_bad_own profile.values 0 16 48) (fun tail => stripKnown (tail) inv17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 323) u2791) u2790) u1290) u1289) u3240) u3241

theorem step7343 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 14), true), ((Atom.value 0 12), true), ((Atom.pool 0 15), false)] := by
  classical
  by_contra hfalse
  have inv15 : truth profile.values (Atom.value 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 14), true)) (List.Mem.head _) h)
  have inv13 : truth profile.values (Atom.value 0 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 12), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv228 : truth profile.values (Atom.pool 0 15) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 15), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) inv13)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (sat_cut_right profile.values 0 7 8) (fun tail => stripKnown (tail) u9)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) inv13)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) inv13)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_right profile.values 0 1 14) (fun tail => stripKnown (tail) inv15)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) u7)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (sat_cut_right profile.values 0 5 10) (fun tail => stripKnown (tail) u11)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (sat_cut_left profile.values 0 2 13) (fun tail => stripKnown (tail) u3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 15) inv228) u221) u222) u223) u224) u225) u226) u227

theorem step7344 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), false), ((Atom.bad 0 0 15), true)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), false)) (List.Mem.head _) h)
  have inv2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u3239 : truth profile.values (Atom.bad 2 15 63) = false :=
    forceHead (step7311 profile) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 32 48 (by decide)) inv97) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step7342 profile) (fun tail => stripKnown (tail) inv97)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = false :=
    forceHead (sat_bad_own profile.values 1 48 63) (fun tail => stripKnown (tail) u113)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_left profile.values 0 16 32) (fun tail => stripKnown (tail) u17)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 404) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2801) u1278) u3239)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 48) u2802) u390

theorem step7355 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 5), false), ((Atom.bad 0 8 56), true), ((Atom.bad 0 8 15), true), ((Atom.bad 0 50 63), true), ((Atom.bad 2 0 13), true), ((Atom.bad 2 48 56), true), ((Atom.cut 2 16 34), true)] := by
  classical
  by_contra hfalse
  have inv70 : truth profile.values (Atom.value 1 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 5), false)) (List.Mem.head _) h)
  have inv2783 : truth profile.values (Atom.bad 0 8 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 56), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2782 : truth profile.values (Atom.bad 0 8 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 50 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1635 : truth profile.values (Atom.bad 2 0 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 48 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 5 7 (by decide)) inv70) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 5 13 (by decide)) inv70) (fun tail => tail)
  have u2784 : truth profile.values (Atom.bad 1 7 15) = false :=
    forceHead (sat_bad_own profile.values 1 7 15) (fun tail => stripKnown (tail) u72)
  have u2785 : truth profile.values (Atom.bad 1 7 55) = false :=
    forceHead (sat_bad_own profile.values 1 7 55) (fun tail => stripKnown (tail) u72)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = false :=
    forceHead (sat_bad_own profile.values 1 13 63) (fun tail => stripKnown (tail) u78)
  have u1339 : truth profile.values (Atom.bad 2 48 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 661) inv2782) inv2783) u2784) u2785) inv1340) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 37) inv2494) u2495) (fun tail => stripKnown (tail) inv1635)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 48 55) u1339) (fun tail => tail)
  have u1114 : truth profile.values (Atom.pool 2 50) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 50) u1636) (fun tail => tail)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 48 (by decide)) (fun tail => stripKnown (tail) u177)
  have u1113 : truth profile.values (Atom.cut 2 2 48) = false :=
    forceHead (sat_cut_right profile.values 2 2 48) (fun tail => stripKnown (tail) u177)
  have u1111 : truth profile.values (Atom.cut 2 18 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 50) u1114) (fun tail => stripKnown (stripKnown (tail) inv1112) u1113)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 18 32) u1111) u161

theorem step7358 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 9), true), ((Atom.bad 2 5 29), true), ((Atom.bad 2 17 21), true), ((Atom.bad 2 0 60), true), ((Atom.bad 2 0 30), true), ((Atom.bad 2 0 52), true), ((Atom.bad 2 0 22), true), ((Atom.cut 2 8 33), true), ((Atom.cut 2 3 8), true), ((Atom.cut 2 4 49), true), ((Atom.cut 2 20 33), true), ((Atom.value 1 2), false), ((Atom.cut 2 16 37), true)] := by
  classical
  by_contra hfalse
  have inv138 : truth profile.values (Atom.value 2 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 9), true)) (List.Mem.head _) h)
  have inv3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 29), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3092 : truth profile.values (Atom.bad 2 17 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 17 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1438 : truth profile.values (Atom.bad 2 0 60) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 60), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 30), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1054 : truth profile.values (Atom.cut 2 8 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv923 : truth profile.values (Atom.cut 2 3 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 8), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1132 : truth profile.values (Atom.cut 2 4 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u71 : truth profile.values (Atom.value 1 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 6 (by decide)) inv67) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 14 (by decide)) u71) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 14 30 (by decide)) u79) (fun tail => tail)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 10 (by decide)) inv67) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 42 (by decide)) u75) (fun tail => tail)
  have u1969 : truth profile.values (Atom.bad 1 42 46) = false :=
    forceHead (sat_bad_own profile.values 1 42 46) (fun tail => stripKnown (tail) u107)
  have u1968 : truth profile.values (Atom.bad 1 42 59) = false :=
    forceHead (sat_bad_own profile.values 1 42 59) (fun tail => stripKnown (tail) u107)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u87 : truth profile.values (Atom.value 1 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 22 (by decide)) u71) (fun tail => tail)
  have u1776 : truth profile.values (Atom.bad 1 22 63) = false :=
    forceHead (sat_bad_own profile.values 1 22 63) (fun tail => stripKnown (tail) u87)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 3 (by decide)) inv67) (fun tail => tail)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 11 (by decide)) u68) (fun tail => tail)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = false :=
    forceHead (sat_bad_own profile.values 1 11 63) (fun tail => stripKnown (tail) u76)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 34 (by decide)) inv67) (fun tail => tail)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    forceHead (sat_bad_own profile.values 1 34 58) (fun tail => stripKnown (tail) u99)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (sat_bad_own profile.values 1 34 39) (fun tail => stripKnown (tail) u99)
  have u2011 : truth profile.values (Atom.bad 1 10 62) = false :=
    forceHead (sat_bad_own profile.values 1 10 62) (fun tail => stripKnown (tail) u75)
  have u2010 : truth profile.values (Atom.bad 1 10 11) = false :=
    forceHead (sat_bad_own profile.values 1 10 11) (fun tail => stripKnown (tail) u75)
  have u2667 : truth profile.values (Atom.bad 1 3 63) = false :=
    forceHead (sat_bad_own profile.values 1 3 63) (fun tail => stripKnown (tail) u68)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 9 (by decide)) (fun tail => stripKnown (tail) inv138)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_right profile.values 2 2 9) (fun tail => stripKnown (tail) inv138)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (sat_cut_left profile.values 2 9 32) (fun tail => stripKnown (tail) inv138)
  have u909 : truth profile.values (Atom.cut 2 1 2) = false :=
    forceHead (sat_cut_left profile.values 2 1 2) (fun tail => stripKnown (tail) u130)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) u130)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) u130)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) u130)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (sat_pool profile.values 2 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv923) u924) u925)
  have u910 : truth profile.values (Atom.pool 2 3) = false :=
    forceHead (sat_pool profile.values 2 3) (fun tail => stripKnown (tail) u909)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (sat_pool profile.values 2 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1053) inv1054) u1055)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = false :=
    forceHead (sat_bad_pool profile.values 2 0 11) (fun tail => stripKnown (tail) u926)
  have u3087 : truth profile.values (Atom.bad 2 1 11) = false :=
    forceHead (sat_bad_pool profile.values 2 1 11) (fun tail => stripKnown (tail) u926)
  have u1437 : truth profile.values (Atom.bad 2 0 3) = false :=
    forceHead (sat_bad_pool profile.values 2 0 3) (fun tail => stripKnown (tail) u910)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u2694 : truth profile.values (Atom.bad 0 52 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 31) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2695) inv1392) u1391)
  have u2666 : truth profile.values (Atom.bad 0 60 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 4) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2667) inv1438) u1437)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) inv1824)
  have u1775 : truth profile.values (Atom.bad 0 41 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 93) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1776) u1777) inv1778)
  have u53 : truth profile.values (Atom.value 0 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 52 63) u2694) (fun tail => tail)
  have u61 : truth profile.values (Atom.value 0 60) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 60 63) u2666) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u42 : truth profile.values (Atom.value 0 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 41 63) u1775) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u417 : truth profile.values (Atom.cut 0 1 52) = false :=
    forceHead (sat_cut_right profile.values 0 1 52) (fun tail => stripKnown (tail) u53)
  have u513 : truth profile.values (Atom.cut 0 10 52) = false :=
    forceHead (sat_cut_right profile.values 0 10 52) (fun tail => stripKnown (tail) u53)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 28 60 (by decide)) (fun tail => stripKnown (tail) u61)
  have u45 : truth profile.values (Atom.value 0 44) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 44 60 (by decide)) (fun tail => stripKnown (tail) u61)
  have u57 : truth profile.values (Atom.value 0 56) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 56 60 (by decide)) (fun tail => stripKnown (tail) u61)
  have u517 : truth profile.values (Atom.cut 0 2 60) = false :=
    forceHead (sat_cut_right profile.values 0 2 60) (fun tail => stripKnown (tail) u61)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u412 : truth profile.values (Atom.cut 0 20 33) = false :=
    forceHead (sat_cut_right profile.values 0 20 33) (fun tail => stripKnown (tail) u34)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 41 (by decide)) (fun tail => stripKnown (tail) u42)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 41 (by decide)) (fun tail => stripKnown (tail) u42)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u241 : truth profile.values (Atom.cut 0 1 20) = false :=
    forceHead (sat_cut_right profile.values 0 1 20) (fun tail => stripKnown (tail) u21)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u508 : truth profile.values (Atom.cut 0 20 42) = false :=
    forceHead (sat_cut_left profile.values 0 20 42) (fun tail => stripKnown (tail) u21)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (sat_cut_right profile.values 0 10 36) (fun tail => stripKnown (tail) u37)
  have u413 : truth profile.values (Atom.cut 0 17 36) = false :=
    forceHead (sat_cut_right profile.values 0 17 36) (fun tail => stripKnown (tail) u37)
  have u505 : truth profile.values (Atom.cut 0 26 36) = false :=
    forceHead (sat_cut_right profile.values 0 26 36) (fun tail => stripKnown (tail) u37)
  have u415 : truth profile.values (Atom.cut 0 5 48) = false :=
    forceHead (sat_cut_right profile.values 0 5 48) (fun tail => stripKnown (tail) u49)
  have u459 : truth profile.values (Atom.cut 0 10 48) = false :=
    forceHead (sat_cut_right profile.values 0 10 48) (fun tail => stripKnown (tail) u49)
  have u511 : truth profile.values (Atom.cut 0 14 48) = false :=
    forceHead (sat_cut_right profile.values 0 14 48) (fun tail => stripKnown (tail) u49)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u504 : truth profile.values (Atom.cut 0 28 34) = false :=
    forceHead (sat_cut_left profile.values 0 28 34) (fun tail => stripKnown (tail) u29)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (sat_cut_right profile.values 0 2 44) (fun tail => stripKnown (tail) u45)
  have u509 : truth profile.values (Atom.cut 0 18 44) = false :=
    forceHead (sat_cut_right profile.values 0 18 44) (fun tail => stripKnown (tail) u45)
  have u461 : truth profile.values (Atom.cut 0 2 56) = false :=
    forceHead (sat_cut_right profile.values 0 2 56) (fun tail => stripKnown (tail) u57)
  have u515 : truth profile.values (Atom.cut 0 6 56) = false :=
    forceHead (sat_cut_right profile.values 0 6 56) (fun tail => stripKnown (tail) u57)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) u33)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) u33)
  have u411 : truth profile.values (Atom.cut 0 21 32) = false :=
    forceHead (sat_cut_right profile.values 0 21 32) (fun tail => stripKnown (tail) u33)
  have u455 : truth profile.values (Atom.cut 0 26 32) = false :=
    forceHead (sat_cut_right profile.values 0 26 32) (fun tail => stripKnown (tail) u33)
  have u503 : truth profile.values (Atom.cut 0 30 32) = false :=
    forceHead (sat_cut_right profile.values 0 30 32) (fun tail => stripKnown (tail) u33)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_right profile.values 0 2 40) (fun tail => stripKnown (tail) u41)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_right profile.values 0 6 40) (fun tail => stripKnown (tail) u41)
  have u457 : truth profile.values (Atom.cut 0 18 40) = false :=
    forceHead (sat_cut_right profile.values 0 18 40) (fun tail => stripKnown (tail) u41)
  have u507 : truth profile.values (Atom.cut 0 22 40) = false :=
    forceHead (sat_cut_right profile.values 0 22 40) (fun tail => stripKnown (tail) u41)
  have u240 : truth profile.values (Atom.cut 0 4 17) = false :=
    forceHead (sat_cut_left profile.values 0 4 17) (fun tail => stripKnown (tail) u5)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u416 : truth profile.values (Atom.cut 0 4 49) = false :=
    forceHead (sat_cut_left profile.values 0 4 49) (fun tail => stripKnown (tail) u5)
  have u516 : truth profile.values (Atom.cut 0 4 58) = false :=
    forceHead (sat_cut_left profile.values 0 4 58) (fun tail => stripKnown (tail) u5)
  have u239 : truth profile.values (Atom.cut 0 5 16) = false :=
    forceHead (sat_cut_right profile.values 0 5 16) (fun tail => stripKnown (tail) u17)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u414 : truth profile.values (Atom.cut 0 16 37) = false :=
    forceHead (sat_cut_left profile.values 0 16 37) (fun tail => stripKnown (tail) u17)
  have u458 : truth profile.values (Atom.cut 0 16 42) = false :=
    forceHead (sat_cut_left profile.values 0 16 42) (fun tail => stripKnown (tail) u17)
  have u510 : truth profile.values (Atom.cut 0 16 46) = false :=
    forceHead (sat_cut_left profile.values 0 16 46) (fun tail => stripKnown (tail) u17)
  have u418 : truth profile.values (Atom.pool 0 53) = false :=
    forceHead (sat_pool profile.values 0 53) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u411) u412) u413) u414) u415) u416) u417)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u512 : truth profile.values (Atom.cut 0 12 50) = false :=
    forceHead (sat_cut_left profile.values 0 12 50) (fun tail => stripKnown (tail) u13)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u456 : truth profile.values (Atom.cut 0 24 34) = false :=
    forceHead (sat_cut_left profile.values 0 24 34) (fun tail => stripKnown (tail) u25)
  have u506 : truth profile.values (Atom.cut 0 24 38) = false :=
    forceHead (sat_cut_left profile.values 0 24 38) (fun tail => stripKnown (tail) u25)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_left profile.values 0 8 34) (fun tail => stripKnown (tail) u9)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (sat_cut_left profile.values 0 8 38) (fun tail => stripKnown (tail) u9)
  have u460 : truth profile.values (Atom.cut 0 8 50) = false :=
    forceHead (sat_cut_left profile.values 0 8 50) (fun tail => stripKnown (tail) u9)
  have u514 : truth profile.values (Atom.cut 0 8 54) = false :=
    forceHead (sat_cut_left profile.values 0 8 54) (fun tail => stripKnown (tail) u9)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (sat_pool profile.values 0 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u239) u240) u241)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2909 : truth profile.values (Atom.bad 0 52 53) = false :=
    forceHead (sat_bad_pool profile.values 0 52 53) (fun tail => stripKnown (tail) u418)
  have u518 : truth profile.values (Atom.pool 0 62) = false :=
    forceHead (sat_pool profile.values 0 62) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u503) u504) u505) u506) u507) u508) u509) u510) u511) u512) u513) u514) u515) u516) u517)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (sat_pool profile.values 0 58) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u455) u456) u457) u458) u459) u460) u461)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u2919 : truth profile.values (Atom.bad 0 4 21) = false :=
    forceHead (sat_bad_pool profile.values 0 4 21) (fun tail => stripKnown (tail) u242)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    forceHead (sat_bad_pool profile.values 0 0 21) (fun tail => stripKnown (tail) u242)
  have u2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    forceHead (sat_bad_pool profile.values 0 24 29) (fun tail => stripKnown (tail) u284)
  have u2910 : truth profile.values (Atom.bad 0 52 62) = false :=
    forceHead (sat_bad_pool profile.values 0 52 62) (fun tail => stripKnown (tail) u518)
  have u2920 : truth profile.values (Atom.bad 0 4 46) = false :=
    forceHead (sat_bad_pool profile.values 0 4 46) (fun tail => stripKnown (tail) u372)
  have u2932 : truth profile.values (Atom.bad 0 24 58) = false :=
    forceHead (sat_bad_pool profile.values 0 24 58) (fun tail => stripKnown (tail) u462)
  have u3091 : truth profile.values (Atom.bad 2 17 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 437) u2920) u2919) u1969) u1968) inv3092) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) u2972) u1666) (fun tail => tail)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 266) u2932) u2931) u1752) u1751) inv3154) (fun tail => tail)
  have u3088 : truth profile.values (Atom.bad 2 1 53) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 32) u2910) u2909) u2011) u2010) (fun tail => stripKnown (tail) u3087)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 17 59) u3091) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 21 63) u3143) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 39) u3153) (fun tail => tail)
  have u1134 : truth profile.values (Atom.pool 2 53) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 1 53) u3088) (fun tail => tail)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_left profile.values 2 17 36) (fun tail => stripKnown (tail) u146)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (sat_cut_left profile.values 2 21 32) (fun tail => stripKnown (tail) u150)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (sat_cut_left profile.values 2 5 48) (fun tail => stripKnown (tail) u134)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 53) u1134) u1127) inv1128) u1129) inv1130) u1131) inv1132) u1133

theorem step7363 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 1), false), ((Atom.value 2 28), false), ((Atom.value 1 34), false)] := by
  classical
  by_contra hfalse
  have inv2 : truth profile.values (Atom.value 0 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), false)) (List.Mem.head _) h)
  have inv157 : truth profile.values (Atom.value 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 28), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv99 : truth profile.values (Atom.value 1 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2061 : truth profile.values (Atom.bad 2 28 62) = false :=
    forceHead (sat_bad_own profile.values 2 28 62) (fun tail => stripKnown (tail) inv157)
  have u2060 : truth profile.values (Atom.bad 2 28 29) = false :=
    forceHead (sat_bad_own profile.values 2 28 29) (fun tail => stripKnown (tail) inv157)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = false :=
    forceHead (sat_bad_own profile.values 1 34 62) (fun tail => stripKnown (tail) inv99)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (sat_bad_own profile.values 1 34 35) (fun tail => stripKnown (tail) inv99)
  have u2056 : truth profile.values (Atom.bad 0 1 35) = false :=
    forceHead (sat_bad_own profile.values 0 1 35) (fun tail => stripKnown (tail) inv2)
  have u2057 : truth profile.values (Atom.bad 0 1 29) = false :=
    forceHead (sat_bad_own profile.values 0 1 29) (fun tail => stripKnown (tail) inv2)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 480) u2056) u2057) u2058) u2059) u2060) u2061

theorem step7364 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 33), false), ((Atom.value 2 28), false), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv34 : truth profile.values (Atom.value 0 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), false)) (List.Mem.head _) h)
  have inv157 : truth profile.values (Atom.value 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 28), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2055 : truth profile.values (Atom.bad 2 28 30) = false :=
    forceHead (sat_bad_own profile.values 2 28 30) (fun tail => stripKnown (tail) inv157)
  have u2054 : truth profile.values (Atom.bad 2 28 61) = false :=
    forceHead (sat_bad_own profile.values 2 28 61) (fun tail => stripKnown (tail) inv157)
  have u2053 : truth profile.values (Atom.bad 1 2 30) = false :=
    forceHead (sat_bad_own profile.values 1 2 30) (fun tail => stripKnown (tail) inv67)
  have u2052 : truth profile.values (Atom.bad 1 2 35) = false :=
    forceHead (sat_bad_own profile.values 1 2 35) (fun tail => stripKnown (tail) inv67)
  have u2050 : truth profile.values (Atom.bad 0 33 35) = false :=
    forceHead (sat_bad_own profile.values 0 33 35) (fun tail => stripKnown (tail) inv34)
  have u2051 : truth profile.values (Atom.bad 0 33 61) = false :=
    forceHead (sat_bad_own profile.values 0 33 61) (fun tail => stripKnown (tail) inv34)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 237) u2050) u2051) u2052) u2053) u2054) u2055

theorem step7365 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 4 24), false), ((Atom.bad 2 32 36), true), ((Atom.bad 2 0 28), true), ((Atom.bad 2 33 37), true), ((Atom.cut 2 1 34), true), ((Atom.value 2 28), false), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv275 : truth profile.values (Atom.cut 0 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 24), false)) (List.Mem.head _) h)
  have inv1384 : truth profile.values (Atom.bad 2 32 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 32 36), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3084 : truth profile.values (Atom.bad 2 33 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv157 : truth profile.values (Atom.value 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 28), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (step7364 profile) (fun tail => stripKnown (stripKnown (tail) inv157) inv67)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u317 : truth profile.values (Atom.cut 0 4 32) = false :=
    forceHead (sat_cut_right profile.values 0 4 32) (fun tail => stripKnown (tail) u33)
  have u318 : truth profile.values (Atom.pool 0 36) = false :=
    forceHead (sat_pool profile.values 0 36) (fun tail => stripKnown (tail) u317)
  have u2707 : truth profile.values (Atom.bad 0 4 36) = false :=
    forceHead (sat_bad_pool profile.values 0 4 36) (fun tail => stripKnown (tail) u318)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) u33)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 34 (by decide)) inv67) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7363 profile) (fun tail => stripKnown (stripKnown (tail) inv157) u99)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_right profile.values 0 4 33) (fun tail => stripKnown (tail) u34)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2923 : truth profile.values (Atom.bad 0 4 37) = false :=
    forceHead (sat_bad_pool profile.values 0 4 37) (fun tail => stripKnown (tail) u322)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 3 (by decide)) inv67) (fun tail => tail)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 11 (by decide)) u68) (fun tail => tail)
  have u92 : truth profile.values (Atom.value 1 27) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 11 27 (by decide)) u76) (fun tail => tail)
  have u2709 : truth profile.values (Atom.bad 1 27 59) = false :=
    forceHead (sat_bad_own profile.values 1 27 59) (fun tail => stripKnown (tail) u92)
  have u2708 : truth profile.values (Atom.bad 1 27 31) = false :=
    forceHead (sat_bad_own profile.values 1 27 31) (fun tail => stripKnown (tail) u92)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 10 (by decide)) inv67) (fun tail => tail)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 26 (by decide)) u75) (fun tail => tail)
  have u1981 : truth profile.values (Atom.bad 1 26 30) = false :=
    forceHead (sat_bad_own profile.values 1 26 30) (fun tail => stripKnown (tail) u91)
  have u1980 : truth profile.values (Atom.bad 1 26 59) = false :=
    forceHead (sat_bad_own profile.values 1 26 59) (fun tail => stripKnown (tail) u91)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 35 (by decide)) u68) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 4 24) inv275) (fun tail => tail)
  have u25 : truth profile.values (Atom.value 0 24) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 4 24) inv275) (fun tail => tail)
  have u2706 : truth profile.values (Atom.bad 0 4 31) = false :=
    forceHead (sat_bad_own profile.values 0 4 31) (fun tail => stripKnown (tail) u5)
  have u2924 : truth profile.values (Atom.bad 0 4 30) = false :=
    forceHead (sat_bad_own profile.values 0 4 30) (fun tail => stripKnown (tail) u5)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 24 28 (by decide)) u25) (fun tail => tail)
  have u1383 : truth profile.values (Atom.bad 2 32 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 598) u2706) u2707) u2708) u2709) inv1384) (fun tail => tail)
  have u3083 : truth profile.values (Atom.bad 2 33 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 599) u2924) u2923) u1981) u1980) inv3084) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 32 59) u1383) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 33 59) u3083) (fun tail => tail)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) u2669) inv1434) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) u161)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_right profile.values 2 2 33) (fun tail => stripKnown (tail) u162)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 35) u1032) u1029) u1030) inv1031

theorem step7366 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 5), true), ((Atom.value 2 9), true), ((Atom.value 2 28), false), ((Atom.cut 0 12 16), true), ((Atom.value 1 2), false), ((Atom.cut 2 12 16), true)] := by
  classical
  by_contra hfalse
  have inv134 : truth profile.values (Atom.value 2 5) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 5), true)) (List.Mem.head _) h)
  have inv138 : truth profile.values (Atom.value 2 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 9), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv157 : truth profile.values (Atom.value 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 28), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv273 : truth profile.values (Atom.cut 0 12 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 12 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv989 : truth profile.values (Atom.cut 2 12 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) inv138)
  have u1051 : truth profile.values (Atom.cut 2 8 32) = false :=
    forceHead (sat_cut_left profile.values 2 8 32) (fun tail => stripKnown (tail) u137)
  have u1052 : truth profile.values (Atom.pool 2 40) = false :=
    forceHead (sat_pool profile.values 2 40) (fun tail => stripKnown (tail) u1051)
  have u1308 : truth profile.values (Atom.bad 2 32 40) = false :=
    forceHead (sat_bad_pool profile.values 2 32 40) (fun tail => stripKnown (tail) u1052)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (sat_cut_left profile.values 2 9 32) (fun tail => stripKnown (tail) inv138)
  have u1054 : truth profile.values (Atom.cut 2 8 33) = false :=
    forceHead (sat_cut_left profile.values 2 8 33) (fun tail => stripKnown (tail) u137)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 9 (by decide)) (fun tail => stripKnown (tail) inv138)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) u130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (sat_pool profile.values 2 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1053) u1054) u1055)
  have u3052 : truth profile.values (Atom.bad 2 33 41) = false :=
    forceHead (sat_bad_pool profile.values 2 33 41) (fun tail => stripKnown (tail) u1056)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) inv157)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 3 (by decide)) inv67) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 35 (by decide)) u68) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 34 (by decide)) inv67) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7363 profile) (fun tail => stripKnown (stripKnown (tail) inv157) u99)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (step7364 profile) (fun tail => stripKnown (stripKnown (tail) inv157) inv67)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_right profile.values 0 2 33) (fun tail => stripKnown (tail) u34)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 481) u2869) (fun tail => stripKnown (stripKnown (tail) u2669) u1608)
  have u276 : truth profile.values (Atom.pool 0 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 28) u2870) (fun tail => tail)
  have u335 : truth profile.values (Atom.cut 0 8 32) = false :=
    forceHead (sat_cut_right profile.values 0 8 32) (fun tail => stripKnown (tail) u33)
  have u336 : truth profile.values (Atom.pool 0 40) = false :=
    forceHead (sat_pool profile.values 0 40) (fun tail => stripKnown (tail) u335)
  have u2771 : truth profile.values (Atom.bad 0 8 40) = false :=
    forceHead (sat_bad_pool profile.values 0 8 40) (fun tail => stripKnown (tail) u336)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_left profile.values 0 1 40) (fun tail => stripKnown (tail) u2)
  have u337 : truth profile.values (Atom.cut 0 9 32) = false :=
    forceHead (sat_cut_right profile.values 0 9 32) (fun tail => stripKnown (tail) u33)
  have u338 : truth profile.values (Atom.cut 0 8 33) = false :=
    forceHead (sat_cut_right profile.values 0 8 33) (fun tail => stripKnown (tail) u34)
  have u340 : truth profile.values (Atom.pool 0 41) = false :=
    forceHead (sat_pool profile.values 0 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u337) u338) u339)
  have u2994 : truth profile.values (Atom.bad 0 8 41) = false :=
    forceHead (sat_bad_pool profile.values 0 8 41) (fun tail => stripKnown (tail) u340)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 7 (by decide)) u68) (fun tail => tail)
  have u88 : truth profile.values (Atom.value 1 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 7 23 (by decide)) u72) (fun tail => tail)
  have u2773 : truth profile.values (Atom.bad 1 23 55) = false :=
    forceHead (sat_bad_own profile.values 1 23 55) (fun tail => stripKnown (tail) u88)
  have u2772 : truth profile.values (Atom.bad 1 23 31) = false :=
    forceHead (sat_bad_own profile.values 1 23 31) (fun tail => stripKnown (tail) u88)
  have u71 : truth profile.values (Atom.value 1 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 6 (by decide)) inv67) (fun tail => tail)
  have u87 : truth profile.values (Atom.value 1 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 22 (by decide)) u71) (fun tail => tail)
  have u1873 : truth profile.values (Atom.bad 1 22 30) = false :=
    forceHead (sat_bad_own profile.values 1 22 30) (fun tail => stripKnown (tail) u87)
  have u1872 : truth profile.values (Atom.bad 1 22 55) = false :=
    forceHead (sat_bad_own profile.values 1 22 55) (fun tail => stripKnown (tail) u87)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) inv134)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_left profile.values 2 5 32) (fun tail => stripKnown (tail) inv134)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u1033 : truth profile.values (Atom.cut 2 4 32) = false :=
    forceHead (sat_cut_left profile.values 2 4 32) (fun tail => stripKnown (tail) u133)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv989) u990) u991)
  have u1034 : truth profile.values (Atom.pool 2 36) = false :=
    forceHead (sat_pool profile.values 2 36) (fun tail => stripKnown (tail) u1033)
  have u3084 : truth profile.values (Atom.bad 2 33 37) = false :=
    forceHead (sat_bad_pool profile.values 2 33 37) (fun tail => stripKnown (tail) u1038)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1384 : truth profile.values (Atom.bad 2 32 36) = false :=
    forceHead (sat_bad_pool profile.values 2 32 36) (fun tail => stripKnown (tail) u1034)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (step7365 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1384) u1434) u3084) u1031) inv157) inv67)
  have u274 : truth profile.values (Atom.cut 0 8 20) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 28) u276) inv273) (fun tail => stripKnown (tail) u275)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 8 20) u274) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 8 20) u274) (fun tail => tail)
  have u2770 : truth profile.values (Atom.bad 0 8 31) = false :=
    forceHead (sat_bad_own profile.values 0 8 31) (fun tail => stripKnown (tail) u9)
  have u2995 : truth profile.values (Atom.bad 0 8 30) = false :=
    forceHead (sat_bad_own profile.values 0 8 30) (fun tail => stripKnown (tail) u9)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 28 (by decide)) u21) (fun tail => tail)
  have u1307 : truth profile.values (Atom.bad 2 32 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 580) u2770) u2771) u2772) u2773) u1308) (fun tail => tail)
  have u3051 : truth profile.values (Atom.bad 2 33 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 581) u2995) u2994) u1873) u1872) u3052) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 32 55) u1307) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 33 55) u3051) (fun tail => tail)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) u2669) u1434) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) u161)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_right profile.values 2 2 33) (fun tail => stripKnown (tail) u162)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 35) u1032) u1029) u1030) u1031

theorem step7367 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 5), false), ((Atom.value 0 8), false), ((Atom.value 1 50), false)] := by
  classical
  by_contra hfalse
  have inv134 : truth profile.values (Atom.value 2 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 5), false)) (List.Mem.head _) h)
  have inv9 : truth profile.values (Atom.value 0 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 8), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv115 : truth profile.values (Atom.value 1 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 50), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2944 : truth profile.values (Atom.bad 0 8 58) = false :=
    forceHead (sat_bad_own profile.values 0 8 58) (fun tail => stripKnown (tail) inv9)
  have u2943 : truth profile.values (Atom.bad 0 8 13) = false :=
    forceHead (sat_bad_own profile.values 0 8 13) (fun tail => stripKnown (tail) inv9)
  have u1734 : truth profile.values (Atom.bad 1 50 58) = false :=
    forceHead (sat_bad_own profile.values 1 50 58) (fun tail => stripKnown (tail) inv115)
  have u1733 : truth profile.values (Atom.bad 1 50 55) = false :=
    forceHead (sat_bad_own profile.values 1 50 55) (fun tail => stripKnown (tail) inv115)
  have u3147 : truth profile.values (Atom.bad 2 5 55) = false :=
    forceHead (sat_bad_own profile.values 2 5 55) (fun tail => stripKnown (tail) inv134)
  have u3148 : truth profile.values (Atom.bad 2 5 13) = false :=
    forceHead (sat_bad_own profile.values 2 5 13) (fun tail => stripKnown (tail) inv134)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 347) u2944) u2943) u1734) u1733) u3148) u3147

theorem step7368 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 16), false), ((Atom.value 0 8), false), ((Atom.value 1 39), false)] := by
  classical
  by_contra hfalse
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.head _) h)
  have inv9 : truth profile.values (Atom.value 0 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 8), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv104 : truth profile.values (Atom.value 1 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 39), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2779 : truth profile.values (Atom.bad 0 8 24) = false :=
    forceHead (sat_bad_own profile.values 0 8 24) (fun tail => stripKnown (tail) inv9)
  have u2778 : truth profile.values (Atom.bad 0 8 47) = false :=
    forceHead (sat_bad_own profile.values 0 8 47) (fun tail => stripKnown (tail) inv9)
  have u2781 : truth profile.values (Atom.bad 1 39 55) = false :=
    forceHead (sat_bad_own profile.values 1 39 55) (fun tail => stripKnown (tail) inv104)
  have u2780 : truth profile.values (Atom.bad 1 39 47) = false :=
    forceHead (sat_bad_own profile.values 1 39 47) (fun tail => stripKnown (tail) inv104)
  have u1327 : truth profile.values (Atom.bad 2 16 55) = false :=
    forceHead (sat_bad_own profile.values 2 16 55) (fun tail => stripKnown (tail) inv145)
  have u1328 : truth profile.values (Atom.bad 2 16 24) = false :=
    forceHead (sat_bad_own profile.values 2 16 24) (fun tail => stripKnown (tail) inv145)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 418) u2778) u2779) u2780) u2781) u1328) u1327

end BinaryPMMS
