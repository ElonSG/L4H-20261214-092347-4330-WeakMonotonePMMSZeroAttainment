import PMMS.Allocation
import PMMS.Proof02

namespace BinaryPMMS

theorem step7369 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 9), false), ((Atom.value 0 20), false), ((Atom.value 1 34), false)] := by
  classical
  by_contra hfalse
  have inv138 : truth profile.values (Atom.value 2 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 9), false)) (List.Mem.head _) h)
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv99 : truth profile.values (Atom.value 1 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2896 : truth profile.values (Atom.bad 0 20 54) = false :=
    forceHead (sat_bad_own profile.values 0 20 54) (fun tail => stripKnown (tail) inv21)
  have u2895 : truth profile.values (Atom.bad 0 20 29) = false :=
    forceHead (sat_bad_own profile.values 0 20 29) (fun tail => stripKnown (tail) inv21)
  have u1951 : truth profile.values (Atom.bad 1 34 54) = false :=
    forceHead (sat_bad_own profile.values 1 34 54) (fun tail => stripKnown (tail) inv99)
  have u1950 : truth profile.values (Atom.bad 1 34 43) = false :=
    forceHead (sat_bad_own profile.values 1 34 43) (fun tail => stripKnown (tail) inv99)
  have u3121 : truth profile.values (Atom.bad 2 9 43) = false :=
    forceHead (sat_bad_own profile.values 2 9 43) (fun tail => stripKnown (tail) inv138)
  have u3122 : truth profile.values (Atom.bad 2 9 29) = false :=
    forceHead (sat_bad_own profile.values 2 9 29) (fun tail => stripKnown (tail) inv138)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 302) u2896) u2895) u1951) u1950) u3122) u3121

theorem step7372 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 32), false), ((Atom.value 0 20), false), ((Atom.value 1 11), false)] := by
  classical
  by_contra hfalse
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.head _) h)
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv76 : truth profile.values (Atom.value 1 11) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 11), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2699 : truth profile.values (Atom.bad 0 20 52) = false :=
    forceHead (sat_bad_own profile.values 0 20 52) (fun tail => stripKnown (tail) inv21)
  have u2698 : truth profile.values (Atom.bad 0 20 31) = false :=
    forceHead (sat_bad_own profile.values 0 20 31) (fun tail => stripKnown (tail) inv21)
  have u2701 : truth profile.values (Atom.bad 1 11 43) = false :=
    forceHead (sat_bad_own profile.values 1 11 43) (fun tail => stripKnown (tail) inv76)
  have u2700 : truth profile.values (Atom.bad 1 11 31) = false :=
    forceHead (sat_bad_own profile.values 1 11 31) (fun tail => stripKnown (tail) inv76)
  have u1397 : truth profile.values (Atom.bad 2 32 43) = false :=
    forceHead (sat_bad_own profile.values 2 32 43) (fun tail => stripKnown (tail) inv161)
  have u1398 : truth profile.values (Atom.bad 2 32 52) = false :=
    forceHead (sat_bad_own profile.values 2 32 52) (fun tail => stripKnown (tail) inv161)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 517) u2698) u2699) u2700) u2701) u1398) u1397

theorem step7373 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 20), false), ((Atom.bad 2 0 28), true), ((Atom.cut 2 1 34), true), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.head _) h)
  have inv1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 3 (by decide)) inv67) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 35 (by decide)) u68) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 10 (by decide)) inv67) (fun tail => tail)
  have u1999 : truth profile.values (Atom.bad 1 10 30) = false :=
    forceHead (sat_bad_own profile.values 1 10 30) (fun tail => stripKnown (tail) u75)
  have u1998 : truth profile.values (Atom.bad 1 10 43) = false :=
    forceHead (sat_bad_own profile.values 1 10 43) (fun tail => stripKnown (tail) u75)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 11 (by decide)) u68) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 28 (by decide)) inv21) (fun tail => tail)
  have u2911 : truth profile.values (Atom.bad 0 20 53) = false :=
    forceHead (sat_bad_own profile.values 0 20 53) (fun tail => stripKnown (tail) inv21)
  have u2912 : truth profile.values (Atom.bad 0 20 30) = false :=
    forceHead (sat_bad_own profile.values 0 20 30) (fun tail => stripKnown (tail) inv21)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) u2669) inv1434) (fun tail => tail)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7372 profile) (fun tail => stripKnown (stripKnown (tail) inv21) u76)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_right profile.values 2 3 32) (fun tail => stripKnown (tail) u161)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 2 35) u1032) u1029) (fun tail => stripKnown (tail) inv1031)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 2 33) u1030) (fun tail => tail)
  have u3089 : truth profile.values (Atom.bad 2 33 43) = false :=
    forceHead (sat_bad_own profile.values 2 33 43) (fun tail => stripKnown (tail) u162)
  have u3090 : truth profile.values (Atom.bad 2 33 53) = false :=
    forceHead (sat_bad_own profile.values 2 33 53) (fun tail => stripKnown (tail) u162)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 518) u2912) u2911) u1999) u1998) u3090) u3089

theorem step7374 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 5), true), ((Atom.value 2 9), true), ((Atom.value 1 2), false), ((Atom.cut 2 12 16), true)] := by
  classical
  by_contra hfalse
  have inv134 : truth profile.values (Atom.value 2 5) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 5), true)) (List.Mem.head _) h)
  have inv138 : truth profile.values (Atom.value 2 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 9), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv989 : truth profile.values (Atom.cut 2 12 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) inv138)
  have u1200 : truth profile.values (Atom.cut 2 8 52) = false :=
    forceHead (sat_cut_left profile.values 2 8 52) (fun tail => stripKnown (tail) u137)
  have u1054 : truth profile.values (Atom.cut 2 8 33) = false :=
    forceHead (sat_cut_left profile.values 2 8 33) (fun tail => stripKnown (tail) u137)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u923 : truth profile.values (Atom.cut 2 3 8) = false :=
    forceHead (sat_cut_right profile.values 2 3 8) (fun tail => stripKnown (tail) u137)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 9 (by decide)) (fun tail => stripKnown (tail) inv138)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) u130)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) inv138)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) inv134)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (sat_cut_left profile.values 2 5 16) (fun tail => stripKnown (tail) inv134)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) inv134)
  have u956 : truth profile.values (Atom.cut 2 4 17) = false :=
    forceHead (sat_cut_left profile.values 2 4 17) (fun tail => stripKnown (tail) u133)
  have u960 : truth profile.values (Atom.cut 2 4 18) = false :=
    forceHead (sat_cut_left profile.values 2 4 18) (fun tail => stripKnown (tail) u133)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u1125 : truth profile.values (Atom.cut 2 4 48) = false :=
    forceHead (sat_cut_left profile.values 2 4 48) (fun tail => stripKnown (tail) u133)
  have u1132 : truth profile.values (Atom.cut 2 4 49) = false :=
    forceHead (sat_cut_left profile.values 2 4 49) (fun tail => stripKnown (tail) u133)
  have u1201 : truth profile.values (Atom.cut 2 4 56) = false :=
    forceHead (sat_cut_left profile.values 2 4 56) (fun tail => stripKnown (tail) u133)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (sat_pool profile.values 2 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u955) u956) u957)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv989) u990) u991)
  have u3092 : truth profile.values (Atom.bad 2 17 21) = false :=
    forceHead (sat_bad_pool profile.values 2 17 21) (fun tail => stripKnown (tail) u958)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step7373 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1434) u1031) inv67)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (stripKnown (step7366 profile) inv134) inv138) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) inv67) inv989)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_right profile.values 2 2 28) (fun tail => stripKnown (tail) u157)
  have u1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    forceHead (sat_cut_left profile.values 2 28 32) (fun tail => stripKnown (tail) u157)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1199 : truth profile.values (Atom.cut 2 12 48) = false :=
    forceHead (sat_cut_left profile.values 2 12 48) (fun tail => stripKnown (tail) u141)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 20 (by decide)) (fun tail => stripKnown (tail) u149)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_right profile.values 2 2 20) (fun tail => stripKnown (tail) u149)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_right profile.values 2 10 20) (fun tail => stripKnown (tail) u149)
  have u1123 : truth profile.values (Atom.cut 2 20 32) = false :=
    forceHead (sat_cut_left profile.values 2 20 32) (fun tail => stripKnown (tail) u149)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_left profile.values 2 20 33) (fun tail => stripKnown (tail) u149)
  have u1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    forceHead (sat_cut_left profile.values 2 20 40) (fun tail => stripKnown (tail) u149)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_right profile.values 2 6 24) (fun tail => stripKnown (tail) u153)
  have u1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    forceHead (sat_cut_left profile.values 2 24 36) (fun tail => stripKnown (tail) u153)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (sat_cut_right profile.values 2 6 16) (fun tail => stripKnown (tail) u145)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_right profile.values 2 13 16) (fun tail => stripKnown (tail) u145)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_right profile.values 2 14 16) (fun tail => stripKnown (tail) u145)
  have u1124 : truth profile.values (Atom.cut 2 16 36) = false :=
    forceHead (sat_cut_left profile.values 2 16 36) (fun tail => stripKnown (tail) u145)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (sat_cut_left profile.values 2 16 37) (fun tail => stripKnown (tail) u145)
  have u1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    forceHead (sat_cut_left profile.values 2 16 44) (fun tail => stripKnown (tail) u145)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (sat_pool profile.values 2 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u959) u960) u961)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u1202 : truth profile.values (Atom.pool 2 60) = false :=
    forceHead (sat_pool profile.values 2 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1195) u1196) u1197) u1198) u1199) u1200) u1201)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1126 : truth profile.values (Atom.pool 2 52) = false :=
    forceHead (sat_pool profile.values 2 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1123) u1124) u1125)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u1438 : truth profile.values (Atom.bad 2 0 60) = false :=
    forceHead (sat_bad_pool profile.values 2 0 60) (fun tail => stripKnown (tail) u1202)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (sat_bad_pool profile.values 2 5 29) (fun tail => stripKnown (tail) u1000)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (sat_bad_pool profile.values 2 0 52) (fun tail => stripKnown (tail) u1126)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7358 profile) inv138) u3154) u3092) u1438) u1824) u1392) u1778) u1054) u923) u1132) u1128) inv67) u1130

theorem step7376 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 40), false), ((Atom.value 2 21), false), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv41 : truth profile.values (Atom.value 0 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 40), false)) (List.Mem.head _) h)
  have inv150 : truth profile.values (Atom.value 2 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 21), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u3162 : truth profile.values (Atom.bad 2 21 61) = false :=
    forceHead (sat_bad_own profile.values 2 21 61) (fun tail => stripKnown (tail) inv150)
  have u3161 : truth profile.values (Atom.bad 2 21 23) = false :=
    forceHead (sat_bad_own profile.values 2 21 23) (fun tail => stripKnown (tail) inv150)
  have u1722 : truth profile.values (Atom.bad 1 2 42) = false :=
    forceHead (sat_bad_own profile.values 1 2 42) (fun tail => stripKnown (tail) inv67)
  have u1721 : truth profile.values (Atom.bad 1 2 23) = false :=
    forceHead (sat_bad_own profile.values 1 2 23) (fun tail => stripKnown (tail) inv67)
  have u2933 : truth profile.values (Atom.bad 0 40 61) = false :=
    forceHead (sat_bad_own profile.values 0 40 61) (fun tail => stripKnown (tail) inv41)
  have u2934 : truth profile.values (Atom.bad 0 40 42) = false :=
    forceHead (sat_bad_own profile.values 0 40 42) (fun tail => stripKnown (tail) inv41)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 185) u2934) u2933) u1722) u1721) u3162) u3161

theorem step7378 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 20), true), ((Atom.pool 0 21), false)] := by
  classical
  by_contra hfalse
  have inv21 : truth profile.values (Atom.value 0 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), true)) (List.Mem.head _) h)
  have inv242 : truth profile.values (Atom.pool 0 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 21), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) inv21)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) inv21)
  have u241 : truth profile.values (Atom.cut 0 1 20) = false :=
    forceHead (sat_cut_right profile.values 0 1 20) (fun tail => stripKnown (tail) inv21)
  have u240 : truth profile.values (Atom.cut 0 4 17) = false :=
    forceHead (sat_cut_left profile.values 0 4 17) (fun tail => stripKnown (tail) u5)
  have u239 : truth profile.values (Atom.cut 0 5 16) = false :=
    forceHead (sat_cut_right profile.values 0 5 16) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 21) inv242) u239) u240) u241

theorem step7379 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 20), false), ((Atom.bad 2 0 21), true), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.head _) h)
  have inv1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 21), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 10 (by decide)) inv67) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 42 (by decide)) u75) (fun tail => tail)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 3 (by decide)) inv67) (fun tail => tail)
  have u2733 : truth profile.values (Atom.bad 1 3 43) = false :=
    forceHead (sat_bad_own profile.values 1 3 43) (fun tail => stripKnown (tail) u68)
  have u2732 : truth profile.values (Atom.bad 1 3 23) = false :=
    forceHead (sat_bad_own profile.values 1 3 23) (fun tail => stripKnown (tail) u68)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 11 (by decide)) u68) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 34 (by decide)) inv67) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 21 (by decide)) inv21) (fun tail => tail)
  have u2730 : truth profile.values (Atom.bad 0 20 23) = false :=
    forceHead (sat_bad_own profile.values 0 20 23) (fun tail => stripKnown (tail) inv21)
  have u2731 : truth profile.values (Atom.bad 0 20 60) = false :=
    forceHead (sat_bad_own profile.values 0 20 60) (fun tail => stripKnown (tail) inv21)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (step7369 profile) (fun tail => stripKnown (stripKnown (tail) inv21) u99)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7372 profile) (fun tail => stripKnown (stripKnown (tail) inv21) u76)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = false :=
    forceHead (sat_bad_own profile.values 0 21 63) (fun tail => stripKnown (tail) u22)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (sat_cut_right profile.values 2 10 32) (fun tail => stripKnown (tail) u161)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 273) u1665) u1666) inv1667) (fun tail => tail)
  have u1058 : truth profile.values (Atom.cut 2 8 34) = false :=
    forceHead (sat_cut_left profile.values 2 8 34) (fun tail => stripKnown (tail) u137)
  have u1060 : truth profile.values (Atom.pool 2 42) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 42) u1668) (fun tail => tail)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 42) u1060) u1057) u1058) (fun tail => tail)
  have u169 : truth profile.values (Atom.value 2 40) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 2 40) u1059) (fun tail => tail)
  have u1497 : truth profile.values (Atom.bad 2 40 43) = false :=
    forceHead (sat_bad_own profile.values 2 40 43) (fun tail => stripKnown (tail) u169)
  have u1498 : truth profile.values (Atom.bad 2 40 60) = false :=
    forceHead (sat_bad_own profile.values 2 40 60) (fun tail => stripKnown (tail) u169)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 544) u2730) u2731) u2732) u2733) u1498) u1497

theorem step7380 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 28), false), ((Atom.bad 0 0 28), true), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv157 : truth profile.values (Atom.value 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 28), false)) (List.Mem.head _) h)
  have inv2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 3 (by decide)) inv67) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 35 (by decide)) u68) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 34 (by decide)) inv67) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) inv157)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7363 profile) (fun tail => stripKnown (stripKnown (tail) inv157) u99)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (step7364 profile) (fun tail => stripKnown (stripKnown (tail) inv157) inv67)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 481) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2870) u2669) u1608)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_right profile.values 0 2 33) (fun tail => stripKnown (tail) u34)
  have u316 : truth profile.values (Atom.pool 0 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 35) u2869) (fun tail => tail)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 35) u316) u313) u314) u315

theorem step7381 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 5), true), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv134 : truth profile.values (Atom.value 2 5) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 5), true)) (List.Mem.head _) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.head _)) h)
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
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 26 (by decide)) u75) (fun tail => tail)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 18 (by decide)) inv67) (fun tail => tail)
  have u1927 : truth profile.values (Atom.bad 1 18 22) = false :=
    forceHead (sat_bad_own profile.values 1 18 22) (fun tail => stripKnown (tail) u83)
  have u1926 : truth profile.values (Atom.bad 1 18 59) = false :=
    forceHead (sat_bad_own profile.values 1 18 59) (fun tail => stripKnown (tail) u83)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 5 (by decide)) (fun tail => stripKnown (tail) inv134)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) inv134)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (sat_cut_left profile.values 2 5 16) (fun tail => stripKnown (tail) inv134)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_left profile.values 2 5 32) (fun tail => stripKnown (tail) inv134)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) u130)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u956 : truth profile.values (Atom.cut 2 4 17) = false :=
    forceHead (sat_cut_left profile.values 2 4 17) (fun tail => stripKnown (tail) u133)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (sat_pool profile.values 2 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u955) u956) u957)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step7379 profile) (fun tail => stripKnown (stripKnown (tail) u1667) inv67)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_right profile.values 0 2 20) (fun tail => stripKnown (tail) u21)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_right profile.values 0 8 20) (fun tail => stripKnown (tail) u21)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_left profile.values 0 4 18) (fun tail => stripKnown (tail) u5)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) u5)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_right profile.values 0 6 16) (fun tail => stripKnown (tail) u17)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (sat_pool profile.values 0 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u243) u244) u245)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) u274) u275)
  have u2906 : truth profile.values (Atom.bad 0 4 22) = false :=
    forceHead (sat_bad_pool profile.values 0 4 22) (fun tail => stripKnown (tail) u246)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    forceHead (sat_bad_pool profile.values 0 0 28) (fun tail => stripKnown (tail) u276)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (step7380 profile) (fun tail => stripKnown (stripKnown (tail) u2870) inv67)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_right profile.values 2 2 28) (fun tail => stripKnown (tail) u157)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 12 (by decide)) (fun tail => stripKnown (tail) u141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 20 (by decide)) (fun tail => stripKnown (tail) u149)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_right profile.values 2 10 20) (fun tail => stripKnown (tail) u149)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_right profile.values 2 2 24) (fun tail => stripKnown (tail) u153)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_right profile.values 2 6 24) (fun tail => stripKnown (tail) u153)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (sat_cut_left profile.values 2 8 18) (fun tail => stripKnown (tail) u137)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (step7374 profile) inv134) (fun tail => stripKnown (stripKnown (tail) inv67) u989)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_right profile.values 2 10 16) (fun tail => stripKnown (tail) u145)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_right profile.values 2 14 16) (fun tail => stripKnown (tail) u145)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (sat_pool profile.values 2 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u977) u978) u979)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u170 : truth profile.values (Atom.value 2 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 41 (by decide)) u138) (fun tail => tail)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u3119 : truth profile.values (Atom.bad 2 41 59) = false :=
    forceHead (sat_bad_own profile.values 2 41 59) (fun tail => stripKnown (tail) u170)
  have u3120 : truth profile.values (Atom.bad 2 41 45) = false :=
    forceHead (sat_bad_own profile.values 2 41 45) (fun tail => stripKnown (tail) u170)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 111) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1676) u1677) u1678)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) u1824)
  have u2905 : truth profile.values (Atom.bad 0 4 45) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 626) u2906) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1927) u1926) u3120) u3119)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 63) u1675) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u364 : truth profile.values (Atom.pool 0 45) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 4 45) u2905) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (sat_cut_right profile.values 0 8 37) (fun tail => stripKnown (tail) u38)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_right profile.values 0 12 33) (fun tail => stripKnown (tail) u34)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_right profile.values 0 9 36) (fun tail => stripKnown (tail) u37)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) u33)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 45) u364) u357) u358) u359) u360) u361) u362) u363

theorem step7382 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 28), true), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv157 : truth profile.values (Atom.value 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 28), true)) (List.Mem.head _) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (step7381 profile) (fun tail => stripKnown (tail) inv67)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 10 (by decide)) inv67) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 42 (by decide)) u75) (fun tail => tail)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 18 (by decide)) inv67) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 18 50 (by decide)) u83) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (step7367 profile) u134) (fun tail => stripKnown (tail) u115)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_left profile.values 0 8 34) (fun tail => stripKnown (tail) u9)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (step7376 profile) (fun tail => stripKnown (stripKnown (tail) u150) inv67)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_right profile.values 0 2 40) (fun tail => stripKnown (tail) u41)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 40 (by decide)) (fun tail => stripKnown (tail) u41)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) u33)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) (fun tail => stripKnown (stripKnown (tail) u1666) u3143)
  have u242 : truth profile.values (Atom.pool 0 21) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 21) u2972) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (step7378 profile) (fun tail => stripKnown (tail) u242)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 34 (by decide)) inv67) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (step7369 profile) (fun tail => stripKnown (stripKnown (tail) u21) u99)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = true :=
    forceHead (stripKnown (step7373 profile) u21) (fun tail => stripKnown (stripKnown (tail) u1031) inv67)
  have u992 : truth profile.values (Atom.pool 2 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 28) u1434) (fun tail => tail)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 28 (by decide)) (fun tail => stripKnown (tail) inv157)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) inv157)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_right profile.values 2 4 24) (fun tail => stripKnown (tail) u153)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 28) u992) u989) u990) u991

theorem step7383 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 12), true), ((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv141 : truth profile.values (Atom.value 2 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), true)) (List.Mem.head _) h)
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (step7381 profile) (fun tail => stripKnown (tail) inv67)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 10 (by decide)) inv67) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 42 (by decide)) u75) (fun tail => tail)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 18 (by decide)) inv67) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 18 50 (by decide)) u83) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (step7367 profile) u134) (fun tail => stripKnown (tail) u115)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_left profile.values 0 8 34) (fun tail => stripKnown (tail) u9)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (step7376 profile) (fun tail => stripKnown (stripKnown (tail) u150) inv67)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_right profile.values 0 2 40) (fun tail => stripKnown (tail) u41)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 40 (by decide)) (fun tail => stripKnown (tail) u41)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) u33)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) (fun tail => stripKnown (stripKnown (tail) u1666) u3143)
  have u242 : truth profile.values (Atom.pool 0 21) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 21) u2972) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (step7378 profile) (fun tail => stripKnown (tail) u242)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 34 (by decide)) inv67) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (step7369 profile) (fun tail => stripKnown (stripKnown (tail) u21) u99)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = true :=
    forceHead (stripKnown (step7373 profile) u21) (fun tail => stripKnown (stripKnown (tail) u1031) inv67)
  have u992 : truth profile.values (Atom.pool 2 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 28) u1434) (fun tail => tail)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 12 (by decide)) (fun tail => stripKnown (tail) inv141)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) inv141)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 28) u992) u989) u990) u991

theorem step7384 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 2), false)] := by
  classical
  by_contra hfalse
  have inv67 : truth profile.values (Atom.value 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 2), false)) (List.Mem.head _) h)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 3 (by decide)) inv67) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 2 18 (by decide)) inv67) (fun tail => tail)
  have u2016 : truth profile.values (Atom.bad 1 2 51) = false :=
    forceHead (sat_bad_own profile.values 1 2 51) (fun tail => stripKnown (tail) inv67)
  have u2017 : truth profile.values (Atom.bad 1 2 14) = false :=
    forceHead (sat_bad_own profile.values 1 2 14) (fun tail => stripKnown (tail) inv67)
  have u84 : truth profile.values (Atom.value 1 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 19 (by decide)) u68) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 18 50 (by decide)) u83) (fun tail => tail)
  have u116 : truth profile.values (Atom.value 1 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 19 51 (by decide)) u84) (fun tail => tail)
  have u2677 : truth profile.values (Atom.bad 1 51 63) = false :=
    forceHead (sat_bad_own profile.values 1 51 63) (fun tail => stripKnown (tail) u116)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (step7381 profile) (fun tail => stripKnown (tail) inv67)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (step7367 profile) u134) (fun tail => stripKnown (tail) u115)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_right profile.values 0 4 8) (fun tail => stripKnown (tail) u9)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (step7382 profile) (fun tail => stripKnown (tail) inv67)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (step7364 profile) (fun tail => stripKnown (stripKnown (tail) u157) inv67)
  have u141 : truth profile.values (Atom.value 2 12) = true :=
    forceHead (step7383 profile) (fun tail => stripKnown (tail) inv67)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) u141)
  have u2018 : truth profile.values (Atom.bad 2 12 61) = false :=
    forceHead (sat_bad_own profile.values 2 12 61) (fun tail => stripKnown (tail) u141)
  have u2019 : truth profile.values (Atom.bad 2 12 14) = false :=
    forceHead (sat_bad_own profile.values 2 12 14) (fun tail => stripKnown (tail) u141)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 400) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2864) u2677) u1586)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 51) u2863) (fun tail => tail)
  have u50 : truth profile.values (Atom.value 0 49) = true :=
    forceHead (step7328 profile) (fun tail => stripKnown (stripKnown (tail) u406) u34)
  have u2014 : truth profile.values (Atom.bad 0 49 51) = false :=
    forceHead (sat_bad_own profile.values 0 49 51) (fun tail => stripKnown (tail) u50)
  have u2015 : truth profile.values (Atom.bad 0 49 61) = false :=
    forceHead (sat_bad_own profile.values 0 49 61) (fun tail => stripKnown (tail) u50)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 75) u2014) u2015) u2016) u2017) u2018) u2019

theorem step7385 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 2), false)] := by
  classical
  by_contra hfalse
  have inv551 : truth profile.values (Atom.cut 1 1 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 2), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 1 2) inv551) u67

theorem step7386 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 4), false)] := by
  classical
  by_contra hfalse
  have inv555 : truth profile.values (Atom.cut 1 2 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 4), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 4) inv555) u67

theorem step7387 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 5), false)] := by
  classical
  by_contra hfalse
  have inv558 : truth profile.values (Atom.cut 1 2 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 5), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 5) inv558) u67

theorem step7388 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 8), false)] := by
  classical
  by_contra hfalse
  have inv563 : truth profile.values (Atom.cut 1 2 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 8), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 8) inv563) u67

theorem step7389 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 9), false)] := by
  classical
  by_contra hfalse
  have inv566 : truth profile.values (Atom.cut 1 2 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 9), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 9) inv566) u67

theorem step7390 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 12), false)] := by
  classical
  by_contra hfalse
  have inv577 : truth profile.values (Atom.cut 1 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 12), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 12) inv577) u67

theorem step7391 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 13), false)] := by
  classical
  by_contra hfalse
  have inv584 : truth profile.values (Atom.cut 1 2 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 13), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 13) inv584) u67

theorem step7392 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 16), false)] := by
  classical
  by_contra hfalse
  have inv589 : truth profile.values (Atom.cut 1 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 16), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 16) inv589) u67

theorem step7393 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 17), false)] := by
  classical
  by_contra hfalse
  have inv592 : truth profile.values (Atom.cut 1 2 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 17), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 17) inv592) u67

theorem step7394 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 20), false)] := by
  classical
  by_contra hfalse
  have inv603 : truth profile.values (Atom.cut 1 2 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 20), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 20) inv603) u67

theorem step7395 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 21), false)] := by
  classical
  by_contra hfalse
  have inv610 : truth profile.values (Atom.cut 1 2 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 21), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 21) inv610) u67

theorem step7396 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 24), false)] := by
  classical
  by_contra hfalse
  have inv621 : truth profile.values (Atom.cut 1 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 24), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 24) inv621) u67

theorem step7397 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 25), false)] := by
  classical
  by_contra hfalse
  have inv628 : truth profile.values (Atom.cut 1 2 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 25), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 25) inv628) u67

theorem step7398 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 28), false)] := by
  classical
  by_contra hfalse
  have inv649 : truth profile.values (Atom.cut 1 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 28), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 28) inv649) u67

theorem step7399 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 29), false)] := by
  classical
  by_contra hfalse
  have inv664 : truth profile.values (Atom.cut 1 2 29) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 29), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 29) inv664) u67

theorem step7400 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 32), false)] := by
  classical
  by_contra hfalse
  have inv669 : truth profile.values (Atom.cut 1 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 32), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 32) inv669) u67

theorem step7401 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 33), false)] := by
  classical
  by_contra hfalse
  have inv672 : truth profile.values (Atom.cut 1 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 33), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 33) inv672) u67

theorem step7402 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 36), false)] := by
  classical
  by_contra hfalse
  have inv683 : truth profile.values (Atom.cut 1 2 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 36), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 36) inv683) u67

theorem step7403 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 37), false)] := by
  classical
  by_contra hfalse
  have inv690 : truth profile.values (Atom.cut 1 2 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 37), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 37) inv690) u67

theorem step7404 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 2 40), false)] := by
  classical
  by_contra hfalse
  have inv701 : truth profile.values (Atom.cut 1 2 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 40), false)) (List.Mem.head _) h)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 2 40) inv701) u67

end BinaryPMMS
