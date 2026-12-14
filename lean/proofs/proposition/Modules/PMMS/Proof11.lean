import PMMS.Allocation
import PMMS.Proof02
import PMMS.Proof06
import PMMS.Proof07
import PMMS.Proof08
import PMMS.Proof09
import PMMS.Proof10

namespace BinaryPMMS

theorem step7698 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 16 24), false)] := by
  classical
  by_contra hfalse
  have inv1328 : truth profile.values (Atom.bad 2 16 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 24), false)) (List.Mem.head _) h)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (step7646 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 16 24) inv1328) u972

theorem step7701 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 32 40), false)] := by
  classical
  by_contra hfalse
  have inv1308 : truth profile.values (Atom.bad 2 32 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 32 40), false)) (List.Mem.head _) h)
  have u1052 : truth profile.values (Atom.pool 2 40) = false :=
    forceHead (step7647 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 32 40) inv1308) u1052

theorem step7703 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 16), false), ((Atom.value 0 14), true), ((Atom.value 1 1), false)] := by
  classical
  by_contra hfalse
  have inv145 : truth profile.values (Atom.value 2 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 16), false)) (List.Mem.head _) h)
  have inv15 : truth profile.values (Atom.value 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 14), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 10 (by decide)) (fun tail => stripKnown (tail) u11)
  have u484 : truth profile.values (Atom.cut 0 8 52) = false :=
    forceHead (sat_cut_left profile.values 0 8 52) (fun tail => stripKnown (tail) u9)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u485 : truth profile.values (Atom.cut 0 4 56) = false :=
    forceHead (sat_cut_left profile.values 0 4 56) (fun tail => stripKnown (tail) u5)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (stripKnown (stripKnown (step7343 profile) inv15) u13) (fun tail => tail)
  have u2690 : truth profile.values (Atom.bad 0 12 15) = false :=
    forceHead (sat_bad_pool profile.values 0 12 15) (fun tail => stripKnown (tail) u228)
  have u483 : truth profile.values (Atom.cut 0 12 48) = false :=
    forceHead (sat_cut_left profile.values 0 12 48) (fun tail => stripKnown (tail) u13)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 3 (by decide)) inv66) (fun tail => tail)
  have u2693 : truth profile.values (Atom.bad 1 3 51) = false :=
    forceHead (sat_bad_own profile.values 1 3 51) (fun tail => stripKnown (tail) u68)
  have u2692 : truth profile.values (Atom.bad 1 3 15) = false :=
    forceHead (sat_bad_own profile.values 1 3 15) (fun tail => stripKnown (tail) u68)
  have u177 : truth profile.values (Atom.value 2 48) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 16 48 (by decide)) inv145) (fun tail => tail)
  have u47 : truth profile.values (Atom.value 0 46) = false :=
    forceHead (stripKnown (step7545 profile) inv66) (fun tail => stripKnown (tail) inv145)
  have u1461 : truth profile.values (Atom.bad 2 48 51) = false :=
    forceHead (sat_bad_own profile.values 2 48 51) (fun tail => stripKnown (tail) u177)
  have u1462 : truth profile.values (Atom.bad 2 48 60) = false :=
    forceHead (sat_bad_own profile.values 2 48 60) (fun tail => stripKnown (tail) u177)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 38 46 (by decide)) (fun tail => stripKnown (tail) u47)
  have u43 : truth profile.values (Atom.value 0 42) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 42 46 (by decide)) (fun tail => stripKnown (tail) u47)
  have u45 : truth profile.values (Atom.value 0 44) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 44 46 (by decide)) (fun tail => stripKnown (tail) u47)
  have u2691 : truth profile.values (Atom.bad 0 12 60) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 652) u2690) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2692) u2693) u1462) u1461)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 42 (by decide)) (fun tail => stripKnown (tail) u43)
  have u482 : truth profile.values (Atom.cut 0 16 44) = false :=
    forceHead (sat_cut_right profile.values 0 16 44) (fun tail => stripKnown (tail) u45)
  have u486 : truth profile.values (Atom.pool 0 60) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 12 60) u2691) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u480 : truth profile.values (Atom.cut 0 24 36) = false :=
    forceHead (sat_cut_right profile.values 0 24 36) (fun tail => stripKnown (tail) u37)
  have u481 : truth profile.values (Atom.cut 0 20 40) = false :=
    forceHead (sat_cut_right profile.values 0 20 40) (fun tail => stripKnown (tail) u41)
  have u479 : truth profile.values (Atom.cut 0 28 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 60) u486) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u480) u481) u482) u483) u484) u485)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 28 32) u479) u33

theorem step7704 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 32), true), ((Atom.value 0 14), true), ((Atom.value 1 1), false)] := by
  classical
  by_contra hfalse
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.head _) h)
  have inv15 : truth profile.values (Atom.value 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 14), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u940 : truth profile.values (Atom.cut 2 4 11) = false :=
    forceHead (step7580 profile) (fun tail => tail)
  have u937 : truth profile.values (Atom.cut 2 7 8) = false :=
    forceHead (step7610 profile) (fun tail => tail)
  have u941 : truth profile.values (Atom.cut 2 3 12) = false :=
    forceHead (step7561 profile) (fun tail => tail)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (step7595 profile) (fun tail => tail)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (step7625 profile) (fun tail => tail)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (step7568 profile) (fun tail => tail)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (step7588 profile) (fun tail => tail)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (step7618 profile) (fun tail => tail)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (step7565 profile) (fun tail => tail)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step7703 profile) (fun tail => stripKnown (stripKnown (tail) inv15) inv66)
  have u1105 : truth profile.values (Atom.cut 2 16 32) = false :=
    forceHead (sat_cut_left profile.values 2 16 32) (fun tail => stripKnown (tail) u145)
  have u1106 : truth profile.values (Atom.pool 2 48) = false :=
    forceHead (sat_pool profile.values 2 48) (fun tail => stripKnown (tail) u1105)
  have u1280 : truth profile.values (Atom.bad 2 0 48) = false :=
    forceHead (sat_bad_pool profile.values 2 0 48) (fun tail => stripKnown (tail) u1106)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_right profile.values 2 15 16) (fun tail => stripKnown (tail) u145)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) u7)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (sat_cut_left profile.values 0 2 44) (fun tail => stripKnown (tail) u3)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (sat_cut_left profile.values 0 10 36) (fun tail => stripKnown (tail) u11)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_left profile.values 0 14 32) (fun tail => stripKnown (tail) inv15)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 10 (by decide)) (fun tail => stripKnown (tail) u11)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (sat_cut_left profile.values 0 8 38) (fun tail => stripKnown (tail) u9)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u3023 : truth profile.values (Atom.bad 0 32 46) = false :=
    forceHead (sat_bad_pool profile.values 0 32 46) (fun tail => stripKnown (tail) u372)
  have u290 : truth profile.values (Atom.cut 0 4 26) = false :=
    forceHead (sat_cut_left profile.values 0 4 26) (fun tail => stripKnown (tail) u5)
  have u285 : truth profile.values (Atom.cut 0 14 16) = false :=
    forceHead (sat_cut_left profile.values 0 14 16) (fun tail => stripKnown (tail) inv15)
  have u288 : truth profile.values (Atom.cut 0 8 22) = false :=
    forceHead (sat_cut_left profile.values 0 8 22) (fun tail => stripKnown (tail) u9)
  have u287 : truth profile.values (Atom.cut 0 10 20) = false :=
    forceHead (sat_cut_left profile.values 0 10 20) (fun tail => stripKnown (tail) u11)
  have u291 : truth profile.values (Atom.cut 0 2 28) = false :=
    forceHead (sat_cut_left profile.values 0 2 28) (fun tail => stripKnown (tail) u3)
  have u289 : truth profile.values (Atom.cut 0 6 24) = false :=
    forceHead (sat_cut_left profile.values 0 6 24) (fun tail => stripKnown (tail) u7)
  have u286 : truth profile.values (Atom.cut 0 12 18) = false :=
    forceHead (sat_cut_left profile.values 0 12 18) (fun tail => stripKnown (tail) u13)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (sat_pool profile.values 0 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u285) u286) u287) u288) u289) u290) u291)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (sat_bad_pool profile.values 0 0 30) (fun tail => stripKnown (tail) u292)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 3 (by decide)) inv66) (fun tail => tail)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 7 (by decide)) u68) (fun tail => tail)
  have u80 : truth profile.values (Atom.value 1 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 7 15 (by decide)) u72) (fun tail => tail)
  have u2787 : truth profile.values (Atom.bad 1 15 63) = false :=
    forceHead (sat_bad_own profile.values 1 15 63) (fun tail => stripKnown (tail) u80)
  have u98 : truth profile.values (Atom.value 1 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 33 (by decide)) inv66) (fun tail => tail)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = false :=
    forceHead (sat_bad_own profile.values 1 33 63) (fun tail => stripKnown (tail) u98)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 17 (by decide)) inv66) (fun tail => tail)
  have u2389 : truth profile.values (Atom.bad 1 17 49) = false :=
    forceHead (sat_bad_own profile.values 1 17 49) (fun tail => stripKnown (tail) u82)
  have u2388 : truth profile.values (Atom.bad 1 17 31) = false :=
    forceHead (sat_bad_own profile.values 1 17 31) (fun tail => stripKnown (tail) u82)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_right profile.values 0 1 32) (fun tail => stripKnown (tail) inv33)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) inv33)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    forceHead (sat_bad_pool profile.values 0 0 33) (fun tail => stripKnown (tail) u310)
  have u2367 : truth profile.values (Atom.bad 2 30 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 484) u3030) u3031) u2377) (fun tail => tail)
  have u159 : truth profile.values (Atom.value 2 30) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 30 63) u2367) (fun tail => tail)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 30 (by decide)) (fun tail => stripKnown (tail) u159)
  have u151 : truth profile.values (Atom.value 2 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 22 30 (by decide)) (fun tail => stripKnown (tail) u159)
  have u155 : truth profile.values (Atom.value 2 26) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 26 30 (by decide)) (fun tail => stripKnown (tail) u159)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 28 30 (by decide)) (fun tail => stripKnown (tail) u159)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_right profile.values 2 1 30) (fun tail => stripKnown (tail) u159)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 14 (by decide)) (fun tail => stripKnown (tail) u143)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 14 (by decide)) (fun tail => stripKnown (tail) u143)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_right profile.values 2 1 14) (fun tail => stripKnown (tail) u143)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (sat_cut_left profile.values 2 14 32) (fun tail => stripKnown (tail) u143)
  have u147 : truth profile.values (Atom.value 2 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 18 22 (by decide)) (fun tail => stripKnown (tail) u151)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 22 (by decide)) (fun tail => stripKnown (tail) u151)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_right profile.values 2 9 22) (fun tail => stripKnown (tail) u151)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 26 (by decide)) (fun tail => stripKnown (tail) u155)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_right profile.values 2 5 26) (fun tail => stripKnown (tail) u155)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_right profile.values 2 3 28) (fun tail => stripKnown (tail) u157)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 6 (by decide)) (fun tail => stripKnown (tail) u135)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_left profile.values 2 6 9) (fun tail => stripKnown (tail) u135)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_right profile.values 2 5 10) (fun tail => stripKnown (tail) u139)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_left profile.values 2 10 36) (fun tail => stripKnown (tail) u139)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_right profile.values 2 13 18) (fun tail => stripKnown (tail) u147)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_right profile.values 2 11 20) (fun tail => stripKnown (tail) u149)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_right profile.values 2 7 24) (fun tail => stripKnown (tail) u153)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_left profile.values 2 2 13) (fun tail => stripKnown (tail) u131)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_left profile.values 2 2 44) (fun tail => stripKnown (tail) u131)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (sat_pool profile.values 2 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u937) u938) u939) u940) u941) u942) u943)
  have u1088 : truth profile.values (Atom.pool 2 46) = false :=
    forceHead (sat_pool profile.values 2 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1081) u1082) u1083) u1084) u1085) u1086) u1087)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1279 : truth profile.values (Atom.bad 2 0 15) = false :=
    forceHead (sat_bad_pool profile.values 2 0 15) (fun tail => stripKnown (tail) u944)
  have u2349 : truth profile.values (Atom.bad 2 14 46) = false :=
    forceHead (sat_bad_pool profile.values 2 14 46) (fun tail => stripKnown (tail) u1088)
  have u2348 : truth profile.values (Atom.bad 2 14 31) = false :=
    forceHead (sat_bad_pool profile.values 2 14 31) (fun tail => stripKnown (tail) u1024)
  have u2786 : truth profile.values (Atom.bad 0 48 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 40) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2787) u1280) u1279)
  have u3022 : truth profile.values (Atom.bad 0 32 49) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 160) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3023) u2389) u2388) u2349) u2348)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 48 63) u2786) (fun tail => tail)
  have u394 : truth profile.values (Atom.pool 0 49) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 32 49) u3022) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 48 (by decide)) (fun tail => stripKnown (tail) u49)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_right profile.values 0 1 48) (fun tail => stripKnown (tail) u49)
  have u392 : truth profile.values (Atom.cut 0 16 33) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 49) u394) u391) (fun tail => stripKnown (tail) u393)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 33) u392) u17

theorem step7705 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 14), true), ((Atom.value 1 1), false)] := by
  classical
  by_contra hfalse
  have inv15 : truth profile.values (Atom.value 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 14), true)) (List.Mem.head _) h)
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (step7586 profile) (fun tail => tail)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (step7563 profile) (fun tail => tail)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (step7616 profile) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 5 (by decide)) inv66) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 5 13 (by decide)) u70) (fun tail => tail)
  have u94 : truth profile.values (Atom.value 1 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 13 29 (by decide)) u78) (fun tail => tail)
  have u2509 : truth profile.values (Atom.bad 1 29 61) = false :=
    forceHead (sat_bad_own profile.values 1 29 61) (fun tail => stripKnown (tail) u94)
  have u2508 : truth profile.values (Atom.bad 1 29 31) = false :=
    forceHead (sat_bad_own profile.values 1 29 31) (fun tail => stripKnown (tail) u94)
  have u2503 : truth profile.values (Atom.bad 1 29 63) = false :=
    forceHead (sat_bad_own profile.values 1 29 63) (fun tail => stripKnown (tail) u94)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 3 (by decide)) inv66) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) inv15)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u311 : truth profile.values (Atom.cut 0 2 32) = false :=
    forceHead (sat_cut_left profile.values 0 2 32) (fun tail => stripKnown (tail) u3)
  have u312 : truth profile.values (Atom.pool 0 34) = false :=
    forceHead (sat_pool profile.values 0 34) (fun tail => stripKnown (tail) u311)
  have u2952 : truth profile.values (Atom.bad 0 32 34) = false :=
    forceHead (sat_bad_pool profile.values 0 32 34) (fun tail => stripKnown (tail) u312)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step7703 profile) (fun tail => stripKnown (stripKnown (tail) inv15) inv66)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_right profile.values 2 13 16) (fun tail => stripKnown (tail) u145)
  have u33 : truth profile.values (Atom.value 0 32) = true :=
    forceHead (step7704 profile) (fun tail => stripKnown (stripKnown (tail) inv15) inv66)
  have u35 : truth profile.values (Atom.value 0 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 34 (by decide)) u33) (fun tail => tail)
  have u2867 : truth profile.values (Atom.bad 0 32 35) = false :=
    forceHead (sat_bad_own profile.values 0 32 35) (fun tail => stripKnown (tail) u33)
  have u2868 : truth profile.values (Atom.bad 0 32 60) = false :=
    forceHead (sat_bad_own profile.values 0 32 60) (fun tail => stripKnown (tail) u33)
  have u2951 : truth profile.values (Atom.bad 0 32 61) = false :=
    forceHead (sat_bad_own profile.values 0 32 61) (fun tail => stripKnown (tail) u33)
  have u2502 : truth profile.values (Atom.bad 0 34 63) = false :=
    forceHead (sat_bad_own profile.values 0 34 63) (fun tail => stripKnown (tail) u35)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (step7496 profile) u68) u2868) u2867) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_right profile.values 2 1 28) (fun tail => stripKnown (tail) u157)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_right profile.values 2 9 20) (fun tail => stripKnown (tail) u149)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_right profile.values 2 5 24) (fun tail => stripKnown (tail) u153)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 118) u2502) u2503) (fun tail => stripKnown (tail) u1621)
  have u1028 : truth profile.values (Atom.pool 2 34) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 34) u1622) (fun tail => tail)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 2 34) u1028) (fun tail => tail)
  have u131 : truth profile.values (Atom.value 2 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 2 32) u1027) (fun tail => tail)
  have u2072 : truth profile.values (Atom.bad 2 2 31) = false :=
    forceHead (sat_bad_own profile.values 2 2 31) (fun tail => stripKnown (tail) u131)
  have u2073 : truth profile.values (Atom.bad 2 2 34) = false :=
    forceHead (sat_bad_own profile.values 2 2 34) (fun tail => stripKnown (tail) u131)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 124) u2951) u2952) u2509) u2508) u2073) u2072

theorem step7707 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 48), true), ((Atom.value 1 1), false)] := by
  classical
  by_contra hfalse
  have inv177 : truth profile.values (Atom.value 2 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), true)) (List.Mem.head _) h)
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    forceHead (step7671 profile) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 17 (by decide)) inv66) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 49 (by decide)) u82) (fun tail => tail)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = false :=
    forceHead (sat_bad_own profile.values 1 49 63) (fun tail => stripKnown (tail) u114)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (step7705 profile) (fun tail => stripKnown (tail) inv66)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    forceHead (sat_bad_own profile.values 0 14 63) (fun tail => stripKnown (tail) u15)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 325) u2384) u2385) u1810) (fun tail => tail)
  have u1110 : truth profile.values (Atom.pool 2 49) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 49) u1809) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 33 (by decide)) inv66) (fun tail => tail)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (stripKnown (stripKnown (step7547 profile) u98) u15) (fun tail => tail)
  have u1108 : truth profile.values (Atom.cut 2 16 33) = false :=
    forceHead (sat_cut_left profile.values 2 16 33) (fun tail => stripKnown (tail) u145)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 48 (by decide)) (fun tail => stripKnown (tail) inv177)
  have u1109 : truth profile.values (Atom.cut 2 1 48) = false :=
    forceHead (sat_cut_right profile.values 2 1 48) (fun tail => stripKnown (tail) inv177)
  have u1107 : truth profile.values (Atom.cut 2 17 32) = false :=
    forceHead (sat_cut_right profile.values 2 17 32) (fun tail => stripKnown (tail) u161)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 49) u1110) u1107) u1108) u1109

theorem step7708 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 1), false)] := by
  classical
  by_contra hfalse
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.head _) h)
  have u2400 : truth profile.values (Atom.bad 1 1 15) = false :=
    forceHead (sat_bad_own profile.values 1 1 15) (fun tail => stripKnown (tail) inv66)
  have u2401 : truth profile.values (Atom.bad 1 1 49) = false :=
    forceHead (sat_bad_own profile.values 1 1 49) (fun tail => stripKnown (tail) inv66)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (step7705 profile) (fun tail => stripKnown (tail) inv66)
  have u2398 : truth profile.values (Atom.bad 0 14 15) = false :=
    forceHead (sat_bad_own profile.values 0 14 15) (fun tail => stripKnown (tail) u15)
  have u2399 : truth profile.values (Atom.bad 0 14 62) = false :=
    forceHead (sat_bad_own profile.values 0 14 62) (fun tail => stripKnown (tail) u15)
  have u177 : truth profile.values (Atom.value 2 48) = true :=
    forceHead (step7707 profile) (fun tail => stripKnown (tail) inv66)
  have u1850 : truth profile.values (Atom.bad 2 48 49) = false :=
    forceHead (sat_bad_own profile.values 2 48 49) (fun tail => stripKnown (tail) u177)
  have u1851 : truth profile.values (Atom.bad 2 48 62) = false :=
    forceHead (sat_bad_own profile.values 2 48 62) (fun tail => stripKnown (tail) u177)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 649) u2398) u2399) u2400) u2401) u1851) u1850

theorem step7709 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 4), false)] := by
  classical
  by_contra hfalse
  have inv553 : truth profile.values (Atom.cut 1 1 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 4), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 4) inv553) u66

theorem step7710 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 6), false)] := by
  classical
  by_contra hfalse
  have inv559 : truth profile.values (Atom.cut 1 1 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 6), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 6) inv559) u66

theorem step7711 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 8), false)] := by
  classical
  by_contra hfalse
  have inv561 : truth profile.values (Atom.cut 1 1 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 8), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 8) inv561) u66

theorem step7712 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 10), false)] := by
  classical
  by_contra hfalse
  have inv567 : truth profile.values (Atom.cut 1 1 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 10), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 10) inv567) u66

theorem step7713 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 12), false)] := by
  classical
  by_contra hfalse
  have inv573 : truth profile.values (Atom.cut 1 1 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 12), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 12) inv573) u66

theorem step7714 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 14), false)] := by
  classical
  by_contra hfalse
  have inv585 : truth profile.values (Atom.cut 1 1 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 14), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 14) inv585) u66

theorem step7715 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 16), false)] := by
  classical
  by_contra hfalse
  have inv587 : truth profile.values (Atom.cut 1 1 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 16), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 16) inv587) u66

theorem step7716 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 18), false)] := by
  classical
  by_contra hfalse
  have inv593 : truth profile.values (Atom.cut 1 1 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 18), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 18) inv593) u66

theorem step7717 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 20), false)] := by
  classical
  by_contra hfalse
  have inv599 : truth profile.values (Atom.cut 1 1 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 20), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 20) inv599) u66

theorem step7718 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 22), false)] := by
  classical
  by_contra hfalse
  have inv611 : truth profile.values (Atom.cut 1 1 22) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 22), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 22) inv611) u66

theorem step7719 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 24), false)] := by
  classical
  by_contra hfalse
  have inv617 : truth profile.values (Atom.cut 1 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 24), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 24) inv617) u66

theorem step7720 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 26), false)] := by
  classical
  by_contra hfalse
  have inv629 : truth profile.values (Atom.cut 1 1 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 26), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 26) inv629) u66

theorem step7721 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 28), false)] := by
  classical
  by_contra hfalse
  have inv641 : truth profile.values (Atom.cut 1 1 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 28), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 28) inv641) u66

theorem step7722 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 30), false)] := by
  classical
  by_contra hfalse
  have inv665 : truth profile.values (Atom.cut 1 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 30), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 30) inv665) u66

theorem step7723 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 32), false)] := by
  classical
  by_contra hfalse
  have inv667 : truth profile.values (Atom.cut 1 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 32), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 32) inv667) u66

theorem step7724 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 34), false)] := by
  classical
  by_contra hfalse
  have inv673 : truth profile.values (Atom.cut 1 1 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 34), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 34) inv673) u66

theorem step7725 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 36), false)] := by
  classical
  by_contra hfalse
  have inv679 : truth profile.values (Atom.cut 1 1 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 36), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 36) inv679) u66

theorem step7726 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 38), false)] := by
  classical
  by_contra hfalse
  have inv691 : truth profile.values (Atom.cut 1 1 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 38), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 38) inv691) u66

theorem step7727 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 40), false)] := by
  classical
  by_contra hfalse
  have inv697 : truth profile.values (Atom.cut 1 1 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 40), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 40) inv697) u66

theorem step7728 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 42), false)] := by
  classical
  by_contra hfalse
  have inv709 : truth profile.values (Atom.cut 1 1 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 42), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 42) inv709) u66

theorem step7729 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 44), false)] := by
  classical
  by_contra hfalse
  have inv721 : truth profile.values (Atom.cut 1 1 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 44), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 44) inv721) u66

theorem step7730 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 46), false)] := by
  classical
  by_contra hfalse
  have inv745 : truth profile.values (Atom.cut 1 1 46) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 46), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 46) inv745) u66

theorem step7731 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 48), false)] := by
  classical
  by_contra hfalse
  have inv751 : truth profile.values (Atom.cut 1 1 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 48), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 48) inv751) u66

theorem step7732 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 50), false)] := by
  classical
  by_contra hfalse
  have inv763 : truth profile.values (Atom.cut 1 1 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 50), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 50) inv763) u66

theorem step7733 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 1 52), false)] := by
  classical
  by_contra hfalse
  have inv775 : truth profile.values (Atom.cut 1 1 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 52), false)) (List.Mem.head _) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7708 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 1 52) inv775) u66

end BinaryPMMS
