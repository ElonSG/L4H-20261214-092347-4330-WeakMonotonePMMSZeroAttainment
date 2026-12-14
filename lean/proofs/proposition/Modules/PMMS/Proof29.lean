import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof03
import PMMS.Proof04
import PMMS.Proof05
import PMMS.Proof06
import PMMS.Proof12
import PMMS.Proof13
import PMMS.Proof14
import PMMS.Proof15
import PMMS.Proof16
import PMMS.Proof18
import PMMS.Proof19
import PMMS.Proof20
import PMMS.Proof21
import PMMS.Proof22
import PMMS.Proof23
import PMMS.Proof24
import PMMS.Proof25
import PMMS.Proof26
import PMMS.Proof27
import PMMS.Proof28

namespace BinaryPMMS

theorem step8642 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 6), true), ((Atom.bad 0 28 63), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv7 : truth profile.values (Atom.value 0 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 6), true)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (step8229 profile) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (step8237 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (step8152 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (step8386 profile) (fun tail => tail)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (step8441 profile) (fun tail => tail)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (step8340 profile) (fun tail => tail)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (step8379 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    forceHead (step8162 profile) (fun tail => tail)
  have u1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    forceHead (step8108 profile) (fun tail => tail)
  have u1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    forceHead (step8135 profile) (fun tail => tail)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (step8641 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) inv2668) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_left profile.values 1 3 36) (fun tail => stripKnown (tail) u68)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_right profile.values 1 4 35) (fun tail => stripKnown (tail) u100)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    forceHead (sat_bad_pool profile.values 1 0 39) (fun tail => stripKnown (tail) u692)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (step7799 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u761) u759) u757) u758) u760)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) inv131)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_right profile.values 1 8 35) (fun tail => stripKnown (tail) u100)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (step7793 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u707) u706) u703) u704) u705)
  have u1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    forceHead (sat_bad_pool profile.values 1 0 43) (fun tail => stripKnown (tail) u710)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8629 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7537 profile) u81) u1120) u1102) u1048) u1594) u1538) u1362) u1115) u1089) u1043) inv130) (fun tail => tail)
  have u195 : truth profile.values (Atom.cut 0 1 4) = false :=
    forceHead (sat_cut_right profile.values 0 1 4) (fun tail => stripKnown (tail) u5)
  have u196 : truth profile.values (Atom.pool 0 5) = false :=
    forceHead (sat_pool profile.values 0 5) (fun tail => stripKnown (tail) u195)
  have u2978 : truth profile.values (Atom.bad 0 0 5) = false :=
    forceHead (sat_bad_pool profile.values 0 0 5) (fun tail => stripKnown (tail) u196)
  have u595 : truth profile.values (Atom.cut 1 4 16) = false :=
    forceHead (sat_cut_right profile.values 1 4 16) (fun tail => stripKnown (tail) u81)
  have u596 : truth profile.values (Atom.pool 1 20) = false :=
    forceHead (sat_pool profile.values 1 20) (fun tail => stripKnown (tail) u595)
  have u1539 : truth profile.values (Atom.bad 1 0 20) = false :=
    forceHead (sat_bad_pool profile.values 1 0 20) (fun tail => stripKnown (tail) u596)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) u5)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u597 : truth profile.values (Atom.cut 1 5 16) = false :=
    forceHead (sat_cut_right profile.values 1 5 16) (fun tail => stripKnown (tail) u81)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) u73)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (step8628 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (step8627 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2668) u1315) u1768) u1767)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u3101 : truth profile.values (Atom.bad 2 33 51) = false :=
    forceHead (sat_bad_pool profile.values 2 33 51) (fun tail => stripKnown (tail) u1122)
  have u3097 : truth profile.values (Atom.bad 2 1 51) = false :=
    forceHead (sat_bad_pool profile.values 2 1 51) (fun tail => stripKnown (tail) u1122)
  have u1419 : truth profile.values (Atom.bad 2 0 51) = false :=
    forceHead (sat_bad_pool profile.values 2 0 51) (fun tail => stripKnown (tail) u1122)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (step8626 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) u1768) u1767)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    forceHead (sat_bad_pool profile.values 2 5 39) (fun tail => stripKnown (tail) u1050)
  have u2121 : truth profile.values (Atom.bad 2 34 39) = false :=
    forceHead (sat_bad_pool profile.values 2 34 39) (fun tail => stripKnown (tail) u1050)
  have u1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    forceHead (sat_cut_right profile.values 2 24 34) (fun tail => stripKnown (tail) u163)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) u99)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u2086 : truth profile.values (Atom.bad 1 16 50) = false :=
    forceHead (sat_bad_pool profile.values 1 16 50) (fun tail => stripKnown (tail) u756)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_right profile.values 1 8 34) (fun tail => stripKnown (tail) u99)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (step7792 profile) (fun tail => stripKnown (stripKnown (tail) u699) u700)
  have u2143 : truth profile.values (Atom.bad 1 0 42) = false :=
    forceHead (sat_bad_pool profile.values 1 0 42) (fun tail => stripKnown (tail) u702)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) u99)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u2176 : truth profile.values (Atom.bad 1 4 38) = false :=
    forceHead (sat_bad_pool profile.values 1 4 38) (fun tail => stripKnown (tail) u684)
  have u2548 : truth profile.values (Atom.bad 1 5 39) = false :=
    forceHead (sat_bad_pool profile.values 1 5 39) (fun tail => stripKnown (tail) u692)
  have u2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    forceHead (sat_bad_pool profile.values 1 50 51) (fun tail => stripKnown (tail) u764)
  have u2034 : truth profile.values (Atom.bad 1 18 51) = false :=
    forceHead (sat_bad_pool profile.values 1 18 51) (fun tail => stripKnown (tail) u764)
  have u1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    forceHead (sat_cut_left profile.values 2 2 56) (fun tail => stripKnown (tail) inv131)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) inv7)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) inv7)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) inv7)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) inv7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u2607 : truth profile.values (Atom.bad 0 34 38) = false :=
    forceHead (sat_bad_pool profile.values 0 34 38) (fun tail => stripKnown (tail) u326)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (step8634 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv7) inv2668) inv131) inv130)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_right profile.values 1 4 25) (fun tail => stripKnown (tail) u90)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_right profile.values 1 4 9) (fun tail => stripKnown (tail) u74)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_left profile.values 1 9 20) (fun tail => stripKnown (tail) u74)
  have u598 : truth profile.values (Atom.cut 1 4 17) = false :=
    forceHead (sat_cut_right profile.values 1 4 17) (fun tail => stripKnown (tail) u82)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_right profile.values 1 12 17) (fun tail => stripKnown (tail) u82)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (stripKnown (step7774 profile) u572) (fun tail => stripKnown (tail) u571)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (stripKnown (step7784 profile) u639) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u638) u637) u636) u640)
  have u600 : truth profile.values (Atom.pool 1 21) = false :=
    forceHead (stripKnown (step7778 profile) u597) (fun tail => stripKnown (tail) u598)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u2085 : truth profile.values (Atom.bad 1 16 29) = false :=
    forceHead (sat_bad_pool profile.values 1 16 29) (fun tail => stripKnown (tail) u642)
  have u2119 : truth profile.values (Atom.bad 1 24 29) = false :=
    forceHead (sat_bad_pool profile.values 1 24 29) (fun tail => stripKnown (tail) u642)
  have u2175 : truth profile.values (Atom.bad 1 4 29) = false :=
    forceHead (sat_bad_pool profile.values 1 4 29) (fun tail => stripKnown (tail) u642)
  have u2549 : truth profile.values (Atom.bad 1 5 29) = false :=
    forceHead (sat_bad_pool profile.values 1 5 29) (fun tail => stripKnown (tail) u642)
  have u2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    forceHead (sat_bad_pool profile.values 1 0 21) (fun tail => stripKnown (tail) u600)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (step8635 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2142) u2175) u2085) u2096) u2607) u1539) u1607) u2097) u2086) u2143) u2176) u1538)
  have u2546 : truth profile.values (Atom.bad 0 34 39) = true :=
    forceHead (step8639 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u995) u2549) u2119) u222) u362) u224) u214) u816) u818) u3097) u3153) u1172) u2548) u2040) u99) u1177) u999)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 39) u2546) (fun tail => tail)
  have u334 : truth profile.values (Atom.pool 0 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 34 39) u2546) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_right profile.values 0 20 34) (fun tail => stripKnown (tail) u35)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) u33)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) u33)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) u33)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    forceHead (sat_bad_pool profile.values 0 0 54) (fun tail => stripKnown (tail) u426)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (step8640 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3015) u357) u222) u2978) u362) u224) u816) u818) u3101) u1419) u2034) u99) u1079)
  have u2120 : truth profile.values (Atom.bad 1 24 58) = false :=
    forceHead (sat_bad_pool profile.values 1 24 58) (fun tail => stripKnown (tail) u820)
  have u333 : truth profile.values (Atom.cut 0 1 38) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 39) u334) u327) u328) u329) u330) u331) u332) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 1 38) u333) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 5 (by decide)) u2) (fun tail => tail)
  have u1749 : truth profile.values (Atom.bad 0 5 39) = false :=
    forceHead (sat_bad_own profile.values 0 5 39) (fun tail => stripKnown (tail) u6)
  have u1750 : truth profile.values (Atom.bad 0 5 29) = false :=
    forceHead (sat_bad_own profile.values 0 5 29) (fun tail => stripKnown (tail) u6)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = true :=
    forceHead (stripKnown (stripKnown (step7765 profile) u6) u1636) (fun tail => tail)
  have u2122 : truth profile.values (Atom.bad 2 34 58) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 600) u1750) u1749) u2119) u2120) u2121) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 58 63) u2166) (fun tail => tail)
  have u1178 : truth profile.values (Atom.pool 2 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 34 58) u2122) (fun tail => tail)
  have u171 : truth profile.values (Atom.value 2 42) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 42 58 (by decide)) (fun tail => stripKnown (tail) u187)
  have u1173 : truth profile.values (Atom.cut 2 18 40) = true :=
    forceHead (step7836 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1178) u1172) u1174) u1177) u1175) u1171)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 42 (by decide)) (fun tail => stripKnown (tail) u171)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 18 40) u1173) u169

theorem step8643 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 28 63), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (step8229 profile) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (step8237 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (step8152 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (step8242 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u1368 : truth profile.values (Atom.bad 2 24 56) = false :=
    forceHead (step8219 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    forceHead (step8107 profile) (fun tail => tail)
  have u1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    forceHead (step8161 profile) (fun tail => tail)
  have u1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    forceHead (step8134 profile) (fun tail => tail)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (step8121 profile) (fun tail => tail)
  have u2547 : truth profile.values (Atom.bad 0 34 58) = false :=
    forceHead (step8513 profile) (fun tail => tail)
  have u845 : truth profile.values (Atom.cut 1 29 32) = false :=
    forceHead (step8247 profile) (fun tail => tail)
  have u1211 : truth profile.values (Atom.cut 2 13 48) = false :=
    forceHead (step8110 profile) (fun tail => tail)
  have u1210 : truth profile.values (Atom.cut 2 16 45) = false :=
    forceHead (step8138 profile) (fun tail => tail)
  have u1203 : truth profile.values (Atom.cut 2 29 32) = false :=
    forceHead (step8165 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u2614 : truth profile.values (Atom.bad 0 2 27) = false :=
    forceHead (step8616 profile) (fun tail => tail)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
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
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) inv131)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) inv131)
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
  have u1217 : truth profile.values (Atom.cut 2 1 60) = false :=
    forceHead (sat_cut_left profile.values 2 1 60) (fun tail => stripKnown (tail) inv130)
  have u1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    forceHead (sat_cut_left profile.values 2 1 56) (fun tail => stripKnown (tail) inv130)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) inv130)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) inv2668) (fun tail => tail)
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
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_left profile.values 1 3 4) (fun tail => stripKnown (tail) u68)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_left profile.values 1 3 36) (fun tail => stripKnown (tail) u68)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_right profile.values 1 24 33) (fun tail => stripKnown (tail) u98)
  have u846 : truth profile.values (Atom.cut 1 28 33) = false :=
    forceHead (sat_cut_right profile.values 1 28 33) (fun tail => stripKnown (tail) u98)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) u99)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_right profile.values 1 24 34) (fun tail => stripKnown (tail) u99)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (step7772 profile) (fun tail => stripKnown (tail) u557)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (step7793 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u707) u706) u703) u704) u705)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (step7799 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u761) u759) u757) u758) u760)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    forceHead (sat_bad_pool profile.values 1 0 7) (fun tail => stripKnown (tail) u560)
  have u1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    forceHead (sat_bad_pool profile.values 1 0 43) (fun tail => stripKnown (tail) u710)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    forceHead (sat_bad_pool profile.values 1 0 39) (fun tail => stripKnown (tail) u692)
  have u1365 : truth profile.values (Atom.bad 1 32 39) = false :=
    forceHead (sat_bad_pool profile.values 1 32 39) (fun tail => stripKnown (tail) u692)
  have u2172 : truth profile.values (Atom.bad 1 36 38) = false :=
    forceHead (sat_bad_pool profile.values 1 36 38) (fun tail => stripKnown (tail) u684)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (step8626 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) u1768) u1767)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_left profile.values 2 3 24) (fun tail => stripKnown (tail) u132)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (step8627 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2668) u1315) u1768) u1767)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    forceHead (sat_cut_right profile.values 2 24 33) (fun tail => stripKnown (tail) u162)
  have u1204 : truth profile.values (Atom.cut 2 28 33) = false :=
    forceHead (sat_cut_right profile.values 2 28 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    forceHead (sat_bad_pool profile.values 2 5 39) (fun tail => stripKnown (tail) u1050)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8629 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u848 : truth profile.values (Atom.cut 1 24 37) = false :=
    forceHead (sat_cut_left profile.values 1 24 37) (fun tail => stripKnown (tail) u89)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_left profile.values 1 8 48) (fun tail => stripKnown (tail) u73)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u856 : truth profile.values (Atom.cut 1 8 53) = false :=
    forceHead (sat_cut_left profile.values 1 8 53) (fun tail => stripKnown (tail) u73)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) u81)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) u81)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  have u852 : truth profile.values (Atom.cut 1 16 45) = false :=
    forceHead (sat_cut_left profile.values 1 16 45) (fun tail => stripKnown (tail) u81)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7537 profile) u81) u1120) u1102) u1048) u1594) u1538) u1362) u1115) u1089) u1043) inv130) (fun tail => tail)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (step7781 profile) (fun tail => stripKnown (stripKnown (tail) u615) u616)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u1366 : truth profile.values (Atom.bad 1 32 56) = false :=
    forceHead (sat_bad_pool profile.values 1 32 56) (fun tail => stripKnown (tail) u804)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = false :=
    forceHead (sat_bad_pool profile.values 1 0 56) (fun tail => stripKnown (tail) u804)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (step8642 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 7 (by decide)) u7) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 14 (by decide)) u7) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 22 (by decide)) u7) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 38 (by decide)) u7) (fun tail => tail)
  have u2412 : truth profile.values (Atom.bad 0 6 63) = false :=
    forceHead (sat_bad_own profile.values 0 6 63) (fun tail => stripKnown (tail) u7)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u1317 : truth profile.values (Atom.bad 0 7 31) = false :=
    forceHead (sat_bad_own profile.values 0 7 31) (fun tail => stripKnown (tail) u8)
  have u1318 : truth profile.values (Atom.bad 0 7 39) = false :=
    forceHead (sat_bad_own profile.values 0 7 39) (fun tail => stripKnown (tail) u8)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    forceHead (sat_bad_own profile.values 0 14 63) (fun tail => stripKnown (tail) u15)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = false :=
    forceHead (sat_bad_own profile.values 0 22 63) (fun tail => stripKnown (tail) u23)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    forceHead (sat_bad_own profile.values 0 38 63) (fun tail => stripKnown (tail) u39)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 351) u1313) (fun tail => stripKnown (stripKnown (tail) u1315) u1316)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 702) u1313) u1369) u1370) (fun tail => tail)
  have u1367 : truth profile.values (Atom.bad 2 24 31) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 459) u1318) u1317) u1365) u1366) (fun tail => stripKnown (tail) u1368)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = true :=
    forceHead (stripKnown (step7912 profile) u1809) (fun tail => stripKnown (tail) u2384)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 271) u2404) (fun tail => stripKnown (stripKnown (tail) u1778) u1777)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 109) u2410) (fun tail => stripKnown (stripKnown (tail) u1768) u1767)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 218) u2410) u2283) u2282) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  have u185 : truth profile.values (Atom.value 2 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 56 63) u1371) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 31) u1367) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 49 63) u2385) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 63) u2405) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 25 63) u2411) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 25 63) u3075) (fun tail => tail)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u857 : truth profile.values (Atom.cut 1 5 56) = false :=
    forceHead (sat_cut_right profile.values 1 5 56) (fun tail => stripKnown (tail) u121)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u1215 : truth profile.values (Atom.cut 2 5 56) = false :=
    forceHead (sat_cut_right profile.values 2 5 56) (fun tail => stripKnown (tail) u185)
  have u1206 : truth profile.values (Atom.cut 2 24 37) = false :=
    forceHead (sat_cut_left profile.values 2 24 37) (fun tail => stripKnown (tail) u153)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u854 : truth profile.values (Atom.cut 1 12 49) = false :=
    forceHead (sat_cut_right profile.values 1 12 49) (fun tail => stripKnown (tail) u114)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u850 : truth profile.values (Atom.cut 1 20 41) = false :=
    forceHead (sat_cut_right profile.values 1 20 41) (fun tail => stripKnown (tail) u106)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_right profile.values 1 4 25) (fun tail => stripKnown (tail) u90)
  have u847 : truth profile.values (Atom.cut 1 25 36) = false :=
    forceHead (sat_cut_left profile.values 1 25 36) (fun tail => stripKnown (tail) u90)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 17 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u1205 : truth profile.values (Atom.cut 2 25 36) = false :=
    forceHead (sat_cut_left profile.values 2 25 36) (fun tail => stripKnown (tail) u154)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_right profile.values 1 17 40) (fun tail => stripKnown (tail) u105)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_right profile.values 1 18 40) (fun tail => stripKnown (tail) u105)
  have u849 : truth profile.values (Atom.cut 1 21 40) = false :=
    forceHead (sat_cut_right profile.values 1 21 40) (fun tail => stripKnown (tail) u105)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_right profile.values 1 9 48) (fun tail => stripKnown (tail) u113)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_right profile.values 1 10 48) (fun tail => stripKnown (tail) u113)
  have u853 : truth profile.values (Atom.cut 1 13 48) = false :=
    forceHead (sat_cut_right profile.values 1 13 48) (fun tail => stripKnown (tail) u113)
  have u1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    forceHead (sat_cut_right profile.values 2 17 40) (fun tail => stripKnown (tail) u169)
  have u1207 : truth profile.values (Atom.cut 2 21 40) = false :=
    forceHead (sat_cut_right profile.values 2 21 40) (fun tail => stripKnown (tail) u169)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_right profile.values 1 12 17) (fun tail => stripKnown (tail) u82)
  have u851 : truth profile.values (Atom.cut 1 17 44) = false :=
    forceHead (sat_cut_left profile.values 1 17 44) (fun tail => stripKnown (tail) u82)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_left profile.values 1 9 20) (fun tail => stripKnown (tail) u74)
  have u855 : truth profile.values (Atom.cut 1 9 52) = false :=
    forceHead (sat_cut_left profile.values 1 9 52) (fun tail => stripKnown (tail) u74)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u1213 : truth profile.values (Atom.cut 2 9 52) = false :=
    forceHead (sat_cut_left profile.values 2 9 52) (fun tail => stripKnown (tail) u138)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_right profile.values 2 10 17) (fun tail => stripKnown (tail) u146)
  have u1209 : truth profile.values (Atom.cut 2 17 44) = false :=
    forceHead (sat_cut_left profile.values 2 17 44) (fun tail => stripKnown (tail) u146)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) u808) u809) u810) u805)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7804 profile) u817) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u818) u814) u813) u815) u816)
  have u1170 : truth profile.values (Atom.pool 2 57) = false :=
    forceHead (stripKnown (step7835 profile) u1165) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1166) u1163) u1164) u1169) u1167)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (stripKnown (step7784 profile) u639) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u638) u637) u636) u640)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (stripKnown (stripKnown (step7817 profile) u982) u983) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u985) u987) u986)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (step8637 profile) (fun tail => stripKnown (stripKnown (tail) u995) u999)
  have u2275 : truth profile.values (Atom.bad 1 0 57) = false :=
    forceHead (sat_bad_pool profile.values 1 0 57) (fun tail => stripKnown (tail) u812)
  have u2120 : truth profile.values (Atom.bad 1 24 58) = false :=
    forceHead (sat_bad_pool profile.values 1 24 58) (fun tail => stripKnown (tail) u820)
  have u1763 : truth profile.values (Atom.bad 2 0 57) = false :=
    forceHead (sat_bad_pool profile.values 2 0 57) (fun tail => stripKnown (tail) u1170)
  have u2119 : truth profile.values (Atom.bad 1 24 29) = false :=
    forceHead (sat_bad_pool profile.values 1 24 29) (fun tail => stripKnown (tail) u642)
  have u3129 : truth profile.values (Atom.bad 2 25 27) = false :=
    forceHead (sat_bad_pool profile.values 2 25 27) (fun tail => stripKnown (tail) u988)
  have u3078 : truth profile.values (Atom.bad 2 57 63) = true :=
    forceHead (stripKnown (stripKnown (step7976 profile) u2275) u2412) (fun tail => tail)
  have u2546 : truth profile.values (Atom.bad 0 34 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 128) u2547) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2120) u2119) u3153) u3154)
  have u2413 : truth profile.values (Atom.bad 1 57 63) = true :=
    forceHead (stripKnown (stripKnown (step7915 profile) u1763) u2412) (fun tail => tail)
  have u186 : truth profile.values (Atom.value 2 57) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 57 63) u3078) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 39) u2546) (fun tail => tail)
  have u122 : truth profile.values (Atom.value 1 57) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 57 63) u2413) (fun tail => tail)
  have u170 : truth profile.values (Atom.value 2 41) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 41 57 (by decide)) (fun tail => stripKnown (tail) u186)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u858 : truth profile.values (Atom.cut 1 4 57) = false :=
    forceHead (sat_cut_right profile.values 1 4 57) (fun tail => stripKnown (tail) u122)
  have u1208 : truth profile.values (Atom.cut 2 20 41) = false :=
    forceHead (sat_cut_right profile.values 2 20 41) (fun tail => stripKnown (tail) u170)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_right profile.values 0 6 32) (fun tail => stripKnown (tail) u33)
  have u860 : truth profile.values (Atom.pool 1 61) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7806 profile) u848) u850) u845) u858) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u846) u853) u852) u847) u854) u851) u856) u849) u855) u857)
  have u1218 : truth profile.values (Atom.pool 2 61) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7839 profile) u1205) u1209) u1204) u1208) u1206) u1207) u1203) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1210) u1213) u1211) u1215) u1217)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u2171 : truth profile.values (Atom.bad 1 36 61) = false :=
    forceHead (sat_bad_pool profile.values 1 36 61) (fun tail => stripKnown (tail) u860)
  have u3130 : truth profile.values (Atom.bad 2 25 61) = false :=
    forceHead (sat_bad_pool profile.values 2 25 61) (fun tail => stripKnown (tail) u1218)
  have u2615 : truth profile.values (Atom.bad 0 2 38) = false :=
    forceHead (sat_bad_pool profile.values 0 2 38) (fun tail => stripKnown (tail) u326)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 470) u2615) u2614) u2172) u2171) u3129) u3130

theorem step8644 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 6), false), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv7 : truth profile.values (Atom.value 0 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 6), false)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u821 : truth profile.values (Atom.cut 1 27 32) = false :=
    forceHead (step8245 profile) (fun tail => tail)
  have u1187 : truth profile.values (Atom.cut 2 11 48) = false :=
    forceHead (step8109 profile) (fun tail => tail)
  have u1186 : truth profile.values (Atom.cut 2 16 43) = false :=
    forceHead (step8136 profile) (fun tail => tail)
  have u1179 : truth profile.values (Atom.cut 2 27 32) = false :=
    forceHead (step8163 profile) (fun tail => tail)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (step8121 profile) (fun tail => tail)
  have u1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    forceHead (step8107 profile) (fun tail => tail)
  have u1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    forceHead (step8161 profile) (fun tail => tail)
  have u1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    forceHead (step8134 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u845 : truth profile.values (Atom.cut 1 29 32) = false :=
    forceHead (step8247 profile) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2901 : truth profile.values (Atom.bad 0 4 29) = false :=
    forceHead (sat_bad_pool profile.values 0 4 29) (fun tail => stripKnown (tail) u284)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u2178 : truth profile.values (Atom.bad 2 34 38) = false :=
    forceHead (sat_bad_pool profile.values 2 34 38) (fun tail => stripKnown (tail) u1042)
  have u2174 : truth profile.values (Atom.bad 2 2 38) = false :=
    forceHead (sat_bad_pool profile.values 2 2 38) (fun tail => stripKnown (tail) u1042)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_left profile.values 2 2 20) (fun tail => stripKnown (tail) inv131)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (step7813 profile) (fun tail => stripKnown (stripKnown (tail) u959) u961)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1192 : truth profile.values (Atom.cut 2 2 57) = false :=
    forceHead (sat_cut_left profile.values 2 2 57) (fun tail => stripKnown (tail) inv131)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) inv131)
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
  have u1193 : truth profile.values (Atom.cut 2 1 58) = false :=
    forceHead (sat_cut_left profile.values 2 1 58) (fun tail => stripKnown (tail) inv130)
  have u1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    forceHead (sat_cut_left profile.values 2 1 56) (fun tail => stripKnown (tail) inv130)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) inv130)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 7 (by decide)) inv7) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 14 (by decide)) inv7) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 22 (by decide)) inv7) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 38 (by decide)) inv7) (fun tail => tail)
  have u2412 : truth profile.values (Atom.bad 0 6 63) = false :=
    forceHead (sat_bad_own profile.values 0 6 63) (fun tail => stripKnown (tail) inv7)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    forceHead (sat_bad_own profile.values 0 14 63) (fun tail => stripKnown (tail) u15)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = false :=
    forceHead (sat_bad_own profile.values 0 22 63) (fun tail => stripKnown (tail) u23)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    forceHead (sat_bad_own profile.values 0 38 63) (fun tail => stripKnown (tail) u39)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 351) u1313) (fun tail => stripKnown (stripKnown (tail) u1315) u1316)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = true :=
    forceHead (stripKnown (step7912 profile) u1809) (fun tail => stripKnown (tail) u2384)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 271) u2404) (fun tail => stripKnown (stripKnown (tail) u1778) u1777)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 109) u2410) (fun tail => stripKnown (stripKnown (tail) u1768) u1767)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 49 63) u2385) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 63) u2405) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 25 63) u2411) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u833 : truth profile.values (Atom.cut 1 3 56) = false :=
    forceHead (sat_cut_right profile.values 1 3 56) (fun tail => stripKnown (tail) u121)
  have u857 : truth profile.values (Atom.cut 1 5 56) = false :=
    forceHead (sat_cut_right profile.values 1 5 56) (fun tail => stripKnown (tail) u121)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_right profile.values 1 8 49) (fun tail => stripKnown (tail) u114)
  have u830 : truth profile.values (Atom.cut 1 10 49) = false :=
    forceHead (sat_cut_right profile.values 1 10 49) (fun tail => stripKnown (tail) u114)
  have u854 : truth profile.values (Atom.cut 1 12 49) = false :=
    forceHead (sat_cut_right profile.values 1 12 49) (fun tail => stripKnown (tail) u114)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_right profile.values 1 16 41) (fun tail => stripKnown (tail) u106)
  have u826 : truth profile.values (Atom.cut 1 18 41) = false :=
    forceHead (sat_cut_right profile.values 1 18 41) (fun tail => stripKnown (tail) u106)
  have u850 : truth profile.values (Atom.cut 1 20 41) = false :=
    forceHead (sat_cut_right profile.values 1 20 41) (fun tail => stripKnown (tail) u106)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_right profile.values 1 4 25) (fun tail => stripKnown (tail) u90)
  have u823 : truth profile.values (Atom.cut 1 25 34) = false :=
    forceHead (sat_cut_left profile.values 1 25 34) (fun tail => stripKnown (tail) u90)
  have u847 : truth profile.values (Atom.cut 1 25 36) = false :=
    forceHead (sat_cut_left profile.values 1 25 36) (fun tail => stripKnown (tail) u90)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_right profile.values 1 3 24) (fun tail => stripKnown (tail) u89)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_left profile.values 1 24 33) (fun tail => stripKnown (tail) u89)
  have u824 : truth profile.values (Atom.cut 1 24 35) = false :=
    forceHead (sat_cut_left profile.values 1 24 35) (fun tail => stripKnown (tail) u89)
  have u848 : truth profile.values (Atom.cut 1 24 37) = false :=
    forceHead (sat_cut_left profile.values 1 24 37) (fun tail => stripKnown (tail) u89)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_right profile.values 1 17 40) (fun tail => stripKnown (tail) u105)
  have u825 : truth profile.values (Atom.cut 1 19 40) = false :=
    forceHead (sat_cut_right profile.values 1 19 40) (fun tail => stripKnown (tail) u105)
  have u849 : truth profile.values (Atom.cut 1 21 40) = false :=
    forceHead (sat_cut_right profile.values 1 21 40) (fun tail => stripKnown (tail) u105)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_right profile.values 1 9 48) (fun tail => stripKnown (tail) u113)
  have u829 : truth profile.values (Atom.cut 1 11 48) = false :=
    forceHead (sat_cut_right profile.values 1 11 48) (fun tail => stripKnown (tail) u113)
  have u853 : truth profile.values (Atom.cut 1 13 48) = false :=
    forceHead (sat_cut_right profile.values 1 13 48) (fun tail => stripKnown (tail) u113)
  have u624 : truth profile.values (Atom.cut 1 10 17) = false :=
    forceHead (sat_cut_right profile.values 1 10 17) (fun tail => stripKnown (tail) u82)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_right profile.values 1 12 17) (fun tail => stripKnown (tail) u82)
  have u827 : truth profile.values (Atom.cut 1 17 42) = false :=
    forceHead (sat_cut_left profile.values 1 17 42) (fun tail => stripKnown (tail) u82)
  have u851 : truth profile.values (Atom.cut 1 17 44) = false :=
    forceHead (sat_cut_left profile.values 1 17 44) (fun tail => stripKnown (tail) u82)
  have u822 : truth profile.values (Atom.cut 1 26 33) = false :=
    forceHead (sat_cut_right profile.values 1 26 33) (fun tail => stripKnown (tail) u98)
  have u846 : truth profile.values (Atom.cut 1 28 33) = false :=
    forceHead (sat_cut_right profile.values 1 28 33) (fun tail => stripKnown (tail) u98)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_left profile.values 1 9 18) (fun tail => stripKnown (tail) u74)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_left profile.values 1 9 20) (fun tail => stripKnown (tail) u74)
  have u831 : truth profile.values (Atom.cut 1 9 50) = false :=
    forceHead (sat_cut_left profile.values 1 9 50) (fun tail => stripKnown (tail) u74)
  have u855 : truth profile.values (Atom.cut 1 9 52) = false :=
    forceHead (sat_cut_left profile.values 1 9 52) (fun tail => stripKnown (tail) u74)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u832 : truth profile.values (Atom.cut 1 8 51) = false :=
    forceHead (sat_cut_left profile.values 1 8 51) (fun tail => stripKnown (tail) u73)
  have u856 : truth profile.values (Atom.cut 1 8 53) = false :=
    forceHead (sat_cut_left profile.values 1 8 53) (fun tail => stripKnown (tail) u73)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) u81)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u828 : truth profile.values (Atom.cut 1 16 43) = false :=
    forceHead (sat_cut_left profile.values 1 16 43) (fun tail => stripKnown (tail) u81)
  have u852 : truth profile.values (Atom.cut 1 16 45) = false :=
    forceHead (sat_cut_left profile.values 1 16 45) (fun tail => stripKnown (tail) u81)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) u808) u809) u810) u805)
  have u836 : truth profile.values (Atom.pool 1 59) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7805 profile) u833) u825) u821) u823) u827) u826) u822) u824) u828) u830) u829) u832) (fun tail => stripKnown (tail) u831)
  have u630 : truth profile.values (Atom.pool 1 27) = false :=
    forceHead (step7783 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u627) u625) u624) u626) u623)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (stripKnown (step7784 profile) u639) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u638) u637) u636) u640)
  have u2275 : truth profile.values (Atom.bad 1 0 57) = false :=
    forceHead (sat_bad_pool profile.values 1 0 57) (fun tail => stripKnown (tail) u812)
  have u2608 : truth profile.values (Atom.bad 1 25 59) = false :=
    forceHead (sat_bad_pool profile.values 1 25 59) (fun tail => stripKnown (tail) u836)
  have u2616 : truth profile.values (Atom.bad 1 25 27) = false :=
    forceHead (sat_bad_pool profile.values 1 25 27) (fun tail => stripKnown (tail) u630)
  have u2609 : truth profile.values (Atom.bad 1 25 29) = false :=
    forceHead (sat_bad_pool profile.values 1 25 29) (fun tail => stripKnown (tail) u642)
  have u3078 : truth profile.values (Atom.bad 2 57 63) = true :=
    forceHead (stripKnown (stripKnown (step7976 profile) u2275) u2412) (fun tail => tail)
  have u186 : truth profile.values (Atom.value 2 57) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 57 63) u3078) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 25 57 (by decide)) (fun tail => stripKnown (tail) u186)
  have u170 : truth profile.values (Atom.value 2 41) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 41 57 (by decide)) (fun tail => stripKnown (tail) u186)
  have u178 : truth profile.values (Atom.value 2 49) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 49 57 (by decide)) (fun tail => stripKnown (tail) u186)
  have u185 : truth profile.values (Atom.value 2 56) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 56 57 (by decide)) (fun tail => stripKnown (tail) u186)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 17 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u1181 : truth profile.values (Atom.cut 2 25 34) = false :=
    forceHead (sat_cut_left profile.values 2 25 34) (fun tail => stripKnown (tail) u154)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 41 (by decide)) (fun tail => stripKnown (tail) u170)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 41 (by decide)) (fun tail => stripKnown (tail) u170)
  have u1184 : truth profile.values (Atom.cut 2 18 41) = false :=
    forceHead (sat_cut_right profile.values 2 18 41) (fun tail => stripKnown (tail) u170)
  have u1188 : truth profile.values (Atom.cut 2 10 49) = false :=
    forceHead (sat_cut_right profile.values 2 10 49) (fun tail => stripKnown (tail) u178)
  have u1191 : truth profile.values (Atom.cut 2 3 56) = false :=
    forceHead (sat_cut_right profile.values 2 3 56) (fun tail => stripKnown (tail) u185)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u1189 : truth profile.values (Atom.cut 2 9 50) = false :=
    forceHead (sat_cut_left profile.values 2 9 50) (fun tail => stripKnown (tail) u138)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_right profile.values 2 10 17) (fun tail => stripKnown (tail) u146)
  have u1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    forceHead (sat_cut_left profile.values 2 17 40) (fun tail => stripKnown (tail) u146)
  have u1185 : truth profile.values (Atom.cut 2 17 42) = false :=
    forceHead (sat_cut_left profile.values 2 17 42) (fun tail => stripKnown (tail) u146)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_right profile.values 2 3 24) (fun tail => stripKnown (tail) u153)
  have u1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    forceHead (sat_cut_left profile.values 2 24 33) (fun tail => stripKnown (tail) u153)
  have u1182 : truth profile.values (Atom.cut 2 24 35) = false :=
    forceHead (sat_cut_left profile.values 2 24 35) (fun tail => stripKnown (tail) u153)
  have u1180 : truth profile.values (Atom.cut 2 26 33) = false :=
    forceHead (sat_cut_right profile.values 2 26 33) (fun tail => stripKnown (tail) u162)
  have u1183 : truth profile.values (Atom.cut 2 19 40) = false :=
    forceHead (sat_cut_right profile.values 2 19 40) (fun tail => stripKnown (tail) u169)
  have u1194 : truth profile.values (Atom.pool 2 59) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7837 profile) u1183) u1180) u1179) u1192) u1186) u1182) u1185) u1181) u1184) u1188) u1189) u1187) u1191) u1193) (fun tail => tail)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (stripKnown (stripKnown (step7817 profile) u982) u983) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u985) u987) u986)
  have u1170 : truth profile.values (Atom.pool 2 57) = false :=
    forceHead (stripKnown (step7835 profile) u1165) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1166) u1163) u1164) u1169) u1167)
  have u2177 : truth profile.values (Atom.bad 2 34 59) = false :=
    forceHead (sat_bad_pool profile.values 2 34 59) (fun tail => stripKnown (tail) u1194)
  have u2173 : truth profile.values (Atom.bad 2 2 27) = false :=
    forceHead (sat_bad_pool profile.values 2 2 27) (fun tail => stripKnown (tail) u988)
  have u1763 : truth profile.values (Atom.bad 2 0 57) = false :=
    forceHead (sat_bad_pool profile.values 2 0 57) (fun tail => stripKnown (tail) u1170)
  have u2902 : truth profile.values (Atom.bad 0 4 38) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 601) u2901) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2609) u2608) u2178) u2177)
  have u2413 : truth profile.values (Atom.bad 1 57 63) = true :=
    forceHead (stripKnown (stripKnown (step7915 profile) u1763) u2412) (fun tail => tail)
  have u326 : truth profile.values (Atom.pool 0 38) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 4 38) u2902) (fun tail => tail)
  have u122 : truth profile.values (Atom.value 1 57) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 57 63) u2413) (fun tail => tail)
  have u323 : truth profile.values (Atom.cut 0 6 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 38) u326) (fun tail => stripKnown (stripKnown (tail) u324) u325)
  have u858 : truth profile.values (Atom.cut 1 4 57) = false :=
    forceHead (sat_cut_right profile.values 1 4 57) (fun tail => stripKnown (tail) u122)
  have u33 : truth profile.values (Atom.value 0 32) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 6 32) u323) (fun tail => tail)
  have u860 : truth profile.values (Atom.pool 1 61) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7806 profile) u848) u850) u845) u858) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u846) u853) u852) u847) u854) u851) u856) u849) u855) u857)
  have u37 : truth profile.values (Atom.value 0 36) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 36 (by decide)) u33) (fun tail => tail)
  have u2617 : truth profile.values (Atom.bad 1 25 61) = false :=
    forceHead (sat_bad_pool profile.values 1 25 61) (fun tail => stripKnown (tail) u860)
  have u2897 : truth profile.values (Atom.bad 0 36 61) = false :=
    forceHead (sat_bad_own profile.values 0 36 61) (fun tail => stripKnown (tail) u37)
  have u2898 : truth profile.values (Atom.bad 0 36 38) = false :=
    forceHead (sat_bad_own profile.values 0 36 38) (fun tail => stripKnown (tail) u37)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 115) u2897) u2898) u2617) u2616) u2174) u2173

theorem step8645 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 32), false), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv33 : truth profile.values (Atom.value 0 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), false)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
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
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) inv130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u34 : truth profile.values (Atom.value 0 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 33 (by decide)) inv33) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 34 (by decide)) inv33) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 40 (by decide)) inv33) (fun tail => tail)
  have u49 : truth profile.values (Atom.value 0 48) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 48 (by decide)) inv33) (fun tail => tail)
  have u42 : truth profile.values (Atom.value 0 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 33 41 (by decide)) u34) (fun tail => tail)
  have u43 : truth profile.values (Atom.value 0 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 42 (by decide)) u35) (fun tail => tail)
  have u57 : truth profile.values (Atom.value 0 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 40 56 (by decide)) u41) (fun tail => tail)
  have u1775 : truth profile.values (Atom.bad 0 41 63) = false :=
    forceHead (sat_bad_own profile.values 0 41 63) (fun tail => stripKnown (tail) u42)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    forceHead (sat_bad_own profile.values 0 42 63) (fun tail => stripKnown (tail) u43)
  have u2758 : truth profile.values (Atom.bad 0 56 63) = false :=
    forceHead (sat_bad_own profile.values 0 56 63) (fun tail => stripKnown (tail) u57)
  have u1776 : truth profile.values (Atom.bad 1 22 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 93) u1775) (fun tail => stripKnown (stripKnown (tail) u1777) u1778)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 91) u2474) (fun tail => stripKnown (stripKnown (tail) u1668) u1667)
  have u2759 : truth profile.values (Atom.bad 1 7 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 13) u2758) (fun tail => stripKnown (stripKnown (tail) u1316) u1315)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 22 63) u1776) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 21 63) u2475) (fun tail => tail)
  have u72 : truth profile.values (Atom.value 1 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 7 63) u2759) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_left profile.values 1 7 8) (fun tail => stripKnown (tail) u72)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_left profile.values 1 6 9) (fun tail => stripKnown (tail) u71)
  exact stripKnown (stripKnown (stripKnown (stripKnown (step8297 profile) u49) u580) u70) u579

theorem step8646 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 34), false), ((Atom.pool 1 58), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv35 : truth profile.values (Atom.value 0 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), false)) (List.Mem.head _) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (step8364 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (step8487 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u845 : truth profile.values (Atom.cut 1 29 32) = false :=
    forceHead (step8247 profile) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (step8436 profile) (fun tail => tail)
  have u2555 : truth profile.values (Atom.bad 0 2 58) = false :=
    forceHead (step8514 profile) (fun tail => tail)
  have u3025 : truth profile.values (Atom.bad 0 0 14) = false :=
    forceHead (step8565 profile) (fun tail => tail)
  have u1211 : truth profile.values (Atom.cut 2 13 48) = false :=
    forceHead (step8110 profile) (fun tail => tail)
  have u1210 : truth profile.values (Atom.cut 2 16 45) = false :=
    forceHead (step8138 profile) (fun tail => tail)
  have u1203 : truth profile.values (Atom.cut 2 29 32) = false :=
    forceHead (step8165 profile) (fun tail => tail)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = false :=
    forceHead (sat_bad_pool profile.values 1 0 58) (fun tail => stripKnown (tail) inv820)
  have u2116 : truth profile.values (Atom.bad 1 56 58) = false :=
    forceHead (sat_bad_pool profile.values 1 56 58) (fun tail => stripKnown (tail) inv820)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) u5)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_right profile.values 0 1 6) (fun tail => stripKnown (tail) u7)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u2554 : truth profile.values (Atom.bad 0 2 7) = false :=
    forceHead (sat_bad_pool profile.values 0 2 7) (fun tail => stripKnown (tail) u202)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (stripKnown (step7378 profile) u21) (fun tail => tail)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    forceHead (sat_bad_pool profile.values 0 0 21) (fun tail => stripKnown (tail) u242)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u3155 : truth profile.values (Atom.bad 2 5 7) = false :=
    forceHead (sat_bad_pool profile.values 2 5 7) (fun tail => stripKnown (tail) u918)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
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
  have u1217 : truth profile.values (Atom.cut 2 1 60) = false :=
    forceHead (sat_cut_left profile.values 2 1 60) (fun tail => stripKnown (tail) inv130)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 35 (by decide)) inv35) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 38 (by decide)) inv35) (fun tail => tail)
  have u43 : truth profile.values (Atom.value 0 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 42 (by decide)) inv35) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 50 (by decide)) inv35) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 35 39 (by decide)) u36) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    forceHead (sat_bad_own profile.values 0 38 63) (fun tail => stripKnown (tail) u39)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 42 58 (by decide)) u43) (fun tail => tail)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    forceHead (sat_bad_own profile.values 0 42 63) (fun tail => stripKnown (tail) u43)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    forceHead (sat_bad_own profile.values 0 50 63) (fun tail => stripKnown (tail) u51)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = true :=
    forceHead (stripKnown (step7855 profile) u1433) (fun tail => stripKnown (tail) u1431)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 109) u2410) (fun tail => stripKnown (stripKnown (tail) u1768) u1767)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 91) u2474) (fun tail => stripKnown (stripKnown (tail) u1668) u1667)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = true :=
    forceHead (stripKnown (stripKnown (step7920 profile) u2494) u1636) (fun tail => tail)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8012 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1309) u2972) u2973) u3009) u3008)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 28 63) u1432) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 25 63) u2411) (fun tail => tail)
  have u3133 : truth profile.values (Atom.bad 2 5 63) = true :=
    forceHead (stripKnown (stripKnown (step7981 profile) u2165) u2466) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 21 63) u2475) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 13 63) u2495) (fun tail => tail)
  have u597 : truth profile.values (Atom.cut 1 5 16) = false :=
    forceHead (sat_cut_right profile.values 1 5 16) (fun tail => stripKnown (tail) u81)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u852 : truth profile.values (Atom.cut 1 16 45) = false :=
    forceHead (sat_cut_left profile.values 1 16 45) (fun tail => stripKnown (tail) u81)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u846 : truth profile.values (Atom.cut 1 28 33) = false :=
    forceHead (sat_cut_left profile.values 1 28 33) (fun tail => stripKnown (tail) u93)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u847 : truth profile.values (Atom.cut 1 25 36) = false :=
    forceHead (sat_cut_left profile.values 1 25 36) (fun tail => stripKnown (tail) u90)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 63) u3133) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u849 : truth profile.values (Atom.cut 1 21 40) = false :=
    forceHead (sat_cut_left profile.values 1 21 40) (fun tail => stripKnown (tail) u86)
  have u853 : truth profile.values (Atom.cut 1 13 48) = false :=
    forceHead (sat_cut_left profile.values 1 13 48) (fun tail => stripKnown (tail) u78)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u854 : truth profile.values (Atom.cut 1 12 49) = false :=
    forceHead (sat_cut_left profile.values 1 12 49) (fun tail => stripKnown (tail) u77)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7518 profile) u77) (fun tail => stripKnown (tail) u631)
  have u850 : truth profile.values (Atom.cut 1 20 41) = false :=
    forceHead (sat_cut_left profile.values 1 20 41) (fun tail => stripKnown (tail) u85)
  have u848 : truth profile.values (Atom.cut 1 24 37) = false :=
    forceHead (sat_cut_left profile.values 1 24 37) (fun tail => stripKnown (tail) u89)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_right profile.values 1 4 9) (fun tail => stripKnown (tail) u74)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_right profile.values 1 6 9) (fun tail => stripKnown (tail) u74)
  have u855 : truth profile.values (Atom.cut 1 9 52) = false :=
    forceHead (sat_cut_left profile.values 1 9 52) (fun tail => stripKnown (tail) u74)
  have u598 : truth profile.values (Atom.cut 1 4 17) = false :=
    forceHead (sat_cut_right profile.values 1 4 17) (fun tail => stripKnown (tail) u82)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_right profile.values 1 8 17) (fun tail => stripKnown (tail) u82)
  have u851 : truth profile.values (Atom.cut 1 17 44) = false :=
    forceHead (sat_cut_left profile.values 1 17 44) (fun tail => stripKnown (tail) u82)
  have u1215 : truth profile.values (Atom.cut 2 5 56) = false :=
    forceHead (sat_cut_left profile.values 2 5 56) (fun tail => stripKnown (tail) u134)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_left profile.values 1 5 8) (fun tail => stripKnown (tail) u70)
  have u857 : truth profile.values (Atom.cut 1 5 56) = false :=
    forceHead (sat_cut_left profile.values 1 5 56) (fun tail => stripKnown (tail) u70)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u858 : truth profile.values (Atom.cut 1 4 57) = false :=
    forceHead (sat_cut_left profile.values 1 4 57) (fun tail => stripKnown (tail) u69)
  have u579 : truth profile.values (Atom.cut 1 7 8) = false :=
    forceHead (sat_cut_right profile.values 1 7 8) (fun tail => stripKnown (tail) u73)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_left profile.values 1 8 34) (fun tail => stripKnown (tail) u73)
  have u856 : truth profile.values (Atom.cut 1 8 53) = false :=
    forceHead (sat_cut_left profile.values 1 8 53) (fun tail => stripKnown (tail) u73)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (stripKnown (step7774 profile) u572) (fun tail => stripKnown (tail) u571)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (step8297 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u580) u70) u579)
  have u600 : truth profile.values (Atom.pool 1 21) = false :=
    forceHead (stripKnown (step7778 profile) u597) (fun tail => stripKnown (tail) u598)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (step7781 profile) (fun tail => stripKnown (stripKnown (tail) u615) u616)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u860 : truth profile.values (Atom.pool 1 61) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7806 profile) u848) u850) u845) u858) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u846) u853) u852) u847) u854) u851) u856) u849) u855) u857)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (step7792 profile) (fun tail => stripKnown (stripKnown (tail) u699) u700)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) u1607) (fun tail => tail)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_right profile.values 0 1 48) (fun tail => stripKnown (tail) u49)
  have u2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    forceHead (sat_bad_pool profile.values 1 0 21) (fun tail => stripKnown (tail) u600)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u2115 : truth profile.values (Atom.bad 1 56 61) = false :=
    forceHead (sat_bad_pool profile.values 1 56 61) (fun tail => stripKnown (tail) u860)
  have u2143 : truth profile.values (Atom.bad 1 0 42) = false :=
    forceHead (sat_bad_pool profile.values 1 0 42) (fun tail => stripKnown (tail) u702)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 28 63) u1608) (fun tail => tail)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 74) u2494) u2097) u2096) (fun tail => tail)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 182) u2474) u2143) u2142) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 218) u2410) u2283) u2282) (fun tail => tail)
  have u3156 : truth profile.values (Atom.bad 2 5 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 371) u2555) u2554) u2116) u2115) u3155) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u1204 : truth profile.values (Atom.cut 2 28 33) = false :=
    forceHead (sat_cut_left profile.values 2 28 33) (fun tail => stripKnown (tail) u157)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 13 63) u3165) (fun tail => tail)
  have u3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    forceHead (sat_bad_pool profile.values 0 0 49) (fun tail => stripKnown (tail) u394)
  have u150 : truth profile.values (Atom.value 2 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 21 63) u3143) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 25 63) u3075) (fun tail => tail)
  have u1218 : truth profile.values (Atom.pool 2 61) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 5 61) u3156) (fun tail => tail)
  have u1208 : truth profile.values (Atom.cut 2 20 41) = false :=
    forceHead (sat_cut_left profile.values 2 20 41) (fun tail => stripKnown (tail) u149)
  have u1206 : truth profile.values (Atom.cut 2 24 37) = false :=
    forceHead (sat_cut_left profile.values 2 24 37) (fun tail => stripKnown (tail) u153)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step8030 profile) u2410) u3024) u3025) u682) u2282) (fun tail => tail)
  have u1207 : truth profile.values (Atom.cut 2 21 40) = false :=
    forceHead (sat_cut_left profile.values 2 21 40) (fun tail => stripKnown (tail) u150)
  have u1205 : truth profile.values (Atom.cut 2 25 36) = false :=
    forceHead (sat_cut_left profile.values 2 25 36) (fun tail => stripKnown (tail) u154)
  have u1213 : truth profile.values (Atom.cut 2 9 52) = false :=
    forceHead (sat_cut_left profile.values 2 9 52) (fun tail => stripKnown (tail) u138)
  have u1209 : truth profile.values (Atom.cut 2 17 44) = false :=
    forceHead (sat_cut_left profile.values 2 17 44) (fun tail => stripKnown (tail) u146)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7839 profile) u1205) u1209) u1204) u1208) u1206) u1207) u1203) u1218) u1210) u1213) u1211) u1215) u1217

theorem step8648 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 9 20), false), ((Atom.bad 1 0 21), true), ((Atom.bad 0 42 63), true), ((Atom.bad 1 34 50), true), ((Atom.bad 0 16 29), true)] := by
  classical
  by_contra hfalse
  have inv995 : truth profile.values (Atom.cut 2 9 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 20), false)) (List.Mem.head _) h)
  have inv2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 21), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 42 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1652 : truth profile.values (Atom.bad 1 34 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2949 : truth profile.values (Atom.bad 0 16 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2950 : truth profile.values (Atom.bad 0 16 50) = false :=
    forceHead (step8505 profile) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 9 20) inv995) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 9 20) inv995) (fun tail => tail)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 13 (by decide)) u138) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 21 (by decide)) u149) (fun tail => tail)
  have u3169 : truth profile.values (Atom.bad 2 13 47) = false :=
    forceHead (sat_bad_own profile.values 2 13 47) (fun tail => stripKnown (tail) u142)
  have u3170 : truth profile.values (Atom.bad 2 13 29) = false :=
    forceHead (sat_bad_own profile.values 2 13 29) (fun tail => stripKnown (tail) u142)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u1651 : truth profile.values (Atom.bad 1 34 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 320) u2950) inv2949) inv1652) (fun tail => stripKnown (stripKnown (tail) u3170) u3169)
  have u2143 : truth profile.values (Atom.bad 1 0 42) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 182) inv2474) (fun tail => stripKnown (stripKnown (tail) inv2142) u3143)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 47) u1651) (fun tail => tail)
  have u702 : truth profile.values (Atom.pool 1 42) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 42) u2143) (fun tail => tail)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_right profile.values 1 8 34) (fun tail => stripKnown (tail) u99)
  exact stripKnown (stripKnown (stripKnown (step7792 profile) u702) u699) u700

theorem step8649 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 8 34), false), ((Atom.bad 2 5 29), true), ((Atom.bad 1 34 58), true), ((Atom.bad 0 0 38), true), ((Atom.bad 0 24 29), true)] := by
  classical
  by_contra hfalse
  have inv700 : truth profile.values (Atom.cut 1 8 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 34), false)) (List.Mem.head _) h)
  have inv3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 29), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 24 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2932 : truth profile.values (Atom.bad 0 24 58) = false :=
    forceHead (step8516 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 8 34) inv700) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 8 34) inv700) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 8 9 (by decide)) u73) (fun tail => tail)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (sat_bad_own profile.values 1 34 39) (fun tail => stripKnown (tail) u99)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 25 (by decide)) u74) (fun tail => tail)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 266) u2932) inv2931) inv1752) u1751) inv3154) (fun tail => tail)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 5 39) u3153) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) inv3009) u2411) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step8014 profile) (fun tail => stripKnown (tail) u1050)
  exact stripKnown (stripKnown (sat_bad_own profile.values 2 38 63) u2284) u167

theorem step8651 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 9), true), ((Atom.value 0 42), false), ((Atom.pool 1 58), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv138 : truth profile.values (Atom.value 2 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 9), true)) (List.Mem.head _) h)
  have inv43 : truth profile.values (Atom.value 0 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 42), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u769 : truth profile.values (Atom.cut 1 21 32) = false :=
    forceHead (step8239 profile) (fun tail => tail)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (step8377 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u2491 : truth profile.values (Atom.bad 0 10 58) = false :=
    forceHead (step8510 profile) (fun tail => tail)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (step8397 profile) (fun tail => tail)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (step8368 profile) (fun tail => tail)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (step8317 profile) (fun tail => tail)
  have u2088 : truth profile.values (Atom.bad 2 34 50) = false :=
    forceHead (step8204 profile) (fun tail => tail)
  have u1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    forceHead (step8162 profile) (fun tail => tail)
  have u1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    forceHead (step8108 profile) (fun tail => tail)
  have u1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    forceHead (step8135 profile) (fun tail => tail)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (step8646 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_right profile.values 0 1 34) (fun tail => stripKnown (tail) u35)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u597 : truth profile.values (Atom.cut 1 5 16) = false :=
    forceHead (sat_cut_right profile.values 1 5 16) (fun tail => stripKnown (tail) u81)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    forceHead (sat_bad_own profile.values 0 42 63) (fun tail => stripKnown (tail) inv43)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 91) u2474) (fun tail => stripKnown (stripKnown (tail) u1668) u1667)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 21 63) u2475) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u598 : truth profile.values (Atom.cut 1 4 17) = false :=
    forceHead (sat_cut_right profile.values 1 4 17) (fun tail => stripKnown (tail) u82)
  have u600 : truth profile.values (Atom.pool 1 21) = false :=
    forceHead (stripKnown (step7778 profile) u597) (fun tail => stripKnown (tail) u598)
  have u2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    forceHead (sat_bad_pool profile.values 1 0 21) (fun tail => stripKnown (tail) u600)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    forceHead (sat_bad_pool profile.values 0 24 29) (fun tail => stripKnown (tail) u284)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    forceHead (sat_bad_pool profile.values 1 34 58) (fun tail => stripKnown (tail) inv820)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u2949 : truth profile.values (Atom.bad 0 16 29) = false :=
    forceHead (sat_bad_pool profile.values 0 16 29) (fun tail => stripKnown (tail) u284)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u1652 : truth profile.values (Atom.bad 1 34 50) = false :=
    forceHead (sat_bad_pool profile.values 1 34 50) (fun tail => stripKnown (tail) u756)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (step8648 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2142) u2474) u1652) u2949)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (step8637 profile) (fun tail => stripKnown (stripKnown (tail) u995) u999)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (step8649 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u3154) u1752) u3009) u2931)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (step7792 profile) (fun tail => stripKnown (stripKnown (tail) u699) u700)
  have u2143 : truth profile.values (Atom.bad 1 0 42) = false :=
    forceHead (sat_bad_pool profile.values 1 0 42) (fun tail => stripKnown (tail) u702)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 182) u2474) u2143) u2142) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 21 63) u3143) (fun tail => tail)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 17 21 (by decide)) (fun tail => stripKnown (tail) u150)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_left profile.values 2 17 36) (fun tail => stripKnown (tail) u146)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 21 (by decide)) (fun tail => stripKnown (tail) u150)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_left profile.values 2 20 33) (fun tail => stripKnown (tail) u149)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (step7831 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1129) u1128) u1130) u1127) u1133) u1131)
  have u3140 : truth profile.values (Atom.bad 2 5 53) = false :=
    forceHead (sat_bad_pool profile.values 2 5 53) (fun tail => stripKnown (tail) u1134)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_left profile.values 1 4 25) (fun tail => stripKnown (tail) u69)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_right profile.values 1 12 17) (fun tail => stripKnown (tail) u82)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_right profile.values 1 8 21) (fun tail => stripKnown (tail) u86)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_left profile.values 1 5 24) (fun tail => stripKnown (tail) u70)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_right profile.values 1 9 20) (fun tail => stripKnown (tail) u85)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (stripKnown (step7784 profile) u639) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u638) u637) u636) u640)
  have u2085 : truth profile.values (Atom.bad 1 16 29) = false :=
    forceHead (sat_bad_pool profile.values 1 16 29) (fun tail => stripKnown (tail) u642)
  have u772 : truth profile.values (Atom.cut 1 16 37) = false :=
    forceHead (sat_cut_left profile.values 1 16 37) (fun tail => stripKnown (tail) u81)
  have u770 : truth profile.values (Atom.cut 1 20 33) = false :=
    forceHead (sat_cut_left profile.values 1 20 33) (fun tail => stripKnown (tail) u85)
  have u774 : truth profile.values (Atom.cut 1 4 49) = false :=
    forceHead (sat_cut_left profile.values 1 4 49) (fun tail => stripKnown (tail) u69)
  have u771 : truth profile.values (Atom.cut 1 17 36) = false :=
    forceHead (sat_cut_left profile.values 1 17 36) (fun tail => stripKnown (tail) u82)
  have u773 : truth profile.values (Atom.cut 1 5 48) = false :=
    forceHead (sat_cut_left profile.values 1 5 48) (fun tail => stripKnown (tail) u70)
  have u776 : truth profile.values (Atom.pool 1 53) = false :=
    forceHead (stripKnown (step7800 profile) u770) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u771) u773) u774) u769) u772)
  have u2149 : truth profile.values (Atom.bad 1 48 53) = false :=
    forceHead (sat_bad_pool profile.values 1 48 53) (fun tail => stripKnown (tail) u776)
  have u609 : truth profile.values (Atom.cut 1 3 20) = false :=
    forceHead (sat_cut_right profile.values 1 3 20) (fun tail => stripKnown (tail) u85)
  have u605 : truth profile.values (Atom.cut 1 7 16) = false :=
    forceHead (sat_cut_right profile.values 1 7 16) (fun tail => stripKnown (tail) u81)
  have u608 : truth profile.values (Atom.cut 1 4 19) = false :=
    forceHead (sat_cut_left profile.values 1 4 19) (fun tail => stripKnown (tail) u69)
  have u606 : truth profile.values (Atom.cut 1 6 17) = false :=
    forceHead (sat_cut_right profile.values 1 6 17) (fun tail => stripKnown (tail) u82)
  have u607 : truth profile.values (Atom.cut 1 5 18) = false :=
    forceHead (sat_cut_left profile.values 1 5 18) (fun tail => stripKnown (tail) u70)
  have u612 : truth profile.values (Atom.pool 1 23) = false :=
    forceHead (step7780 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u609) u607) u608) u605) u606)
  have u1739 : truth profile.values (Atom.bad 1 18 23) = false :=
    forceHead (sat_bad_pool profile.values 1 18 23) (fun tail => stripKnown (tail) u612)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = false :=
    forceHead (sat_bad_pool profile.values 1 0 58) (fun tail => stripKnown (tail) inv820)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 42 58 (by decide)) inv43) (fun tail => tail)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u3133 : truth profile.values (Atom.bad 2 5 63) = true :=
    forceHead (stripKnown (stripKnown (step7981 profile) u2165) u2466) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 63) u3133) (fun tail => tail)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_left profile.values 2 5 10) (fun tail => stripKnown (tail) u134)
  have u2086 : truth profile.values (Atom.bad 1 16 50) = false :=
    forceHead (sat_bad_pool profile.values 1 16 50) (fun tail => stripKnown (tail) u756)
  have u2150 : truth profile.values (Atom.bad 1 48 58) = false :=
    forceHead (sat_bad_pool profile.values 1 48 58) (fun tail => stripKnown (tail) inv820)
  have u1740 : truth profile.values (Atom.bad 1 18 58) = false :=
    forceHead (sat_bad_pool profile.values 1 18 58) (fun tail => stripKnown (tail) inv820)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) u7)
  have u1650 : truth profile.values (Atom.bad 0 13 29) = false :=
    forceHead (sat_bad_pool profile.values 0 13 29) (fun tail => stripKnown (tail) u284)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) u13)
  have u1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    forceHead (sat_cut_left profile.values 2 2 56) (fun tail => stripKnown (tail) inv131)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_left profile.values 2 2 13) (fun tail => stripKnown (tail) inv131)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_left profile.values 2 1 14) (fun tail => stripKnown (tail) inv130)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_right profile.values 2 6 9) (fun tail => stripKnown (tail) inv138)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_left profile.values 2 9 36) (fun tail => stripKnown (tail) inv138)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7811 profile) u939) u938) u943) u942) (fun tail => tail)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u2151 : truth profile.values (Atom.bad 2 10 15) = false :=
    forceHead (sat_bad_pool profile.values 2 10 15) (fun tail => stripKnown (tail) u944)
  have u3139 : truth profile.values (Atom.bad 2 5 15) = false :=
    forceHead (sat_bad_pool profile.values 2 5 15) (fun tail => stripKnown (tail) u944)
  have u1741 : truth profile.values (Atom.bad 2 40 45) = false :=
    forceHead (sat_bad_pool profile.values 2 40 45) (fun tail => stripKnown (tail) u1080)
  have u2490 : truth profile.values (Atom.bad 0 10 15) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 344) u2491) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2150) u2149) u3139) u3140)
  have u228 : truth profile.values (Atom.pool 0 15) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 10 15) u2490) (fun tail => tail)
  have u227 : truth profile.values (Atom.cut 0 1 14) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 15) u228) u221) u222) u223) u224) u225) u226) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 1 14) u227) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 5 (by decide)) u2) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 13 (by decide)) u6) (fun tail => tail)
  have u1701 : truth profile.values (Atom.bad 0 5 15) = false :=
    forceHead (sat_bad_own profile.values 0 5 15) (fun tail => stripKnown (tail) u6)
  have u1702 : truth profile.values (Atom.bad 0 5 53) = false :=
    forceHead (sat_bad_own profile.values 0 5 53) (fun tail => stripKnown (tail) u6)
  have u1737 : truth profile.values (Atom.bad 0 5 23) = false :=
    forceHead (sat_bad_own profile.values 0 5 23) (fun tail => stripKnown (tail) u6)
  have u1738 : truth profile.values (Atom.bad 0 5 45) = false :=
    forceHead (sat_bad_own profile.values 0 5 45) (fun tail => stripKnown (tail) u6)
  have u1649 : truth profile.values (Atom.bad 0 13 47) = false :=
    forceHead (sat_bad_own profile.values 0 13 47) (fun tail => stripKnown (tail) u14)
  have u2152 : truth profile.values (Atom.bad 2 10 58) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 384) u1702) u1701) u2149) u2150) u2151) (fun tail => tail)
  have u1742 : truth profile.values (Atom.bad 2 40 58) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 624) u1737) u1738) u1739) u1740) u1741) (fun tail => tail)
  have u2087 : truth profile.values (Atom.bad 2 34 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 573) u1650) u1649) u2085) u2086) (fun tail => stripKnown (tail) u2088)
  have u1178 : truth profile.values (Atom.pool 2 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 10 58) u2152) (fun tail => tail)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 40 58) u1742) (fun tail => tail)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 34 47) u2087) (fun tail => tail)
  have u1173 : truth profile.values (Atom.cut 2 18 40) = false :=
    forceHead (sat_cut_right profile.values 2 18 40) (fun tail => stripKnown (tail) u169)
  have u1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    forceHead (sat_cut_right profile.values 2 24 34) (fun tail => stripKnown (tail) u163)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7836 profile) u1173) u1178) u1172) u1174) u1177) u1175) u1171

theorem step8652 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 42), false), ((Atom.pool 1 58), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv43 : truth profile.values (Atom.value 0 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 42), false)) (List.Mem.head _) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8395 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (step8439 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (step8340 profile) (fun tail => tail)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (step8441 profile) (fun tail => tail)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (step8386 profile) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (step8377 profile) (fun tail => tail)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (step8238 profile) (fun tail => tail)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (step8555 profile) (fun tail => tail)
  have u2853 : truth profile.values (Atom.bad 0 0 11) = false :=
    forceHead (step8480 profile) (fun tail => tail)
  have u2842 : truth profile.values (Atom.bad 0 16 27) = false :=
    forceHead (step8619 profile) (fun tail => tail)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (step8507 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (step8240 profile) (fun tail => tail)
  have u785 : truth profile.values (Atom.cut 1 23 32) = false :=
    forceHead (step8241 profile) (fun tail => tail)
  have u440 : truth profile.values (Atom.cut 0 2 53) = false :=
    forceHead (step8387 profile) (fun tail => tail)
  have u434 : truth profile.values (Atom.cut 0 16 39) = false :=
    forceHead (step8442 profile) (fun tail => tail)
  have u432 : truth profile.values (Atom.cut 0 18 37) = false :=
    forceHead (step8341 profile) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (step8646 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_right profile.values 0 1 34) (fun tail => stripKnown (tail) u35)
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
  have u1652 : truth profile.values (Atom.bad 1 34 50) = false :=
    forceHead (sat_bad_pool profile.values 1 34 50) (fun tail => stripKnown (tail) u756)
  have u792 : truth profile.values (Atom.cut 1 16 39) = false :=
    forceHead (sat_cut_left profile.values 1 16 39) (fun tail => stripKnown (tail) u81)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) u81)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u597 : truth profile.values (Atom.cut 1 5 16) = false :=
    forceHead (sat_cut_right profile.values 1 5 16) (fun tail => stripKnown (tail) u81)
  have u429 : truth profile.values (Atom.cut 0 21 34) = false :=
    forceHead (sat_cut_right profile.values 0 21 34) (fun tail => stripKnown (tail) u35)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = false :=
    forceHead (sat_bad_pool profile.values 1 0 58) (fun tail => stripKnown (tail) inv820)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    forceHead (sat_bad_pool profile.values 1 34 58) (fun tail => stripKnown (tail) inv820)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) u7)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) u33)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    forceHead (sat_bad_pool profile.values 0 0 54) (fun tail => stripKnown (tail) u426)
  have u427 : truth profile.values (Atom.cut 0 23 32) = false :=
    forceHead (sat_cut_right profile.values 0 23 32) (fun tail => stripKnown (tail) u33)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u436 : truth profile.values (Atom.cut 0 6 49) = false :=
    forceHead (sat_cut_left profile.values 0 6 49) (fun tail => stripKnown (tail) u7)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_left profile.values 0 20 32) (fun tail => stripKnown (tail) u21)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u2854 : truth profile.values (Atom.bad 0 0 52) = false :=
    forceHead (sat_bad_pool profile.values 0 0 52) (fun tail => stripKnown (tail) u410)
  have u2843 : truth profile.values (Atom.bad 0 16 52) = false :=
    forceHead (sat_bad_pool profile.values 0 16 52) (fun tail => stripKnown (tail) u410)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2949 : truth profile.values (Atom.bad 0 16 29) = false :=
    forceHead (sat_bad_pool profile.values 0 16 29) (fun tail => stripKnown (tail) u284)
  have u2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    forceHead (sat_bad_pool profile.values 0 24 29) (fun tail => stripKnown (tail) u284)
  have u1714 : truth profile.values (Atom.bad 0 21 29) = false :=
    forceHead (sat_bad_pool profile.values 0 21 29) (fun tail => stripKnown (tail) u284)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_right profile.values 0 1 12) (fun tail => stripKnown (tail) u13)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u438 : truth profile.values (Atom.cut 0 4 51) = false :=
    forceHead (sat_cut_left profile.values 0 4 51) (fun tail => stripKnown (tail) u5)
  have u430 : truth profile.values (Atom.cut 0 20 35) = false :=
    forceHead (sat_cut_left profile.values 0 20 35) (fun tail => stripKnown (tail) u21)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1718 : truth profile.values (Atom.bad 2 8 42) = false :=
    forceHead (sat_bad_pool profile.values 2 8 42) (fun tail => stripKnown (tail) u1060)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 42 58 (by decide)) inv43) (fun tail => tail)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    forceHead (sat_bad_own profile.values 0 42 63) (fun tail => stripKnown (tail) inv43)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 91) u2474) (fun tail => stripKnown (stripKnown (tail) u1668) u1667)
  have u3133 : truth profile.values (Atom.bad 2 5 63) = true :=
    forceHead (stripKnown (stripKnown (step7981 profile) u2165) u2466) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 21 63) u2475) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 63) u3133) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u787 : truth profile.values (Atom.cut 1 21 34) = false :=
    forceHead (sat_cut_left profile.values 1 21 34) (fun tail => stripKnown (tail) u86)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_left profile.values 1 5 8) (fun tail => stripKnown (tail) u70)
  have u795 : truth profile.values (Atom.cut 1 5 50) = false :=
    forceHead (sat_cut_left profile.values 1 5 50) (fun tail => stripKnown (tail) u70)
  have u598 : truth profile.values (Atom.cut 1 4 17) = false :=
    forceHead (sat_cut_right profile.values 1 4 17) (fun tail => stripKnown (tail) u82)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_right profile.values 1 8 17) (fun tail => stripKnown (tail) u82)
  have u791 : truth profile.values (Atom.cut 1 17 38) = false :=
    forceHead (sat_cut_left profile.values 1 17 38) (fun tail => stripKnown (tail) u82)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_left profile.values 1 20 34) (fun tail => stripKnown (tail) u85)
  have u788 : truth profile.values (Atom.cut 1 20 35) = false :=
    forceHead (sat_cut_left profile.values 1 20 35) (fun tail => stripKnown (tail) u85)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_left profile.values 1 4 9) (fun tail => stripKnown (tail) u69)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_left profile.values 1 4 48) (fun tail => stripKnown (tail) u69)
  have u796 : truth profile.values (Atom.cut 1 4 51) = false :=
    forceHead (sat_cut_left profile.values 1 4 51) (fun tail => stripKnown (tail) u69)
  have u600 : truth profile.values (Atom.pool 1 21) = false :=
    forceHead (stripKnown (step7778 profile) u597) (fun tail => stripKnown (tail) u598)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (step7781 profile) (fun tail => stripKnown (stripKnown (tail) u615) u616)
  have u574 : truth profile.values (Atom.pool 1 13) = false :=
    forceHead (stripKnown (step7774 profile) u572) (fun tail => stripKnown (tail) u571)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u765) u766) u767)
  have u2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    forceHead (sat_bad_pool profile.values 1 0 21) (fun tail => stripKnown (tail) u600)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    forceHead (sat_bad_pool profile.values 1 0 13) (fun tail => stripKnown (tail) u574)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u1408 : truth profile.values (Atom.bad 1 36 52) = false :=
    forceHead (sat_bad_pool profile.values 1 36 52) (fun tail => stripKnown (tail) u768)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (step8648 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2142) u2474) u1652) u2949)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (step8637 profile) (fun tail => stripKnown (stripKnown (tail) u995) u999)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) u995) u999) u993) u997) (fun tail => tail)
  have u1717 : truth profile.values (Atom.bad 2 8 29) = false :=
    forceHead (sat_bad_pool profile.values 2 8 29) (fun tail => stripKnown (tail) u1000)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (step8649 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u3154) u1752) u3009) u2931)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (step7792 profile) (fun tail => stripKnown (stripKnown (tail) u699) u700)
  have u1716 : truth profile.values (Atom.bad 1 34 42) = false :=
    forceHead (sat_bad_pool profile.values 1 34 42) (fun tail => stripKnown (tail) u702)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (step8651 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv43) inv820) inv131) inv130)
  have u140 : truth profile.values (Atom.value 2 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 11 (by decide)) u138) (fun tail => tail)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 13 (by decide)) u138) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 25 (by decide)) u138) (fun tail => tail)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    forceHead (sat_bad_own profile.values 2 9 63) (fun tail => stripKnown (tail) u138)
  have u3211 : truth profile.values (Atom.bad 2 11 63) = false :=
    forceHead (sat_bad_own profile.values 2 11 63) (fun tail => stripKnown (tail) u140)
  have u3215 : truth profile.values (Atom.bad 2 11 47) = false :=
    forceHead (sat_bad_own profile.values 2 11 47) (fun tail => stripKnown (tail) u140)
  have u3216 : truth profile.values (Atom.bad 2 11 27) = false :=
    forceHead (sat_bad_own profile.values 2 11 27) (fun tail => stripKnown (tail) u140)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) u154)
  have u1780 : truth profile.values (Atom.bad 1 54 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 392) u3015) u3014) (fun tail => stripKnown (tail) u3065)
  have u1390 : truth profile.values (Atom.bad 1 52 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 395) u2854) u2853) (fun tail => stripKnown (tail) u3211)
  have u1407 : truth profile.values (Atom.bad 1 36 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 314) u2843) u2842) u1408) (fun tail => stripKnown (stripKnown (tail) u3216) u3215)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 74) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2097) u2096) u3165)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 401) u2961) u2960) (fun tail => stripKnown (tail) u3165)
  have u1766 : truth profile.values (Atom.bad 1 38 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 473) u3009) u3008) (fun tail => stripKnown (tail) u3075)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 218) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2283) u2282) u3075)
  have u119 : truth profile.values (Atom.value 1 54) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 54 63) u1780) (fun tail => tail)
  have u117 : truth profile.values (Atom.value 1 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 52 63) u1390) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 36 47) u1407) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 50 63) u2494) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 38 63) u1766) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 22 54 (by decide)) (fun tail => stripKnown (tail) u119)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 52 (by decide)) (fun tail => stripKnown (tail) u117)
  have u797 : truth profile.values (Atom.cut 1 3 52) = false :=
    forceHead (sat_cut_right profile.values 1 3 52) (fun tail => stripKnown (tail) u117)
  have u789 : truth profile.values (Atom.cut 1 19 36) = false :=
    forceHead (sat_cut_right profile.values 1 19 36) (fun tail => stripKnown (tail) u101)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u437 : truth profile.values (Atom.cut 0 5 50) = false :=
    forceHead (sat_cut_right profile.values 0 5 50) (fun tail => stripKnown (tail) u51)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (step7437 profile) u115) (fun tail => stripKnown (stripKnown (tail) u777) u778)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 38 (by decide)) (fun tail => stripKnown (tail) u103)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u433 : truth profile.values (Atom.cut 0 17 38) = false :=
    forceHead (sat_cut_right profile.values 0 17 38) (fun tail => stripKnown (tail) u39)
  have u786 : truth profile.values (Atom.cut 1 22 33) = false :=
    forceHead (sat_cut_left profile.values 1 22 33) (fun tail => stripKnown (tail) u87)
  have u793 : truth profile.values (Atom.cut 1 7 48) = false :=
    forceHead (sat_cut_right profile.values 1 7 48) (fun tail => stripKnown (tail) u113)
  have u435 : truth profile.values (Atom.cut 0 7 48) = false :=
    forceHead (sat_cut_right profile.values 0 7 48) (fun tail => stripKnown (tail) u49)
  have u790 : truth profile.values (Atom.cut 1 18 37) = false :=
    forceHead (sat_cut_left profile.values 1 18 37) (fun tail => stripKnown (tail) u83)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    forceHead (sat_bad_pool profile.values 1 0 54) (fun tail => stripKnown (tail) u784)
  have u794 : truth profile.values (Atom.cut 1 6 49) = false :=
    forceHead (sat_cut_left profile.values 1 6 49) (fun tail => stripKnown (tail) u71)
  have u431 : truth profile.values (Atom.cut 0 19 36) = false :=
    forceHead (sat_cut_right profile.values 0 19 36) (fun tail => stripKnown (tail) u37)
  have u800 : truth profile.values (Atom.pool 1 55) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7802 profile) u797) u790) u785) u789) u787) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u791) u788) u795) u793) u786) u796) u794) u792)
  have u2402 : truth profile.values (Atom.bad 0 54 63) = true :=
    forceHead (stripKnown (step7975 profile) u2305) (fun tail => stripKnown (tail) u3065)
  have u1715 : truth profile.values (Atom.bad 1 34 55) = false :=
    forceHead (sat_bad_pool profile.values 1 34 55) (fun tail => stripKnown (tail) u800)
  have u55 : truth profile.values (Atom.value 0 54) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 54 63) u2402) (fun tail => tail)
  have u1713 : truth profile.values (Atom.bad 0 21 55) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 300) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1714) u1715) u1716) u1717) u1718)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 22 54 (by decide)) (fun tail => stripKnown (tail) u55)
  have u53 : truth profile.values (Atom.value 0 52) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 52 54 (by decide)) (fun tail => stripKnown (tail) u55)
  have u441 : truth profile.values (Atom.cut 0 1 54) = false :=
    forceHead (sat_cut_right profile.values 0 1 54) (fun tail => stripKnown (tail) u55)
  have u442 : truth profile.values (Atom.pool 0 55) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 21 55) u1713) (fun tail => tail)
  have u428 : truth profile.values (Atom.cut 0 22 33) = false :=
    forceHead (sat_cut_left profile.values 0 22 33) (fun tail => stripKnown (tail) u23)
  have u439 : truth profile.values (Atom.cut 0 3 52) = false :=
    forceHead (sat_cut_right profile.values 0 3 52) (fun tail => stripKnown (tail) u53)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 55) u442) u427) u428) u429) u430) u431) u432) u433) u434) u435) u436) u437) u438) u439) u440) u441

theorem step8653 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 9), false), ((Atom.pool 1 58), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv138 : truth profile.values (Atom.value 2 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 9), false)) (List.Mem.head _) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8395 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (step8439 profile) (fun tail => tail)
  have u484 : truth profile.values (Atom.cut 0 8 52) = false :=
    forceHead (step8417 profile) (fun tail => tail)
  have u482 : truth profile.values (Atom.cut 0 16 44) = false :=
    forceHead (step8447 profile) (fun tail => tail)
  have u480 : truth profile.values (Atom.cut 0 24 36) = false :=
    forceHead (step8357 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (step8324 profile) (fun tail => tail)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (step8382 profile) (fun tail => tail)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (step8411 profile) (fun tail => tail)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (step8340 profile) (fun tail => tail)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (step8441 profile) (fun tail => tail)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (step8386 profile) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (step8377 profile) (fun tail => tail)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u338 : truth profile.values (Atom.cut 0 8 33) = false :=
    forceHead (step8406 profile) (fun tail => tail)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (step8408 profile) (fun tail => tail)
  have u350 : truth profile.values (Atom.cut 0 2 41) = false :=
    forceHead (step8381 profile) (fun tail => tail)
  have u346 : truth profile.values (Atom.cut 0 10 33) = false :=
    forceHead (step8323 profile) (fun tail => tail)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (step8555 profile) (fun tail => tail)
  have u2853 : truth profile.values (Atom.bad 0 0 11) = false :=
    forceHead (step8480 profile) (fun tail => tail)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (step8507 profile) (fun tail => tail)
  have u2950 : truth profile.values (Atom.bad 0 16 50) = false :=
    forceHead (step8505 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u3013 : truth profile.values (Atom.bad 0 0 22) = false :=
    forceHead (step8605 profile) (fun tail => tail)
  have u2847 : truth profile.values (Atom.bad 0 0 27) = false :=
    forceHead (step8620 profile) (fun tail => tail)
  have u2852 : truth profile.values (Atom.bad 0 0 20) = false :=
    forceHead (step8598 profile) (fun tail => tail)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (step8240 profile) (fun tail => tail)
  have u785 : truth profile.values (Atom.cut 1 23 32) = false :=
    forceHead (step8241 profile) (fun tail => tail)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (step8232 profile) (fun tail => tail)
  have u861 : truth profile.values (Atom.cut 1 30 32) = false :=
    forceHead (step8248 profile) (fun tail => tail)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (step8246 profile) (fun tail => tail)
  have u2836 : truth profile.values (Atom.bad 0 8 11) = false :=
    forceHead (step8479 profile) (fun tail => tail)
  have u2944 : truth profile.values (Atom.bad 0 8 58) = false :=
    forceHead (step8518 profile) (fun tail => tail)
  have u2990 : truth profile.values (Atom.bad 0 8 25) = false :=
    forceHead (step8573 profile) (fun tail => tail)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (step8118 profile) (fun tail => tail)
  have u514 : truth profile.values (Atom.cut 0 8 54) = false :=
    forceHead (step8419 profile) (fun tail => tail)
  have u513 : truth profile.values (Atom.cut 0 10 52) = false :=
    forceHead (step8328 profile) (fun tail => tail)
  have u506 : truth profile.values (Atom.cut 0 24 38) = false :=
    forceHead (step8359 profile) (fun tail => tail)
  have u505 : truth profile.values (Atom.cut 0 26 36) = false :=
    forceHead (step8311 profile) (fun tail => tail)
  have u510 : truth profile.values (Atom.cut 0 16 46) = false :=
    forceHead (step8449 profile) (fun tail => tail)
  have u509 : truth profile.values (Atom.cut 0 18 44) = false :=
    forceHead (step8344 profile) (fun tail => tail)
  have u517 : truth profile.values (Atom.cut 0 2 60) = false :=
    forceHead (step8390 profile) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (step8646 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u347 : truth profile.values (Atom.cut 0 9 34) = false :=
    forceHead (sat_cut_right profile.values 0 9 34) (fun tail => stripKnown (tail) u35)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) u33)
  have u43 : truth profile.values (Atom.value 0 42) = false :=
    forceHead (step8652 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u351 : truth profile.values (Atom.cut 0 1 42) = false :=
    forceHead (sat_cut_right profile.values 0 1 42) (fun tail => stripKnown (tail) u43)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 42 (by decide)) (fun tail => stripKnown (tail) u43)
  have u349 : truth profile.values (Atom.cut 0 3 40) = false :=
    forceHead (sat_cut_right profile.values 0 3 40) (fun tail => stripKnown (tail) u41)
  have u352 : truth profile.values (Atom.pool 0 43) = false :=
    forceHead (sat_pool profile.values 0 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u345) u346) u347) u348) u349) u350) u351)
  have u2851 : truth profile.values (Atom.bad 0 0 43) = false :=
    forceHead (sat_bad_pool profile.values 0 0 43) (fun tail => stripKnown (tail) u352)
  have u337 : truth profile.values (Atom.cut 0 9 32) = false :=
    forceHead (sat_cut_right profile.values 0 9 32) (fun tail => stripKnown (tail) u33)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_right profile.values 0 1 40) (fun tail => stripKnown (tail) u41)
  have u340 : truth profile.values (Atom.pool 0 41) = false :=
    forceHead (sat_pool profile.values 0 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u337) u338) u339)
  have u3012 : truth profile.values (Atom.bad 0 0 41) = false :=
    forceHead (sat_bad_pool profile.values 0 0 41) (fun tail => stripKnown (tail) u340)
  have u2992 : truth profile.values (Atom.bad 0 40 41) = false :=
    forceHead (sat_bad_pool profile.values 0 40 41) (fun tail => stripKnown (tail) u340)
  have u507 : truth profile.values (Atom.cut 0 22 40) = false :=
    forceHead (sat_cut_right profile.values 0 22 40) (fun tail => stripKnown (tail) u41)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_right profile.values 0 1 34) (fun tail => stripKnown (tail) u35)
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
  have u1652 : truth profile.values (Atom.bad 1 34 50) = false :=
    forceHead (sat_bad_pool profile.values 1 34 50) (fun tail => stripKnown (tail) u756)
  have u868 : truth profile.values (Atom.cut 1 16 46) = false :=
    forceHead (sat_cut_left profile.values 1 16 46) (fun tail => stripKnown (tail) u81)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u792 : truth profile.values (Atom.cut 1 16 39) = false :=
    forceHead (sat_cut_left profile.values 1 16 39) (fun tail => stripKnown (tail) u81)
  have u605 : truth profile.values (Atom.cut 1 7 16) = false :=
    forceHead (sat_cut_right profile.values 1 7 16) (fun tail => stripKnown (tail) u81)
  have u1734 : truth profile.values (Atom.bad 1 50 58) = false :=
    forceHead (sat_bad_pool profile.values 1 50 58) (fun tail => stripKnown (tail) inv820)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) u7)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) u33)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    forceHead (sat_bad_pool profile.values 0 0 54) (fun tail => stripKnown (tail) u426)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) u7)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) u33)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u2991 : truth profile.values (Atom.bad 0 8 46) = false :=
    forceHead (sat_bad_pool profile.values 0 8 46) (fun tail => stripKnown (tail) u372)
  have u503 : truth profile.values (Atom.cut 0 30 32) = false :=
    forceHead (sat_cut_right profile.values 0 30 32) (fun tail => stripKnown (tail) u33)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u515 : truth profile.values (Atom.cut 0 6 56) = false :=
    forceHead (sat_cut_left profile.values 0 6 56) (fun tail => stripKnown (tail) u7)
  have u317 : truth profile.values (Atom.cut 0 4 32) = false :=
    forceHead (sat_cut_left profile.values 0 4 32) (fun tail => stripKnown (tail) u5)
  have u318 : truth profile.values (Atom.pool 0 36) = false :=
    forceHead (sat_pool profile.values 0 36) (fun tail => stripKnown (tail) u317)
  have u2848 : truth profile.values (Atom.bad 0 0 36) = false :=
    forceHead (sat_bad_pool profile.values 0 0 36) (fun tail => stripKnown (tail) u318)
  have u479 : truth profile.values (Atom.cut 0 28 32) = false :=
    forceHead (sat_cut_left profile.values 0 28 32) (fun tail => stripKnown (tail) u29)
  have u483 : truth profile.values (Atom.cut 0 12 48) = false :=
    forceHead (sat_cut_left profile.values 0 12 48) (fun tail => stripKnown (tail) u13)
  have u485 : truth profile.values (Atom.cut 0 4 56) = false :=
    forceHead (sat_cut_left profile.values 0 4 56) (fun tail => stripKnown (tail) u5)
  have u481 : truth profile.values (Atom.cut 0 20 40) = false :=
    forceHead (sat_cut_left profile.values 0 20 40) (fun tail => stripKnown (tail) u21)
  have u486 : truth profile.values (Atom.pool 0 60) = false :=
    forceHead (sat_pool profile.values 0 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u479) u480) u481) u482) u483) u484) u485)
  have u2837 : truth profile.values (Atom.bad 0 8 60) = false :=
    forceHead (sat_bad_pool profile.values 0 8 60) (fun tail => stripKnown (tail) u486)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_left profile.values 0 20 32) (fun tail => stripKnown (tail) u21)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u2854 : truth profile.values (Atom.bad 0 0 52) = false :=
    forceHead (sat_bad_pool profile.values 0 0 52) (fun tail => stripKnown (tail) u410)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2949 : truth profile.values (Atom.bad 0 16 29) = false :=
    forceHead (sat_bad_pool profile.values 0 16 29) (fun tail => stripKnown (tail) u284)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_right profile.values 0 1 12) (fun tail => stripKnown (tail) u13)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u2943 : truth profile.values (Atom.bad 0 8 13) = false :=
    forceHead (sat_bad_pool profile.values 0 8 13) (fun tail => stripKnown (tail) u216)
  have u516 : truth profile.values (Atom.cut 0 4 58) = false :=
    forceHead (sat_cut_left profile.values 0 4 58) (fun tail => stripKnown (tail) u5)
  have u508 : truth profile.values (Atom.cut 0 20 42) = false :=
    forceHead (sat_cut_left profile.values 0 20 42) (fun tail => stripKnown (tail) u21)
  have u512 : truth profile.values (Atom.cut 0 12 50) = false :=
    forceHead (sat_cut_left profile.values 0 12 50) (fun tail => stripKnown (tail) u13)
  have u504 : truth profile.values (Atom.cut 0 28 34) = false :=
    forceHead (sat_cut_left profile.values 0 28 34) (fun tail => stripKnown (tail) u29)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) inv131)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) inv130)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (stripKnown (step7810 profile) u925) (fun tail => stripKnown (tail) u924)
  have u3194 : truth profile.values (Atom.bad 2 3 11) = false :=
    forceHead (sat_bad_pool profile.values 2 3 11) (fun tail => stripKnown (tail) u926)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) inv131)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) inv130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u3050 : truth profile.values (Atom.bad 2 1 41) = false :=
    forceHead (sat_bad_pool profile.values 2 1 41) (fun tail => stripKnown (tail) u1056)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u3060 : truth profile.values (Atom.bad 2 17 25) = false :=
    forceHead (sat_bad_pool profile.values 2 17 25) (fun tail => stripKnown (tail) u976)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) inv130)
  have u140 : truth profile.values (Atom.value 2 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 11 (by decide)) inv138) (fun tail => tail)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 13 (by decide)) inv138) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 25 (by decide)) inv138) (fun tail => tail)
  have u170 : truth profile.values (Atom.value 2 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 41 (by decide)) inv138) (fun tail => tail)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    forceHead (sat_bad_own profile.values 2 9 63) (fun tail => stripKnown (tail) inv138)
  have u156 : truth profile.values (Atom.value 2 27) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 11 27 (by decide)) u140) (fun tail => tail)
  have u172 : truth profile.values (Atom.value 2 43) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 11 43 (by decide)) u140) (fun tail => tail)
  have u3211 : truth profile.values (Atom.bad 2 11 63) = false :=
    forceHead (sat_bad_own profile.values 2 11 63) (fun tail => stripKnown (tail) u140)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u3169 : truth profile.values (Atom.bad 2 13 47) = false :=
    forceHead (sat_bad_own profile.values 2 13 47) (fun tail => stripKnown (tail) u142)
  have u3170 : truth profile.values (Atom.bad 2 13 29) = false :=
    forceHead (sat_bad_own profile.values 2 13 29) (fun tail => stripKnown (tail) u142)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) u154)
  have u3068 : truth profile.values (Atom.bad 2 41 63) = false :=
    forceHead (sat_bad_own profile.values 2 41 63) (fun tail => stripKnown (tail) u170)
  have u1780 : truth profile.values (Atom.bad 1 54 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 392) u3015) u3014) (fun tail => stripKnown (tail) u3065)
  have u3221 : truth profile.values (Atom.bad 2 27 63) = false :=
    forceHead (sat_bad_own profile.values 2 27 63) (fun tail => stripKnown (tail) u156)
  have u3214 : truth profile.values (Atom.bad 2 43 63) = false :=
    forceHead (sat_bad_own profile.values 2 43 63) (fun tail => stripKnown (tail) u172)
  have u1390 : truth profile.values (Atom.bad 1 52 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 395) u2854) u2853) (fun tail => stripKnown (tail) u3211)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 401) u2961) u2960) (fun tail => stripKnown (tail) u3165)
  have u1651 : truth profile.values (Atom.bad 1 34 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 320) u2950) u2949) u1652) (fun tail => stripKnown (stripKnown (tail) u3170) u3169)
  have u1766 : truth profile.values (Atom.bad 1 38 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 473) u3009) u3008) (fun tail => stripKnown (tail) u3075)
  have u1776 : truth profile.values (Atom.bad 1 22 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 635) u3013) u3012) (fun tail => stripKnown (tail) u3068)
  have u119 : truth profile.values (Atom.value 1 54) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 54 63) u1780) (fun tail => tail)
  have u1376 : truth profile.values (Atom.bad 1 36 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 476) u2848) u2847) (fun tail => stripKnown (tail) u3221)
  have u1386 : truth profile.values (Atom.bad 1 20 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 638) u2852) u2851) (fun tail => stripKnown (tail) u3214)
  have u117 : truth profile.values (Atom.value 1 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 52 63) u1390) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 47) u1651) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 38 63) u1766) (fun tail => tail)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 22 63) u1776) (fun tail => tail)
  have u872 : truth profile.values (Atom.cut 1 8 54) = false :=
    forceHead (sat_cut_right profile.values 1 8 54) (fun tail => stripKnown (tail) u119)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 36 63) u1376) (fun tail => tail)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 20 63) u1386) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 52 (by decide)) (fun tail => stripKnown (tail) u117)
  have u797 : truth profile.values (Atom.cut 1 3 52) = false :=
    forceHead (sat_cut_right profile.values 1 3 52) (fun tail => stripKnown (tail) u117)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_right profile.values 1 8 52) (fun tail => stripKnown (tail) u117)
  have u871 : truth profile.values (Atom.cut 1 10 52) = false :=
    forceHead (sat_cut_right profile.values 1 10 52) (fun tail => stripKnown (tail) u117)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u795 : truth profile.values (Atom.cut 1 5 50) = false :=
    forceHead (sat_cut_right profile.values 1 5 50) (fun tail => stripKnown (tail) u115)
  have u870 : truth profile.values (Atom.cut 1 12 50) = false :=
    forceHead (sat_cut_right profile.values 1 12 50) (fun tail => stripKnown (tail) u115)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_right profile.values 1 12 34) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u787 : truth profile.values (Atom.cut 1 21 34) = false :=
    forceHead (sat_cut_right profile.values 1 21 34) (fun tail => stripKnown (tail) u99)
  have u862 : truth profile.values (Atom.cut 1 28 34) = false :=
    forceHead (sat_cut_right profile.values 1 28 34) (fun tail => stripKnown (tail) u99)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 38 (by decide)) (fun tail => stripKnown (tail) u103)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_right profile.values 1 8 38) (fun tail => stripKnown (tail) u103)
  have u791 : truth profile.values (Atom.cut 1 17 38) = false :=
    forceHead (sat_cut_right profile.values 1 17 38) (fun tail => stripKnown (tail) u103)
  have u864 : truth profile.values (Atom.cut 1 24 38) = false :=
    forceHead (sat_cut_right profile.values 1 24 38) (fun tail => stripKnown (tail) u103)
  have u786 : truth profile.values (Atom.cut 1 22 33) = false :=
    forceHead (sat_cut_left profile.values 1 22 33) (fun tail => stripKnown (tail) u87)
  have u865 : truth profile.values (Atom.cut 1 22 40) = false :=
    forceHead (sat_cut_left profile.values 1 22 40) (fun tail => stripKnown (tail) u87)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 36 (by decide)) (fun tail => stripKnown (tail) u101)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_right profile.values 1 10 36) (fun tail => stripKnown (tail) u101)
  have u789 : truth profile.values (Atom.cut 1 19 36) = false :=
    forceHead (sat_cut_right profile.values 1 19 36) (fun tail => stripKnown (tail) u101)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_right profile.values 1 24 36) (fun tail => stripKnown (tail) u101)
  have u863 : truth profile.values (Atom.cut 1 26 36) = false :=
    forceHead (sat_cut_right profile.values 1 26 36) (fun tail => stripKnown (tail) u101)
  have u609 : truth profile.values (Atom.cut 1 3 20) = false :=
    forceHead (sat_cut_right profile.values 1 3 20) (fun tail => stripKnown (tail) u85)
  have u788 : truth profile.values (Atom.cut 1 20 35) = false :=
    forceHead (sat_cut_left profile.values 1 20 35) (fun tail => stripKnown (tail) u85)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_left profile.values 1 20 40) (fun tail => stripKnown (tail) u85)
  have u866 : truth profile.values (Atom.cut 1 20 42) = false :=
    forceHead (sat_cut_left profile.values 1 20 42) (fun tail => stripKnown (tail) u85)
  have u793 : truth profile.values (Atom.cut 1 7 48) = false :=
    forceHead (sat_cut_right profile.values 1 7 48) (fun tail => stripKnown (tail) u113)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_right profile.values 1 12 48) (fun tail => stripKnown (tail) u113)
  have u869 : truth profile.values (Atom.cut 1 14 48) = false :=
    forceHead (sat_cut_right profile.values 1 14 48) (fun tail => stripKnown (tail) u113)
  have u607 : truth profile.values (Atom.cut 1 5 18) = false :=
    forceHead (sat_cut_right profile.values 1 5 18) (fun tail => stripKnown (tail) u83)
  have u790 : truth profile.values (Atom.cut 1 18 37) = false :=
    forceHead (sat_cut_left profile.values 1 18 37) (fun tail => stripKnown (tail) u83)
  have u867 : truth profile.values (Atom.cut 1 18 44) = false :=
    forceHead (sat_cut_left profile.values 1 18 44) (fun tail => stripKnown (tail) u83)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (step7437 profile) u115) (fun tail => stripKnown (stripKnown (tail) u777) u778)
  have u606 : truth profile.values (Atom.cut 1 6 17) = false :=
    forceHead (sat_cut_left profile.values 1 6 17) (fun tail => stripKnown (tail) u71)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  have u794 : truth profile.values (Atom.cut 1 6 49) = false :=
    forceHead (sat_cut_left profile.values 1 6 49) (fun tail => stripKnown (tail) u71)
  have u873 : truth profile.values (Atom.cut 1 6 56) = false :=
    forceHead (sat_cut_left profile.values 1 6 56) (fun tail => stripKnown (tail) u71)
  have u608 : truth profile.values (Atom.cut 1 4 19) = false :=
    forceHead (sat_cut_left profile.values 1 4 19) (fun tail => stripKnown (tail) u69)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u796 : truth profile.values (Atom.cut 1 4 51) = false :=
    forceHead (sat_cut_left profile.values 1 4 51) (fun tail => stripKnown (tail) u69)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) u69)
  have u874 : truth profile.values (Atom.cut 1 4 58) = false :=
    forceHead (sat_cut_left profile.values 1 4 58) (fun tail => stripKnown (tail) u69)
  have u612 : truth profile.values (Atom.pool 1 23) = false :=
    forceHead (step7780 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u609) u607) u608) u605) u606)
  have u800 : truth profile.values (Atom.pool 1 55) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7802 profile) u797) u790) u785) u789) u787) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u791) u788) u795) u793) u786) u796) u794) u792)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    forceHead (sat_bad_pool profile.values 1 0 54) (fun tail => stripKnown (tail) u784)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (stripKnown (step7795 profile) u727) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u728) u724) u723) u726) u725)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7807 profile) u873) u867) u865) u862) u866) u864) u868) u863) u861) u874) u869) u870) u871) u872) (fun tail => tail)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u1884 : truth profile.values (Atom.bad 1 22 23) = false :=
    forceHead (sat_bad_pool profile.values 1 22 23) (fun tail => stripKnown (tail) u612)
  have u1489 : truth profile.values (Atom.bad 1 52 55) = false :=
    forceHead (sat_bad_pool profile.values 1 52 55) (fun tail => stripKnown (tail) u800)
  have u1733 : truth profile.values (Atom.bad 1 50 55) = false :=
    forceHead (sat_bad_pool profile.values 1 50 55) (fun tail => stripKnown (tail) u800)
  have u1860 : truth profile.values (Atom.bad 1 38 55) = false :=
    forceHead (sat_bad_pool profile.values 1 38 55) (fun tail => stripKnown (tail) u800)
  have u2402 : truth profile.values (Atom.bad 0 54 63) = true :=
    forceHead (stripKnown (step7975 profile) u2305) (fun tail => stripKnown (tail) u3065)
  have u1861 : truth profile.values (Atom.bad 1 38 46) = false :=
    forceHead (sat_bad_pool profile.values 1 38 46) (fun tail => stripKnown (tail) u730)
  have u1885 : truth profile.values (Atom.bad 1 22 62) = false :=
    forceHead (sat_bad_pool profile.values 1 22 62) (fun tail => stripKnown (tail) u876)
  have u1490 : truth profile.values (Atom.bad 1 52 60) = false :=
    forceHead (sat_bad_pool profile.values 1 52 60) (fun tail => stripKnown (tail) u844)
  have u3193 : truth profile.values (Atom.bad 2 3 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 341) u2837) u2836) u1490) u1489) u3194) (fun tail => tail)
  have u3147 : truth profile.values (Atom.bad 2 5 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7995 profile) u2944) u2943) u1734) u1733) (fun tail => tail)
  have u3059 : truth profile.values (Atom.bad 2 17 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 419) u2991) u2990) u1861) u1860) u3060) (fun tail => tail)
  have u55 : truth profile.values (Atom.value 0 54) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 54 63) u2402) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 3 55) u3193) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 55) u3147) (fun tail => tail)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 17 55) u3059) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 50 54 (by decide)) (fun tail => stripKnown (tail) u55)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_right profile.values 2 6 17) (fun tail => stripKnown (tail) u146)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7814 profile) u965) u964) u969) u968) u963) u967) (fun tail => tail)
  have u511 : truth profile.values (Atom.cut 0 14 48) = false :=
    forceHead (sat_cut_right profile.values 0 14 48) (fun tail => stripKnown (tail) u49)
  have u3049 : truth profile.values (Atom.bad 2 1 23) = false :=
    forceHead (sat_bad_pool profile.values 2 1 23) (fun tail => stripKnown (tail) u970)
  have u518 : truth profile.values (Atom.pool 0 62) = false :=
    forceHead (sat_pool profile.values 0 62) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u503) u504) u505) u506) u507) u508) u509) u510) u511) u512) u513) u514) u515) u516) u517)
  have u2993 : truth profile.values (Atom.bad 0 40 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 95) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2992) u1885) u1884) u3050) u3049)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 40 62) u2993) u518

theorem step8654 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 25), false), ((Atom.bad 2 5 29), true), ((Atom.cut 1 16 41), true), ((Atom.cut 1 16 38), true), ((Atom.bad 1 34 58), true), ((Atom.bad 0 0 54), true), ((Atom.bad 0 0 46), true), ((Atom.bad 0 0 38), true), ((Atom.bad 0 6 38), true), ((Atom.cut 0 6 25), true), ((Atom.bad 0 0 36), true), ((Atom.bad 0 0 29), true), ((Atom.bad 0 24 29), true), ((Atom.cut 0 4 27), true), ((Atom.cut 0 11 20), true), ((Atom.cut 0 12 19), true), ((Atom.cut 0 3 28), true)] := by
  classical
  by_contra hfalse
  have inv154 : truth profile.values (Atom.value 2 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 25), false)) (List.Mem.head _) h)
  have inv3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 29), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv808 : truth profile.values (Atom.cut 1 16 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv780 : truth profile.values (Atom.cut 1 16 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3027 : truth profile.values (Atom.bad 0 0 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2415 : truth profile.values (Atom.bad 0 6 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 6 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv302 : truth profile.values (Atom.cut 0 6 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv2848 : truth profile.values (Atom.bad 0 0 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv2954 : truth profile.values (Atom.bad 0 0 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 24 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv304 : truth profile.values (Atom.cut 0 4 27) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 27), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv297 : truth profile.values (Atom.cut 0 11 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 11 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv296 : truth profile.values (Atom.cut 0 12 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 12 19), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv305 : truth profile.values (Atom.cut 0 3 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have u2847 : truth profile.values (Atom.bad 0 0 27) = false :=
    forceHead (step8620 profile) (fun tail => tail)
  have u2955 : truth profile.values (Atom.bad 0 0 34) = false :=
    forceHead (step8552 profile) (fun tail => tail)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (step8240 profile) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (step8232 profile) (fun tail => tail)
  have u2932 : truth profile.values (Atom.bad 0 24 58) = false :=
    forceHead (step8516 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u3026 : truth profile.values (Atom.bad 0 0 17) = false :=
    forceHead (step8588 profile) (fun tail => tail)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (step8555 profile) (fun tail => tail)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (step8352 profile) (fun tail => tail)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (step8375 profile) (fun tail => tail)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (step8321 profile) (fun tail => tail)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (step8337 profile) (fun tail => tail)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (step8308 profile) (fun tail => tail)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (step8404 profile) (fun tail => tail)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (step8434 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u156 : truth profile.values (Atom.value 2 27) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 25 27 (by decide)) inv154) (fun tail => tail)
  have u158 : truth profile.values (Atom.value 2 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 25 29 (by decide)) inv154) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) inv154)
  have u3076 : truth profile.values (Atom.bad 2 25 31) = false :=
    forceHead (sat_bad_own profile.values 2 25 31) (fun tail => stripKnown (tail) inv154)
  have u3077 : truth profile.values (Atom.bad 2 25 57) = false :=
    forceHead (sat_bad_own profile.values 2 25 57) (fun tail => stripKnown (tail) inv154)
  have u3221 : truth profile.values (Atom.bad 2 27 63) = false :=
    forceHead (sat_bad_own profile.values 2 27 63) (fun tail => stripKnown (tail) u156)
  have u3175 : truth profile.values (Atom.bad 2 29 63) = false :=
    forceHead (sat_bad_own profile.values 2 29 63) (fun tail => stripKnown (tail) u158)
  have u1766 : truth profile.values (Atom.bad 1 38 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 473) inv3009) u3008) (fun tail => stripKnown (tail) u3075)
  have u1376 : truth profile.values (Atom.bad 1 36 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 476) inv2848) u2847) (fun tail => stripKnown (tail) u3221)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 482) u2955) inv2954) (fun tail => stripKnown (tail) u3175)
  have u103 : truth profile.values (Atom.value 1 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 38 63) u1766) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 36 63) u1376) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 38 (by decide)) (fun tail => stripKnown (tail) u103)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_right profile.values 1 8 38) (fun tail => stripKnown (tail) u103)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 36 (by decide)) (fun tail => stripKnown (tail) u101)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_right profile.values 1 10 36) (fun tail => stripKnown (tail) u101)
  have u779 : truth profile.values (Atom.cut 1 18 36) = false :=
    forceHead (sat_cut_right profile.values 1 18 36) (fun tail => stripKnown (tail) u101)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) u99)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_right profile.values 1 12 34) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_left profile.values 1 6 33) (fun tail => stripKnown (tail) u71)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  have u781 : truth profile.values (Atom.cut 1 6 48) = false :=
    forceHead (sat_cut_left profile.values 1 6 48) (fun tail => stripKnown (tail) u71)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u782 : truth profile.values (Atom.cut 1 4 50) = false :=
    forceHead (sat_cut_left profile.values 1 4 50) (fun tail => stripKnown (tail) u69)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7801 profile) u779) u781) u782) u778) u777) (fun tail => stripKnown (tail) inv780)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (stripKnown (step7795 profile) u727) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u728) u724) u723) u726) u725)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    forceHead (sat_bad_pool profile.values 1 0 54) (fun tail => stripKnown (tail) u784)
  have u2279 : truth profile.values (Atom.bad 1 32 38) = false :=
    forceHead (sat_bad_pool profile.values 1 32 38) (fun tail => stripKnown (tail) u684)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (sat_bad_pool profile.values 1 34 39) (fun tail => stripKnown (tail) u692)
  have u2351 : truth profile.values (Atom.bad 1 0 46) = false :=
    forceHead (sat_bad_pool profile.values 1 0 46) (fun tail => stripKnown (tail) u730)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 266) u2932) inv2931) inv1752) u1751) inv3154) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 5 39) u3153) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step8014 profile) (fun tail => stripKnown (tail) u1050)
  have u175 : truth profile.values (Atom.value 2 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 46 (by decide)) u167) (fun tail => tail)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 54 (by decide)) u167) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u2352 : truth profile.values (Atom.bad 2 46 63) = false :=
    forceHead (sat_bad_own profile.values 2 46 63) (fun tail => stripKnown (tail) u175)
  have u2306 : truth profile.values (Atom.bad 2 54 63) = false :=
    forceHead (sat_bad_own profile.values 2 54 63) (fun tail => stripKnown (tail) u183)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) inv3009) (fun tail => stripKnown (tail) u2284)
  have u2383 : truth profile.values (Atom.bad 1 17 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 646) u3026) inv3027) (fun tail => stripKnown (tail) u2352)
  have u1811 : truth profile.values (Atom.bad 0 17 63) = true :=
    forceHead (stripKnown (stripKnown (step7907 profile) u2352) u2351) (fun tail => tail)
  have u2403 : truth profile.values (Atom.bad 1 9 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 700) u3014) inv3015) (fun tail => stripKnown (tail) u2306)
  have u1779 : truth profile.values (Atom.bad 0 9 63) = true :=
    forceHead (stripKnown (step7903 profile) u2305) (fun tail => stripKnown (tail) u2306)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 25 63) u2411) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 17 63) u2383) (fun tail => tail)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 17 63) u1811) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 9 63) u2403) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 9 63) u1779) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_left profile.values 1 17 40) (fun tail => stripKnown (tail) u82)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 17 (by decide)) (fun tail => stripKnown (tail) u18)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_right profile.values 0 14 17) (fun tail => stripKnown (tail) u18)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_left profile.values 1 9 48) (fun tail => stripKnown (tail) u74)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_left profile.values 1 24 33) (fun tail => stripKnown (tail) u89)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u308 : truth profile.values (Atom.pool 0 31) = false :=
    forceHead (sat_pool profile.values 0 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u293) u294) u295) inv296) inv297) u298) u299) u300) u301) inv302) u303) inv304) inv305) u306) u307)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) inv808) u809) u810) u805)
  have u2414 : truth profile.values (Atom.bad 0 6 31) = false :=
    forceHead (sat_bad_pool profile.values 0 6 31) (fun tail => stripKnown (tail) u308)
  have u2278 : truth profile.values (Atom.bad 1 32 57) = false :=
    forceHead (sat_bad_pool profile.values 1 32 57) (fun tail => stripKnown (tail) u812)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 461) inv2415) u2414) u2279) u2278) u3076) u3077

theorem step8655 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 38), true), ((Atom.bad 2 9 57), true), ((Atom.bad 2 5 29), true), ((Atom.cut 2 6 9), true), ((Atom.cut 1 16 41), true), ((Atom.cut 1 16 38), true), ((Atom.bad 1 34 58), true), ((Atom.bad 0 0 54), true), ((Atom.bad 0 6 54), true), ((Atom.bad 0 0 46), true), ((Atom.bad 0 0 38), true), ((Atom.cut 0 6 9), true), ((Atom.bad 0 24 29), true), ((Atom.cut 0 4 11), true), ((Atom.cut 0 3 12), true), ((Atom.cut 2 2 13), true), ((Atom.cut 2 1 14), true)] := by
  classical
  by_contra hfalse
  have inv103 : truth profile.values (Atom.value 1 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 38), true)) (List.Mem.head _) h)
  have inv3072 : truth profile.values (Atom.bad 2 9 57) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 9 57), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv938 : truth profile.values (Atom.cut 2 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv808 : truth profile.values (Atom.cut 1 16 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv780 : truth profile.values (Atom.cut 1 16 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2427 : truth profile.values (Atom.bad 0 6 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 6 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv3027 : truth profile.values (Atom.bad 0 0 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv222 : truth profile.values (Atom.cut 0 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 24 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv224 : truth profile.values (Atom.cut 0 4 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 11), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv225 : truth profile.values (Atom.cut 0 3 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 12), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv942 : truth profile.values (Atom.cut 2 2 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv943 : truth profile.values (Atom.cut 2 1 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (step8232 profile) (fun tail => tail)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (step8240 profile) (fun tail => tail)
  have u2932 : truth profile.values (Atom.bad 0 24 58) = false :=
    forceHead (step8516 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u3026 : truth profile.values (Atom.bad 0 0 17) = false :=
    forceHead (step8588 profile) (fun tail => tail)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (step8555 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (step8397 profile) (fun tail => tail)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (step8368 profile) (fun tail => tail)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (step8317 profile) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 38 (by decide)) (fun tail => stripKnown (tail) inv103)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 38 (by decide)) (fun tail => stripKnown (tail) inv103)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 38 (by decide)) (fun tail => stripKnown (tail) inv103)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_right profile.values 1 8 38) (fun tail => stripKnown (tail) inv103)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_left profile.values 1 6 33) (fun tail => stripKnown (tail) u71)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  have u781 : truth profile.values (Atom.cut 1 6 48) = false :=
    forceHead (sat_cut_left profile.values 1 6 48) (fun tail => stripKnown (tail) u71)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_right profile.values 1 12 34) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_right profile.values 1 10 36) (fun tail => stripKnown (tail) u101)
  have u779 : truth profile.values (Atom.cut 1 18 36) = false :=
    forceHead (sat_cut_right profile.values 1 18 36) (fun tail => stripKnown (tail) u101)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u782 : truth profile.values (Atom.cut 1 4 50) = false :=
    forceHead (sat_cut_left profile.values 1 4 50) (fun tail => stripKnown (tail) u69)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (stripKnown (step7795 profile) u727) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u728) u724) u723) u726) u725)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7801 profile) u779) u781) u782) u778) u777) (fun tail => stripKnown (tail) inv780)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (sat_bad_pool profile.values 1 34 39) (fun tail => stripKnown (tail) u692)
  have u2351 : truth profile.values (Atom.bad 1 0 46) = false :=
    forceHead (sat_bad_pool profile.values 1 0 46) (fun tail => stripKnown (tail) u730)
  have u2290 : truth profile.values (Atom.bad 1 48 54) = false :=
    forceHead (sat_bad_pool profile.values 1 48 54) (fun tail => stripKnown (tail) u784)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 266) u2932) inv2931) inv1752) u1751) inv3154) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 39) u3153) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 5 39) u3153) (fun tail => tail)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_left profile.values 2 5 10) (fun tail => stripKnown (tail) u134)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step8014 profile) (fun tail => stripKnown (tail) u1050)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7811 profile) u939) inv938) inv943) inv942) (fun tail => tail)
  have u175 : truth profile.values (Atom.value 2 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 46 (by decide)) u167) (fun tail => tail)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 54 (by decide)) u167) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u3071 : truth profile.values (Atom.bad 2 9 15) = false :=
    forceHead (sat_bad_pool profile.values 2 9 15) (fun tail => stripKnown (tail) u944)
  have u2352 : truth profile.values (Atom.bad 2 46 63) = false :=
    forceHead (sat_bad_own profile.values 2 46 63) (fun tail => stripKnown (tail) u175)
  have u2306 : truth profile.values (Atom.bad 2 54 63) = false :=
    forceHead (sat_bad_own profile.values 2 54 63) (fun tail => stripKnown (tail) u183)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) inv3009) (fun tail => stripKnown (tail) u2284)
  have u2383 : truth profile.values (Atom.bad 1 17 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 646) u3026) inv3027) (fun tail => stripKnown (tail) u2352)
  have u1811 : truth profile.values (Atom.bad 0 17 63) = true :=
    forceHead (stripKnown (stripKnown (step7907 profile) u2352) u2351) (fun tail => tail)
  have u2403 : truth profile.values (Atom.bad 1 9 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 700) u3014) inv3015) (fun tail => stripKnown (tail) u2306)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 25 63) u2411) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 17 63) u2383) (fun tail => tail)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 17 63) u1811) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 9 63) u2403) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_left profile.values 1 17 40) (fun tail => stripKnown (tail) u82)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 17 (by decide)) (fun tail => stripKnown (tail) u18)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_left profile.values 1 9 48) (fun tail => stripKnown (tail) u74)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_left profile.values 1 24 33) (fun tail => stripKnown (tail) u89)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) inv808) u809) u810) u805)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) inv222) u223) inv224) inv225) u226) u227)
  have u2289 : truth profile.values (Atom.bad 1 48 57) = false :=
    forceHead (sat_bad_pool profile.values 1 48 57) (fun tail => stripKnown (tail) u812)
  have u2426 : truth profile.values (Atom.bad 0 6 15) = false :=
    forceHead (sat_bad_pool profile.values 0 6 15) (fun tail => stripKnown (tail) u228)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 380) inv2427) u2426) u2290) u2289) u3071) inv3072

theorem step8656 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 38), false), ((Atom.pool 1 27), false), ((Atom.cut 1 9 18), true), ((Atom.cut 1 11 16), true), ((Atom.bad 0 0 54), true), ((Atom.bad 0 0 46), true), ((Atom.bad 0 0 38), true)] := by
  classical
  by_contra hfalse
  have inv167 : truth profile.values (Atom.value 2 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 38), false)) (List.Mem.head _) h)
  have inv630 : truth profile.values (Atom.pool 1 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 27), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv625 : truth profile.values (Atom.cut 1 9 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv623 : truth profile.values (Atom.cut 1 11 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 11 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv3027 : truth profile.values (Atom.bad 0 0 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u3026 : truth profile.values (Atom.bad 0 0 17) = false :=
    forceHead (step8588 profile) (fun tail => tail)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (step8555 profile) (fun tail => tail)
  have u175 : truth profile.values (Atom.value 2 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 46 (by decide)) inv167) (fun tail => tail)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 54 (by decide)) inv167) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) inv167)
  have u2352 : truth profile.values (Atom.bad 2 46 63) = false :=
    forceHead (sat_bad_own profile.values 2 46 63) (fun tail => stripKnown (tail) u175)
  have u2306 : truth profile.values (Atom.bad 2 54 63) = false :=
    forceHead (sat_bad_own profile.values 2 54 63) (fun tail => stripKnown (tail) u183)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) inv3009) (fun tail => stripKnown (tail) u2284)
  have u2383 : truth profile.values (Atom.bad 1 17 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 646) u3026) inv3027) (fun tail => stripKnown (tail) u2352)
  have u2403 : truth profile.values (Atom.bad 1 9 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 700) u3014) inv3015) (fun tail => stripKnown (tail) u2306)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 25 63) u2411) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 17 63) u2383) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 9 63) u2403) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 25 (by decide)) (fun tail => stripKnown (tail) u90)
  have u624 : truth profile.values (Atom.cut 1 10 17) = false :=
    forceHead (sat_cut_right profile.values 1 10 17) (fun tail => stripKnown (tail) u82)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_right profile.values 1 3 24) (fun tail => stripKnown (tail) u89)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7783 profile) inv630) u627) inv625) u624) u626) inv623

theorem step8657 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 34 39), false), ((Atom.cut 1 3 36), true), ((Atom.cut 1 6 33), true), ((Atom.cut 1 4 35), true)] := by
  classical
  by_contra hfalse
  have inv1751 : truth profile.values (Atom.bad 1 34 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 39), false)) (List.Mem.head _) h)
  have inv689 : truth profile.values (Atom.cut 1 3 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 36), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv686 : truth profile.values (Atom.cut 1 6 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv688 : truth profile.values (Atom.cut 1 4 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 39) inv1751) (fun tail => tail)
  have u692 : truth profile.values (Atom.pool 1 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 34 39) inv1751) (fun tail => tail)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7790 profile) inv689) u692) inv688) u685) u687) inv686

theorem step8658 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 20 34), false), ((Atom.bad 0 10 31), true), ((Atom.bad 2 20 29), true), ((Atom.cut 2 17 36), true), ((Atom.bad 0 9 43), true), ((Atom.bad 0 9 29), true), ((Atom.bad 2 32 42), true), ((Atom.cut 2 1 52), true)] := by
  classical
  by_contra hfalse
  have inv778 : truth profile.values (Atom.cut 1 20 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 34), false)) (List.Mem.head _) h)
  have inv2478 : truth profile.values (Atom.bad 0 10 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 10 31), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1952 : truth profile.values (Atom.bad 2 20 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 17 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1948 : truth profile.values (Atom.bad 0 9 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 9 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1949 : truth profile.values (Atom.bad 0 9 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 9 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1674 : truth profile.values (Atom.bad 2 32 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 32 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have u2479 : truth profile.values (Atom.bad 0 10 42) = false :=
    forceHead (step8481 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u85 : truth profile.values (Atom.value 1 20) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 20 34) inv778) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 20 34) inv778) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 20 21 (by decide)) u85) (fun tail => tail)
  have u1950 : truth profile.values (Atom.bad 1 34 43) = false :=
    forceHead (sat_bad_own profile.values 1 34 43) (fun tail => stripKnown (tail) u99)
  have u1951 : truth profile.values (Atom.bad 1 34 54) = false :=
    forceHead (sat_bad_own profile.values 1 34 54) (fun tail => stripKnown (tail) u99)
  have u2480 : truth profile.values (Atom.bad 1 21 31) = false :=
    forceHead (sat_bad_own profile.values 1 21 31) (fun tail => stripKnown (tail) u86)
  have u2481 : truth profile.values (Atom.bad 1 21 53) = false :=
    forceHead (sat_bad_own profile.values 1 21 53) (fun tail => stripKnown (tail) u86)
  have u1953 : truth profile.values (Atom.bad 2 20 54) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 426) inv1948) inv1949) u1950) u1951) inv1952) (fun tail => tail)
  have u1673 : truth profile.values (Atom.bad 2 32 53) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 577) inv2478) u2479) u2480) u2481) inv1674) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 20 54) u1953) (fun tail => tail)
  have u1134 : truth profile.values (Atom.pool 2 53) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 32 53) u1673) (fun tail => tail)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_left profile.values 2 20 33) (fun tail => stripKnown (tail) u149)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7831 profile) u1134) inv1129) u1128) u1130) u1127) inv1133) u1131

theorem step8659 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 4), true), ((Atom.pool 1 58), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv69 : truth profile.values (Atom.value 1 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), true)) (List.Mem.head _) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (step8121 profile) (fun tail => tail)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (step8410 profile) (fun tail => tail)
  have u448 : truth profile.values (Atom.cut 0 24 33) = false :=
    forceHead (step8354 profile) (fun tail => tail)
  have u452 : truth profile.values (Atom.cut 0 8 49) = false :=
    forceHead (step8414 profile) (fun tail => tail)
  have u450 : truth profile.values (Atom.cut 0 16 41) = false :=
    forceHead (step8444 profile) (fun tail => tail)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (step8317 profile) (fun tail => tail)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (step8368 profile) (fun tail => tail)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (step8397 profile) (fun tail => tail)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (step8623 profile) (fun tail => tail)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (step8434 profile) (fun tail => tail)
  have u1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    forceHead (step8134 profile) (fun tail => tail)
  have u1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    forceHead (step8161 profile) (fun tail => tail)
  have u1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    forceHead (step8107 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (step8404 profile) (fun tail => tail)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (step8308 profile) (fun tail => tail)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (step8337 profile) (fun tail => tail)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (step8321 profile) (fun tail => tail)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (step8375 profile) (fun tail => tail)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (step8352 profile) (fun tail => tail)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (step8377 profile) (fun tail => tail)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (step8340 profile) (fun tail => tail)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (step8441 profile) (fun tail => tail)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (step8386 profile) (fun tail => tail)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (step8324 profile) (fun tail => tail)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (step8382 profile) (fun tail => tail)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (step8411 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (step8408 profile) (fun tail => tail)
  have u350 : truth profile.values (Atom.cut 0 2 41) = false :=
    forceHead (step8381 profile) (fun tail => tail)
  have u346 : truth profile.values (Atom.cut 0 10 33) = false :=
    forceHead (step8323 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u2471 : truth profile.values (Atom.bad 0 26 58) = false :=
    forceHead (step8508 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u1642 : truth profile.values (Atom.bad 2 32 50) = false :=
    forceHead (step8200 profile) (fun tail => tail)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (step8240 profile) (fun tail => tail)
  have u2602 : truth profile.values (Atom.bad 0 18 27) = false :=
    forceHead (step8615 profile) (fun tail => tail)
  have u2932 : truth profile.values (Atom.bad 0 24 58) = false :=
    forceHead (step8516 profile) (fun tail => tail)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1674 : truth profile.values (Atom.bad 2 32 42) = false :=
    forceHead (sat_bad_pool profile.values 2 32 42) (fun tail => stripKnown (tail) u1060)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u1949 : truth profile.values (Atom.bad 0 9 29) = false :=
    forceHead (sat_bad_pool profile.values 0 9 29) (fun tail => stripKnown (tail) u284)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (step8646 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u347 : truth profile.values (Atom.cut 0 9 34) = false :=
    forceHead (sat_cut_right profile.values 0 9 34) (fun tail => stripKnown (tail) u35)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) u33)
  have u43 : truth profile.values (Atom.value 0 42) = false :=
    forceHead (step8652 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u351 : truth profile.values (Atom.cut 0 1 42) = false :=
    forceHead (sat_cut_right profile.values 0 1 42) (fun tail => stripKnown (tail) u43)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 42 (by decide)) (fun tail => stripKnown (tail) u43)
  have u349 : truth profile.values (Atom.cut 0 3 40) = false :=
    forceHead (sat_cut_right profile.values 0 3 40) (fun tail => stripKnown (tail) u41)
  have u352 : truth profile.values (Atom.pool 0 43) = false :=
    forceHead (sat_pool profile.values 0 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u345) u346) u347) u348) u349) u350) u351)
  have u1948 : truth profile.values (Atom.bad 0 9 43) = false :=
    forceHead (sat_bad_pool profile.values 0 9 43) (fun tail => stripKnown (tail) u352)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_right profile.values 0 3 28) (fun tail => stripKnown (tail) u29)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_right profile.values 0 11 20) (fun tail => stripKnown (tail) u21)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    forceHead (sat_bad_pool profile.values 0 24 29) (fun tail => stripKnown (tail) u284)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = false :=
    forceHead (sat_bad_pool profile.values 0 0 29) (fun tail => stripKnown (tail) u284)
  have u317 : truth profile.values (Atom.cut 0 4 32) = false :=
    forceHead (sat_cut_left profile.values 0 4 32) (fun tail => stripKnown (tail) u5)
  have u318 : truth profile.values (Atom.pool 0 36) = false :=
    forceHead (sat_pool profile.values 0 36) (fun tail => stripKnown (tail) u317)
  have u2848 : truth profile.values (Atom.bad 0 0 36) = false :=
    forceHead (sat_bad_pool profile.values 0 0 36) (fun tail => stripKnown (tail) u318)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_left profile.values 0 6 25) (fun tail => stripKnown (tail) u7)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u2415 : truth profile.values (Atom.bad 0 6 38) = false :=
    forceHead (sat_bad_pool profile.values 0 6 38) (fun tail => stripKnown (tail) u326)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) u7)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) u33)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u3027 : truth profile.values (Atom.bad 0 0 46) = false :=
    forceHead (sat_bad_pool profile.values 0 0 46) (fun tail => stripKnown (tail) u372)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) u7)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) u33)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    forceHead (sat_bad_pool profile.values 0 0 54) (fun tail => stripKnown (tail) u426)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    forceHead (sat_bad_pool profile.values 1 34 58) (fun tail => stripKnown (tail) inv820)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_right profile.values 0 1 34) (fun tail => stripKnown (tail) u35)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u780 : truth profile.values (Atom.cut 1 16 38) = false :=
    forceHead (sat_cut_left profile.values 1 16 38) (fun tail => stripKnown (tail) u81)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) u81)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (step8653 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (step8637 profile) (fun tail => stripKnown (stripKnown (tail) u995) u999)
  have u154 : truth profile.values (Atom.value 2 25) = false :=
    forceHead (step8654 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3154) u808) u780) u1752) u3015) u3027) u3009) u2415) u302) u2848) u2954) u2931) u304) u297) u296) u305)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 17 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_left profile.values 2 17 36) (fun tail => stripKnown (tail) u146)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_right profile.values 2 5 24) (fun tail => stripKnown (tail) u153)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) u995) u999) u993) u997) (fun tail => tail)
  have u1952 : truth profile.values (Atom.bad 2 20 29) = false :=
    forceHead (sat_bad_pool profile.values 2 20 29) (fun tail => stripKnown (tail) u1000)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_left profile.values 2 1 14) (fun tail => stripKnown (tail) inv130)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_left profile.values 2 2 13) (fun tail => stripKnown (tail) inv131)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) u13)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) u7)
  have u2427 : truth profile.values (Atom.bad 0 6 54) = false :=
    forceHead (sat_bad_pool profile.values 0 6 54) (fun tail => stripKnown (tail) u426)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_right profile.values 2 6 9) (fun tail => stripKnown (tail) u138)
  have u1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    forceHead (sat_cut_left profile.values 2 1 56) (fun tail => stripKnown (tail) inv130)
  have u1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    forceHead (sat_cut_left profile.values 2 17 40) (fun tail => stripKnown (tail) u146)
  have u1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    forceHead (sat_cut_left profile.values 2 24 33) (fun tail => stripKnown (tail) u153)
  have u1170 : truth profile.values (Atom.pool 2 57) = false :=
    forceHead (stripKnown (step7835 profile) u1165) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1166) u1163) u1164) u1169) u1167)
  have u3072 : truth profile.values (Atom.bad 2 9 57) = false :=
    forceHead (sat_bad_pool profile.values 2 9 57) (fun tail => stripKnown (tail) u1170)
  have u103 : truth profile.values (Atom.value 1 38) = true :=
    forceHead (step8655 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3072) u3154) u938) u808) u780) u1752) u3015) u2427) u3027) u3009) u222) u2931) u224) u225) u942) u943)
  have u1766 : truth profile.values (Atom.bad 1 38 63) = false :=
    forceHead (sat_bad_own profile.values 1 38 63) (fun tail => stripKnown (tail) u103)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 255) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1766) u1767) u1768)
  have u26 : truth profile.values (Atom.value 0 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 25 63) u1765) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_right profile.values 0 14 17) (fun tail => stripKnown (tail) u18)
  have u308 : truth profile.values (Atom.pool 0 31) = false :=
    forceHead (sat_pool profile.values 0 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307)
  have u2478 : truth profile.values (Atom.bad 0 10 31) = false :=
    forceHead (sat_bad_pool profile.values 0 10 31) (fun tail => stripKnown (tail) u308)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (step8658 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2478) u1952) u1129) u1948) u1949) u1674) u1133)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) u222) u223) u224) u225) u226) u227)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (step8004 profile) (fun tail => stripKnown (stripKnown (tail) u2801) u2802)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u781 : truth profile.values (Atom.cut 1 6 48) = false :=
    forceHead (sat_cut_right profile.values 1 6 48) (fun tail => stripKnown (tail) u113)
  have u451 : truth profile.values (Atom.cut 0 9 48) = false :=
    forceHead (sat_cut_left profile.values 0 9 48) (fun tail => stripKnown (tail) u10)
  have u447 : truth profile.values (Atom.cut 0 25 32) = false :=
    forceHead (sat_cut_right profile.values 0 25 32) (fun tail => stripKnown (tail) u33)
  have u449 : truth profile.values (Atom.cut 0 17 40) = false :=
    forceHead (sat_cut_right profile.values 0 17 40) (fun tail => stripKnown (tail) u41)
  have u453 : truth profile.values (Atom.cut 0 1 56) = false :=
    forceHead (sat_cut_left profile.values 0 1 56) (fun tail => stripKnown (tail) u2)
  have u454 : truth profile.values (Atom.pool 0 57) = false :=
    forceHead (sat_pool profile.values 0 57) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u447) u448) u449) u450) u451) u452) u453)
  have u1770 : truth profile.values (Atom.bad 0 25 57) = false :=
    forceHead (sat_bad_pool profile.values 0 25 57) (fun tail => stripKnown (tail) u454)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) u33)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_left profile.values 0 9 36) (fun tail => stripKnown (tail) u10)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_right profile.values 0 5 40) (fun tail => stripKnown (tail) u41)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_left profile.values 0 12 33) (fun tail => stripKnown (tail) u13)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u357) u358) u359) u360) u361) u362) u363)
  have u2903 : truth profile.values (Atom.bad 0 36 45) = false :=
    forceHead (sat_bad_pool profile.values 0 36 45) (fun tail => stripKnown (tail) u364)
  have u1638 : truth profile.values (Atom.bad 0 13 45) = false :=
    forceHead (sat_bad_pool profile.values 0 13 45) (fun tail => stripKnown (tail) u364)
  have u2470 : truth profile.values (Atom.bad 0 26 31) = false :=
    forceHead (sat_bad_pool profile.values 0 26 31) (fun tail => stripKnown (tail) u308)
  have u1769 : truth profile.values (Atom.bad 0 25 31) = false :=
    forceHead (sat_bad_pool profile.values 0 25 31) (fun tail => stripKnown (tail) u308)
  have u1637 : truth profile.values (Atom.bad 0 13 31) = false :=
    forceHead (sat_bad_pool profile.values 0 13 31) (fun tail => stripKnown (tail) u308)
  have u1773 : truth profile.values (Atom.bad 2 32 57) = false :=
    forceHead (sat_bad_pool profile.values 2 32 57) (fun tail => stripKnown (tail) u1170)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) inv131)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) inv130)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_right profile.values 2 10 17) (fun tail => stripKnown (tail) u146)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_right profile.values 2 3 24) (fun tail => stripKnown (tail) u153)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (stripKnown (stripKnown (step7817 profile) u982) u983) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u985) u987) u986)
  have u3117 : truth profile.values (Atom.bad 2 9 27) = false :=
    forceHead (sat_bad_pool profile.values 2 9 27) (fun tail => stripKnown (tail) u988)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_left profile.values 2 9 36) (fun tail => stripKnown (tail) u138)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u1640 : truth profile.values (Atom.bad 1 18 50) = false :=
    forceHead (sat_bad_pool profile.values 1 18 50) (fun tail => stripKnown (tail) u756)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) u81)
  have u2161 : truth profile.values (Atom.bad 1 32 58) = false :=
    forceHead (sat_bad_pool profile.values 1 32 58) (fun tail => stripKnown (tail) inv820)
  have u2904 : truth profile.values (Atom.bad 0 36 54) = false :=
    forceHead (sat_bad_pool profile.values 0 36 54) (fun tail => stripKnown (tail) u426)
  have u2603 : truth profile.values (Atom.bad 0 18 54) = false :=
    forceHead (sat_bad_pool profile.values 0 18 54) (fun tail => stripKnown (tail) u426)
  have u1774 : truth profile.values (Atom.bad 2 32 38) = false :=
    forceHead (sat_bad_pool profile.values 2 32 38) (fun tail => stripKnown (tail) u1042)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u3135 : truth profile.values (Atom.bad 2 5 37) = false :=
    forceHead (sat_bad_pool profile.values 2 5 37) (fun tail => stripKnown (tail) u1038)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) inv69)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) inv69)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) inv69)
  have u782 : truth profile.values (Atom.cut 1 4 50) = false :=
    forceHead (sat_cut_left profile.values 1 4 50) (fun tail => stripKnown (tail) inv69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u2160 : truth profile.values (Atom.bad 1 32 37) = false :=
    forceHead (sat_bad_pool profile.values 1 32 37) (fun tail => stripKnown (tail) u680)
  have u1772 : truth profile.values (Atom.bad 1 6 38) = false :=
    forceHead (sat_bad_pool profile.values 1 6 38) (fun tail => stripKnown (tail) u684)
  have u3134 : truth profile.values (Atom.bad 2 5 31) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 263) u2471) u2470) u2161) u2160) (fun tail => stripKnown (tail) u3135)
  have u1771 : truth profile.values (Atom.bad 1 6 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 498) u1769) u1770) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1772) u1773) u1774)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 31) u3134) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 6 31) u1771) (fun tail => tail)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_left profile.values 1 6 33) (fun tail => stripKnown (tail) u71)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u1641 : truth profile.values (Atom.bad 2 32 45) = false :=
    forceHead (sat_bad_pool profile.values 2 32 45) (fun tail => stripKnown (tail) u1080)
  have u3118 : truth profile.values (Atom.bad 2 9 45) = false :=
    forceHead (sat_bad_pool profile.values 2 9 45) (fun tail => stripKnown (tail) u1080)
  have u1639 : truth profile.values (Atom.bad 1 18 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 570) u1637) u1638) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1640) u1641) u1642)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 18 31) u1639) (fun tail => tail)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_right profile.values 1 9 18) (fun tail => stripKnown (tail) u83)
  have u779 : truth profile.values (Atom.cut 1 18 36) = false :=
    forceHead (sat_cut_left profile.values 1 18 36) (fun tail => stripKnown (tail) u83)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7801 profile) u779) u781) u782) u778) u777) (fun tail => stripKnown (tail) u780)
  have u1939 : truth profile.values (Atom.bad 1 18 54) = false :=
    forceHead (sat_bad_pool profile.values 1 18 54) (fun tail => stripKnown (tail) u784)
  have u2196 : truth profile.values (Atom.bad 1 36 54) = false :=
    forceHead (sat_bad_pool profile.values 1 36 54) (fun tail => stripKnown (tail) u784)
  have u1938 : truth profile.values (Atom.bad 1 18 27) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 140) u2904) u2903) u1939) (fun tail => stripKnown (stripKnown (tail) u3118) u3117)
  have u2195 : truth profile.values (Atom.bad 1 36 45) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 308) u2603) u2602) u2196) (fun tail => stripKnown (stripKnown (tail) u3117) u3118)
  have u630 : truth profile.values (Atom.pool 1 27) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 18 27) u1938) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 36 45) u2195) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (step8656 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u630) u625) u623) u3015) u3027) u3009)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step8014 profile) u167) (fun tail => tail)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (step8657 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u689) u686) u688)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    forceHead (sat_bad_pool profile.values 2 5 39) (fun tail => stripKnown (tail) u1050)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 266) u2932) u2931) u1752) u1751) u3154) u3153

theorem step8660 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 58), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv820 : truth profile.values (Atom.pool 1 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), true)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (step8324 profile) (fun tail => tail)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (step8382 profile) (fun tail => tail)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (step8411 profile) (fun tail => tail)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (step8340 profile) (fun tail => tail)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (step8441 profile) (fun tail => tail)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (step8386 profile) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (step8377 profile) (fun tail => tail)
  have u1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    forceHead (step8107 profile) (fun tail => tail)
  have u1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    forceHead (step8161 profile) (fun tail => tail)
  have u1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    forceHead (step8134 profile) (fun tail => tail)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (step8352 profile) (fun tail => tail)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (step8375 profile) (fun tail => tail)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (step8321 profile) (fun tail => tail)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (step8337 profile) (fun tail => tail)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (step8308 profile) (fun tail => tail)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (step8404 profile) (fun tail => tail)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (step8434 profile) (fun tail => tail)
  have u450 : truth profile.values (Atom.cut 0 16 41) = false :=
    forceHead (step8444 profile) (fun tail => tail)
  have u452 : truth profile.values (Atom.cut 0 8 49) = false :=
    forceHead (step8414 profile) (fun tail => tail)
  have u448 : truth profile.values (Atom.cut 0 24 33) = false :=
    forceHead (step8354 profile) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) u7)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) u33)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    forceHead (sat_bad_pool profile.values 0 0 54) (fun tail => stripKnown (tail) u426)
  have u2427 : truth profile.values (Atom.bad 0 6 54) = false :=
    forceHead (sat_bad_pool profile.values 0 6 54) (fun tail => stripKnown (tail) u426)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) u7)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) u33)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u3027 : truth profile.values (Atom.bad 0 0 46) = false :=
    forceHead (sat_bad_pool profile.values 0 0 46) (fun tail => stripKnown (tail) u372)
  have u447 : truth profile.values (Atom.cut 0 25 32) = false :=
    forceHead (sat_cut_right profile.values 0 25 32) (fun tail => stripKnown (tail) u33)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u2415 : truth profile.values (Atom.bad 0 6 38) = false :=
    forceHead (sat_bad_pool profile.values 0 6 38) (fun tail => stripKnown (tail) u326)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_left profile.values 0 6 25) (fun tail => stripKnown (tail) u7)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) u7)
  have u317 : truth profile.values (Atom.cut 0 4 32) = false :=
    forceHead (sat_cut_left profile.values 0 4 32) (fun tail => stripKnown (tail) u5)
  have u318 : truth profile.values (Atom.pool 0 36) = false :=
    forceHead (sat_pool profile.values 0 36) (fun tail => stripKnown (tail) u317)
  have u2848 : truth profile.values (Atom.bad 0 0 36) = false :=
    forceHead (sat_bad_pool profile.values 0 0 36) (fun tail => stripKnown (tail) u318)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = false :=
    forceHead (sat_bad_pool profile.values 0 0 29) (fun tail => stripKnown (tail) u284)
  have u2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    forceHead (sat_bad_pool profile.values 0 24 29) (fun tail => stripKnown (tail) u284)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_right profile.values 0 11 20) (fun tail => stripKnown (tail) u21)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) u13)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_right profile.values 0 3 28) (fun tail => stripKnown (tail) u29)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1774 : truth profile.values (Atom.bad 2 32 38) = false :=
    forceHead (sat_bad_pool profile.values 2 32 38) (fun tail => stripKnown (tail) u1042)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_left profile.values 2 2 13) (fun tail => stripKnown (tail) inv131)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    forceHead (sat_cut_left profile.values 2 1 56) (fun tail => stripKnown (tail) inv130)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_left profile.values 2 1 14) (fun tail => stripKnown (tail) inv130)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    forceHead (sat_bad_pool profile.values 1 34 58) (fun tail => stripKnown (tail) inv820)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (step8646 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_right profile.values 0 1 34) (fun tail => stripKnown (tail) u35)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u780 : truth profile.values (Atom.cut 1 16 38) = false :=
    forceHead (sat_cut_left profile.values 1 16 38) (fun tail => stripKnown (tail) u81)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) u81)
  have u43 : truth profile.values (Atom.value 0 42) = false :=
    forceHead (step8652 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 42 (by decide)) (fun tail => stripKnown (tail) u43)
  have u449 : truth profile.values (Atom.cut 0 17 40) = false :=
    forceHead (sat_cut_right profile.values 0 17 40) (fun tail => stripKnown (tail) u41)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (step8653 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_right profile.values 2 6 9) (fun tail => stripKnown (tail) u138)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (step8637 profile) (fun tail => stripKnown (stripKnown (tail) u995) u999)
  have u154 : truth profile.values (Atom.value 2 25) = false :=
    forceHead (step8654 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3154) u808) u780) u1752) u3015) u3027) u3009) u2415) u302) u2848) u2954) u2931) u304) u297) u296) u305)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 17 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    forceHead (sat_cut_left profile.values 2 17 40) (fun tail => stripKnown (tail) u146)
  have u1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    forceHead (sat_cut_left profile.values 2 24 33) (fun tail => stripKnown (tail) u153)
  have u1170 : truth profile.values (Atom.pool 2 57) = false :=
    forceHead (stripKnown (step7835 profile) u1165) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1166) u1163) u1164) u1169) u1167)
  have u1773 : truth profile.values (Atom.bad 2 32 57) = false :=
    forceHead (sat_bad_pool profile.values 2 32 57) (fun tail => stripKnown (tail) u1170)
  have u3072 : truth profile.values (Atom.bad 2 9 57) = false :=
    forceHead (sat_bad_pool profile.values 2 9 57) (fun tail => stripKnown (tail) u1170)
  have u103 : truth profile.values (Atom.value 1 38) = true :=
    forceHead (step8655 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3072) u3154) u938) u808) u780) u1752) u3015) u2427) u3027) u3009) u222) u2931) u224) u225) u942) u943)
  have u1766 : truth profile.values (Atom.bad 1 38 63) = false :=
    forceHead (sat_bad_own profile.values 1 38 63) (fun tail => stripKnown (tail) u103)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 255) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1766) u1767) u1768)
  have u26 : truth profile.values (Atom.value 0 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 25 63) u1765) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u451 : truth profile.values (Atom.cut 0 9 48) = false :=
    forceHead (sat_cut_left profile.values 0 9 48) (fun tail => stripKnown (tail) u10)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_right profile.values 0 14 17) (fun tail => stripKnown (tail) u18)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u453 : truth profile.values (Atom.cut 0 1 56) = false :=
    forceHead (sat_cut_left profile.values 0 1 56) (fun tail => stripKnown (tail) u2)
  have u308 : truth profile.values (Atom.pool 0 31) = false :=
    forceHead (sat_pool profile.values 0 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307)
  have u454 : truth profile.values (Atom.pool 0 57) = false :=
    forceHead (sat_pool profile.values 0 57) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u447) u448) u449) u450) u451) u452) u453)
  have u1769 : truth profile.values (Atom.bad 0 25 31) = false :=
    forceHead (sat_bad_pool profile.values 0 25 31) (fun tail => stripKnown (tail) u308)
  have u1770 : truth profile.values (Atom.bad 0 25 57) = false :=
    forceHead (sat_bad_pool profile.values 0 25 57) (fun tail => stripKnown (tail) u454)
  have u69 : truth profile.values (Atom.value 1 4) = true :=
    forceHead (step8659 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv820) inv131) inv130)
  have u71 : truth profile.values (Atom.value 1 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 6 (by decide)) u69) (fun tail => tail)
  have u1771 : truth profile.values (Atom.bad 1 6 31) = false :=
    forceHead (sat_bad_own profile.values 1 6 31) (fun tail => stripKnown (tail) u71)
  have u1772 : truth profile.values (Atom.bad 1 6 38) = false :=
    forceHead (sat_bad_own profile.values 1 6 38) (fun tail => stripKnown (tail) u71)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 498) u1769) u1770) u1771) u1772) u1773) u1774

theorem step8661 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 4), false), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv69 : truth profile.values (Atom.value 1 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), false)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u949 : truth profile.values (Atom.cut 2 3 16) = false :=
    forceHead (step8115 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8395 profile) (fun tail => tail)
  have u484 : truth profile.values (Atom.cut 0 8 52) = false :=
    forceHead (step8417 profile) (fun tail => tail)
  have u482 : truth profile.values (Atom.cut 0 16 44) = false :=
    forceHead (step8447 profile) (fun tail => tail)
  have u480 : truth profile.values (Atom.cut 0 24 36) = false :=
    forceHead (step8357 profile) (fun tail => tail)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (step8324 profile) (fun tail => tail)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (step8382 profile) (fun tail => tail)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (step8411 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (step8507 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u2990 : truth profile.values (Atom.bad 0 8 25) = false :=
    forceHead (step8573 profile) (fun tail => tail)
  have u2859 : truth profile.values (Atom.bad 0 16 19) = false :=
    forceHead (step8594 profile) (fun tail => tail)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (step8118 profile) (fun tail => tail)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (step8383 profile) (fun tail => tail)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (step8325 profile) (fun tail => tail)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (step8412 profile) (fun tail => tail)
  have u1334 : truth profile.values (Atom.bad 2 16 56) = false :=
    forceHead (step8215 profile) (fun tail => tail)
  have u2775 : truth profile.values (Atom.bad 0 40 56) = false :=
    forceHead (step8580 profile) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) u7)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) u33)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u2991 : truth profile.values (Atom.bad 0 8 46) = false :=
    forceHead (sat_bad_pool profile.values 0 8 46) (fun tail => stripKnown (tail) u372)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) u33)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) u7)
  have u479 : truth profile.values (Atom.cut 0 28 32) = false :=
    forceHead (sat_cut_left profile.values 0 28 32) (fun tail => stripKnown (tail) u29)
  have u483 : truth profile.values (Atom.cut 0 12 48) = false :=
    forceHead (sat_cut_left profile.values 0 12 48) (fun tail => stripKnown (tail) u13)
  have u485 : truth profile.values (Atom.cut 0 4 56) = false :=
    forceHead (sat_cut_left profile.values 0 4 56) (fun tail => stripKnown (tail) u5)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u481 : truth profile.values (Atom.cut 0 20 40) = false :=
    forceHead (sat_cut_left profile.values 0 20 40) (fun tail => stripKnown (tail) u21)
  have u486 : truth profile.values (Atom.pool 0 60) = false :=
    forceHead (sat_pool profile.values 0 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u479) u480) u481) u482) u483) u484) u485)
  have u2860 : truth profile.values (Atom.bad 0 16 60) = false :=
    forceHead (sat_bad_pool profile.values 0 16 60) (fun tail => stripKnown (tail) u486)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_right profile.values 0 1 12) (fun tail => stripKnown (tail) u13)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) u5)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_left profile.values 0 12 35) (fun tail => stripKnown (tail) u13)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u950 : truth profile.values (Atom.cut 2 2 17) = false :=
    forceHead (sat_cut_left profile.values 2 2 17) (fun tail => stripKnown (tail) inv131)
  have u951 : truth profile.values (Atom.cut 2 1 18) = false :=
    forceHead (sat_cut_left profile.values 2 1 18) (fun tail => stripKnown (tail) inv130)
  have u952 : truth profile.values (Atom.pool 2 19) = false :=
    forceHead (sat_pool profile.values 2 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u949) u950) u951)
  have u3184 : truth profile.values (Atom.bad 2 3 19) = false :=
    forceHead (sat_bad_pool profile.values 2 3 19) (fun tail => stripKnown (tail) u952)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) inv131)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) inv130)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (stripKnown (step7810 profile) u925) (fun tail => stripKnown (tail) u924)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = false :=
    forceHead (sat_bad_pool profile.values 2 0 11) (fun tail => stripKnown (tail) u926)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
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
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) inv131)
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
  have u3060 : truth profile.values (Atom.bad 2 17 25) = false :=
    forceHead (sat_bad_pool profile.values 2 17 25) (fun tail => stripKnown (tail) u976)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) inv130)
  have u70 : truth profile.values (Atom.value 1 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 5 (by decide)) inv69) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 6 (by decide)) inv69) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 12 (by decide)) inv69) (fun tail => tail)
  have u85 : truth profile.values (Atom.value 1 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 20 (by decide)) inv69) (fun tail => tail)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 5 7 (by decide)) u70) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 5 13 (by decide)) u70) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 5 21 (by decide)) u70) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 14 (by decide)) u71) (fun tail => tail)
  have u87 : truth profile.values (Atom.value 1 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 22 (by decide)) u71) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 38 (by decide)) u71) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 12 28 (by decide)) u77) (fun tail => tail)
  have u109 : truth profile.values (Atom.value 1 44) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 12 44 (by decide)) u77) (fun tail => tail)
  have u117 : truth profile.values (Atom.value 1 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 20 52 (by decide)) u85) (fun tail => tail)
  have u2759 : truth profile.values (Atom.bad 1 7 63) = false :=
    forceHead (sat_bad_own profile.values 1 7 63) (fun tail => stripKnown (tail) u72)
  have u2776 : truth profile.values (Atom.bad 1 7 47) = false :=
    forceHead (sat_bad_own profile.values 1 7 47) (fun tail => stripKnown (tail) u72)
  have u2777 : truth profile.values (Atom.bad 1 7 23) = false :=
    forceHead (sat_bad_own profile.values 1 7 23) (fun tail => stripKnown (tail) u72)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = false :=
    forceHead (sat_bad_own profile.values 1 13 63) (fun tail => stripKnown (tail) u78)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = false :=
    forceHead (sat_bad_own profile.values 1 21 63) (fun tail => stripKnown (tail) u86)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = false :=
    forceHead (sat_bad_own profile.values 1 14 63) (fun tail => stripKnown (tail) u79)
  have u1776 : truth profile.values (Atom.bad 1 22 63) = false :=
    forceHead (sat_bad_own profile.values 1 22 63) (fun tail => stripKnown (tail) u87)
  have u1860 : truth profile.values (Atom.bad 1 38 55) = false :=
    forceHead (sat_bad_own profile.values 1 38 55) (fun tail => stripKnown (tail) u103)
  have u1861 : truth profile.values (Atom.bad 1 38 46) = false :=
    forceHead (sat_bad_own profile.values 1 38 46) (fun tail => stripKnown (tail) u103)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u1453 : truth profile.values (Atom.bad 1 44 47) = false :=
    forceHead (sat_bad_own profile.values 1 44 47) (fun tail => stripKnown (tail) u109)
  have u1454 : truth profile.values (Atom.bad 1 44 60) = false :=
    forceHead (sat_bad_own profile.values 1 44 60) (fun tail => stripKnown (tail) u109)
  have u1390 : truth profile.values (Atom.bad 1 52 63) = false :=
    forceHead (sat_bad_own profile.values 1 52 63) (fun tail => stripKnown (tail) u117)
  have u2758 : truth profile.values (Atom.bad 0 56 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2759) u1316) u1315)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = true :=
    forceHead (step7920 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u2495)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 691) u2960) u2961) u2495) (fun tail => tail)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 91) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2475) u1668) u1667)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = true :=
    forceHead (stripKnown (stripKnown (step7881 profile) u1809) u1808) (fun tail => tail)
  have u1775 : truth profile.values (Atom.bad 0 41 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 93) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1776) u1777) u1778)
  have u3059 : truth profile.values (Atom.bad 2 17 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 419) u2991) u2990) u1861) u1860) u3060) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7855 profile) u1433) u1432) (fun tail => tail)
  have u3183 : truth profile.values (Atom.bad 2 3 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 287) u2860) u2859) u1454) u1453) u3184) (fun tail => tail)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 333) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1390) u1391) u1392)
  have u57 : truth profile.values (Atom.value 0 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 56 63) u2758) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 50 63) u2494) (fun tail => tail)
  have u179 : truth profile.values (Atom.value 2 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 50 63) u2098) (fun tail => tail)
  have u43 : truth profile.values (Atom.value 0 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 42 63) u2474) (fun tail => tail)
  have u50 : truth profile.values (Atom.value 0 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 49 63) u1807) (fun tail => tail)
  have u42 : truth profile.values (Atom.value 0 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 41 63) u1775) (fun tail => tail)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 17 55) u3059) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 35 63) u1431) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 3 47) u3183) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 11 63) u1389) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 56 (by decide)) (fun tail => stripKnown (tail) u57)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 50 (by decide)) (fun tail => stripKnown (tail) u51)
  have u147 : truth profile.values (Atom.value 2 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 18 50 (by decide)) (fun tail => stripKnown (tail) u179)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_right profile.values 0 5 42) (fun tail => stripKnown (tail) u43)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 49 (by decide)) (fun tail => stripKnown (tail) u50)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 41 (by decide)) (fun tail => stripKnown (tail) u42)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_right profile.values 2 6 17) (fun tail => stripKnown (tail) u146)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_left profile.values 0 11 36) (fun tail => stripKnown (tail) u12)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_right profile.values 0 7 40) (fun tail => stripKnown (tail) u41)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_right profile.values 0 13 34) (fun tail => stripKnown (tail) u35)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_right profile.values 2 5 18) (fun tail => stripKnown (tail) u147)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 17 (by decide)) (fun tail => stripKnown (tail) u18)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_right profile.values 0 14 33) (fun tail => stripKnown (tail) u34)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_left profile.values 0 9 38) (fun tail => stripKnown (tail) u10)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7814 profile) u965) u964) u969) u968) u963) u967) (fun tail => tail)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u388 : truth profile.values (Atom.pool 0 47) = false :=
    forceHead (sat_pool profile.values 0 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u373) u374) u375) u376) u377) u378) u379) u380) u381) u382) u383) u384) u385) u386) u387)
  have u1333 : truth profile.values (Atom.bad 2 16 23) = false :=
    forceHead (sat_bad_pool profile.values 2 16 23) (fun tail => stripKnown (tail) u970)
  have u2774 : truth profile.values (Atom.bad 0 40 47) = false :=
    forceHead (sat_bad_pool profile.values 0 40 47) (fun tail => stripKnown (tail) u388)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 175) u2774) u2775) u2776) u2777) u1334) u1333

theorem step8662 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 6), false), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv71 : truth profile.values (Atom.value 1 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 6), false)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (step8364 profile) (fun tail => tail)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (step8324 profile) (fun tail => tail)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (step8382 profile) (fun tail => tail)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (step8411 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (step8585 profile) (fun tail => tail)
  have u2990 : truth profile.values (Atom.bad 0 8 25) = false :=
    forceHead (step8573 profile) (fun tail => tail)
  have u450 : truth profile.values (Atom.cut 0 16 41) = false :=
    forceHead (step8444 profile) (fun tail => tail)
  have u452 : truth profile.values (Atom.cut 0 8 49) = false :=
    forceHead (step8414 profile) (fun tail => tail)
  have u448 : truth profile.values (Atom.cut 0 24 33) = false :=
    forceHead (step8354 profile) (fun tail => tail)
  have u514 : truth profile.values (Atom.cut 0 8 54) = false :=
    forceHead (step8419 profile) (fun tail => tail)
  have u513 : truth profile.values (Atom.cut 0 10 52) = false :=
    forceHead (step8328 profile) (fun tail => tail)
  have u506 : truth profile.values (Atom.cut 0 24 38) = false :=
    forceHead (step8359 profile) (fun tail => tail)
  have u505 : truth profile.values (Atom.cut 0 26 36) = false :=
    forceHead (step8311 profile) (fun tail => tail)
  have u510 : truth profile.values (Atom.cut 0 16 46) = false :=
    forceHead (step8449 profile) (fun tail => tail)
  have u509 : truth profile.values (Atom.cut 0 18 44) = false :=
    forceHead (step8344 profile) (fun tail => tail)
  have u517 : truth profile.values (Atom.cut 0 2 60) = false :=
    forceHead (step8390 profile) (fun tail => tail)
  have u1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    forceHead (step8107 profile) (fun tail => tail)
  have u1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    forceHead (step8161 profile) (fun tail => tail)
  have u1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    forceHead (step8134 profile) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step8661 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_right profile.values 1 3 4) (fun tail => stripKnown (tail) u69)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (step7772 profile) (fun tail => stripKnown (tail) u557)
  have u1902 : truth profile.values (Atom.bad 1 6 7) = false :=
    forceHead (sat_bad_pool profile.values 1 6 7) (fun tail => stripKnown (tail) u560)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) u7)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) u33)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u2991 : truth profile.values (Atom.bad 0 8 46) = false :=
    forceHead (sat_bad_pool profile.values 0 8 46) (fun tail => stripKnown (tail) u372)
  have u503 : truth profile.values (Atom.cut 0 30 32) = false :=
    forceHead (sat_cut_right profile.values 0 30 32) (fun tail => stripKnown (tail) u33)
  have u447 : truth profile.values (Atom.cut 0 25 32) = false :=
    forceHead (sat_cut_right profile.values 0 25 32) (fun tail => stripKnown (tail) u33)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) u5)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_right profile.values 0 1 6) (fun tail => stripKnown (tail) u7)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    forceHead (sat_bad_pool profile.values 0 0 7) (fun tail => stripKnown (tail) u202)
  have u515 : truth profile.values (Atom.cut 0 6 56) = false :=
    forceHead (sat_cut_left profile.values 0 6 56) (fun tail => stripKnown (tail) u7)
  have u516 : truth profile.values (Atom.cut 0 4 58) = false :=
    forceHead (sat_cut_left profile.values 0 4 58) (fun tail => stripKnown (tail) u5)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u508 : truth profile.values (Atom.cut 0 20 42) = false :=
    forceHead (sat_cut_left profile.values 0 20 42) (fun tail => stripKnown (tail) u21)
  have u512 : truth profile.values (Atom.cut 0 12 50) = false :=
    forceHead (sat_cut_left profile.values 0 12 50) (fun tail => stripKnown (tail) u13)
  have u504 : truth profile.values (Atom.cut 0 28 34) = false :=
    forceHead (sat_cut_left profile.values 0 28 34) (fun tail => stripKnown (tail) u29)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u3055 : truth profile.values (Atom.bad 2 1 7) = false :=
    forceHead (sat_bad_pool profile.values 2 1 7) (fun tail => stripKnown (tail) u918)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u3060 : truth profile.values (Atom.bad 2 17 25) = false :=
    forceHead (sat_bad_pool profile.values 2 17 25) (fun tail => stripKnown (tail) u976)
  have u1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    forceHead (sat_cut_left profile.values 2 1 56) (fun tail => stripKnown (tail) inv130)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 7 (by decide)) inv71) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 6 38 (by decide)) inv71) (fun tail => tail)
  have u1903 : truth profile.values (Atom.bad 1 6 62) = false :=
    forceHead (sat_bad_own profile.values 1 6 62) (fun tail => stripKnown (tail) inv71)
  have u2759 : truth profile.values (Atom.bad 1 7 63) = false :=
    forceHead (sat_bad_own profile.values 1 7 63) (fun tail => stripKnown (tail) u72)
  have u1860 : truth profile.values (Atom.bad 1 38 55) = false :=
    forceHead (sat_bad_own profile.values 1 38 55) (fun tail => stripKnown (tail) u103)
  have u1861 : truth profile.values (Atom.bad 1 38 46) = false :=
    forceHead (sat_bad_own profile.values 1 38 46) (fun tail => stripKnown (tail) u103)
  have u2758 : truth profile.values (Atom.bad 0 56 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2759) u1316) u1315)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 715) u2818) u2819) u2759) (fun tail => tail)
  have u3059 : truth profile.values (Atom.bad 2 17 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 419) u2991) u2990) u1861) u1860) u3060) (fun tail => tail)
  have u57 : truth profile.values (Atom.value 0 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 56 63) u2758) (fun tail => tail)
  have u185 : truth profile.values (Atom.value 2 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 56 63) u1371) (fun tail => tail)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 17 55) u3059) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 56 (by decide)) (fun tail => stripKnown (tail) u57)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 56 (by decide)) (fun tail => stripKnown (tail) u57)
  have u453 : truth profile.values (Atom.cut 0 1 56) = false :=
    forceHead (sat_cut_right profile.values 0 1 56) (fun tail => stripKnown (tail) u57)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    forceHead (sat_cut_left profile.values 2 17 40) (fun tail => stripKnown (tail) u146)
  have u449 : truth profile.values (Atom.cut 0 17 40) = false :=
    forceHead (sat_cut_right profile.values 0 17 40) (fun tail => stripKnown (tail) u41)
  have u507 : truth profile.values (Atom.cut 0 22 40) = false :=
    forceHead (sat_cut_right profile.values 0 22 40) (fun tail => stripKnown (tail) u41)
  have u451 : truth profile.values (Atom.cut 0 9 48) = false :=
    forceHead (sat_cut_right profile.values 0 9 48) (fun tail => stripKnown (tail) u49)
  have u511 : truth profile.values (Atom.cut 0 14 48) = false :=
    forceHead (sat_cut_right profile.values 0 14 48) (fun tail => stripKnown (tail) u49)
  have u454 : truth profile.values (Atom.pool 0 57) = false :=
    forceHead (sat_pool profile.values 0 57) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u447) u448) u449) u450) u451) u452) u453)
  have u1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    forceHead (sat_cut_left profile.values 2 24 33) (fun tail => stripKnown (tail) u153)
  have u518 : truth profile.values (Atom.pool 0 62) = false :=
    forceHead (sat_pool profile.values 0 62) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u503) u504) u505) u506) u507) u508) u509) u510) u511) u512) u513) u514) u515) u516) u517)
  have u2980 : truth profile.values (Atom.bad 0 56 57) = false :=
    forceHead (sat_bad_pool profile.values 0 56 57) (fun tail => stripKnown (tail) u454)
  have u1170 : truth profile.values (Atom.pool 2 57) = false :=
    forceHead (stripKnown (step7835 profile) u1165) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1166) u1163) u1164) u1169) u1167)
  have u2981 : truth profile.values (Atom.bad 0 56 62) = false :=
    forceHead (sat_bad_pool profile.values 0 56 62) (fun tail => stripKnown (tail) u518)
  have u3056 : truth profile.values (Atom.bad 2 1 57) = false :=
    forceHead (sat_bad_pool profile.values 2 1 57) (fun tail => stripKnown (tail) u1170)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 14) u2981) u2980) u1903) u1902) u3056) u3055

theorem step8664 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 62), true), ((Atom.bad 2 1 29), true), ((Atom.bad 2 1 27), true), ((Atom.cut 2 17 34), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv518 : truth profile.values (Atom.pool 0 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 62), true)) (List.Mem.head _) h)
  have inv3104 : truth profile.values (Atom.bad 2 1 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 29), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3081 : truth profile.values (Atom.bad 2 1 27) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 27), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 17 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8395 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u2566 : truth profile.values (Atom.bad 0 26 27) = false :=
    forceHead (step8613 profile) (fun tail => tail)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (step8257 profile) (fun tail => tail)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (step8537 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step8661 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) u69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2267 : truth profile.values (Atom.bad 1 36 37) = false :=
    forceHead (sat_bad_pool profile.values 1 36 37) (fun tail => stripKnown (tail) u680)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (step8660 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_right profile.values 0 1 32) (fun tail => stripKnown (tail) u33)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    forceHead (sat_bad_pool profile.values 0 0 33) (fun tail => stripKnown (tail) u310)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2877 : truth profile.values (Atom.bad 0 28 29) = false :=
    forceHead (sat_bad_pool profile.values 0 28 29) (fun tail => stripKnown (tail) u284)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_right profile.values 0 1 12) (fun tail => stripKnown (tail) u13)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2889 : truth profile.values (Atom.bad 0 12 13) = false :=
    forceHead (sat_bad_pool profile.values 0 12 13) (fun tail => stripKnown (tail) u216)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u3103 : truth profile.values (Atom.bad 2 1 35) = false :=
    forceHead (sat_bad_pool profile.values 2 1 35) (fun tail => stripKnown (tail) u1032)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u3082 : truth profile.values (Atom.bad 2 1 37) = false :=
    forceHead (sat_bad_pool profile.values 2 1 37) (fun tail => stripKnown (tail) u1038)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u2567 : truth profile.values (Atom.bad 0 26 62) = false :=
    forceHead (sat_bad_pool profile.values 0 26 62) (fun tail => stripKnown (tail) inv518)
  have u2878 : truth profile.values (Atom.bad 0 28 62) = false :=
    forceHead (sat_bad_pool profile.values 0 28 62) (fun tail => stripKnown (tail) inv518)
  have u2890 : truth profile.values (Atom.bad 0 12 62) = false :=
    forceHead (sat_bad_pool profile.values 0 12 62) (fun tail => stripKnown (tail) inv518)
  have u2268 : truth profile.values (Atom.bad 1 36 62) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 254) u2567) u2566) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2267) inv3081) u3082)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 248) u2878) u2877) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2058) inv3104) u3103)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 36 62) u2268) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 62) u2059) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7473 profile) (fun tail => stripKnown (stripKnown (tail) u820) u99)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    forceHead (sat_bad_own profile.values 1 50 51) (fun tail => stripKnown (tail) u115)
  have u2041 : truth profile.values (Atom.bad 1 50 62) = false :=
    forceHead (sat_bad_own profile.values 1 50 62) (fun tail => stripKnown (tail) u115)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 608) u3031) u3030) u1822) (fun tail => tail)
  have u3097 : truth profile.values (Atom.bad 2 1 51) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7990 profile) u2890) u2889) u2041) u2040) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 33 63) u3036) (fun tail => tail)
  have u1122 : truth profile.values (Atom.pool 2 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 1 51) u3097) (fun tail => tail)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 51) u1122) u1115) u1116) inv1117) u1118) u1119) u1120) u1121

theorem step8665 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 22 40), false), ((Atom.cut 1 15 16), true), ((Atom.pool 1 31), false), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv507 : truth profile.values (Atom.cut 0 22 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 22 40), false)) (List.Mem.head _) h)
  have inv651 : truth profile.values (Atom.cut 1 15 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 15 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv666 : truth profile.values (Atom.pool 1 31) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 31), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u949 : truth profile.values (Atom.cut 2 3 16) = false :=
    forceHead (step8115 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (step8662 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u660 : truth profile.values (Atom.cut 1 6 25) = false :=
    forceHead (sat_cut_left profile.values 1 6 25) (fun tail => stripKnown (tail) u71)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step8661 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u662 : truth profile.values (Atom.cut 1 4 27) = false :=
    forceHead (sat_cut_left profile.values 1 4 27) (fun tail => stripKnown (tail) u69)
  have u950 : truth profile.values (Atom.cut 2 2 17) = false :=
    forceHead (sat_cut_left profile.values 2 2 17) (fun tail => stripKnown (tail) inv131)
  have u951 : truth profile.values (Atom.cut 2 1 18) = false :=
    forceHead (sat_cut_left profile.values 2 1 18) (fun tail => stripKnown (tail) inv130)
  have u952 : truth profile.values (Atom.pool 2 19) = false :=
    forceHead (sat_pool profile.values 2 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u949) u950) u951)
  have u1423 : truth profile.values (Atom.bad 2 0 19) = false :=
    forceHead (sat_bad_pool profile.values 2 0 19) (fun tail => stripKnown (tail) u952)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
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
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) inv130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) inv130)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 22 40) inv507) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 22 40) inv507) (fun tail => tail)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = false :=
    forceHead (sat_bad_own profile.values 0 22 63) (fun tail => stripKnown (tail) u23)
  have u42 : truth profile.values (Atom.value 0 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 40 41 (by decide)) u41) (fun tail => tail)
  have u43 : truth profile.values (Atom.value 0 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 40 42 (by decide)) u41) (fun tail => tail)
  have u45 : truth profile.values (Atom.value 0 44) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 40 44 (by decide)) u41) (fun tail => tail)
  have u57 : truth profile.values (Atom.value 0 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 40 56 (by decide)) u41) (fun tail => tail)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 271) u2404) (fun tail => stripKnown (stripKnown (tail) u1778) u1777)
  have u1775 : truth profile.values (Atom.bad 0 41 63) = false :=
    forceHead (sat_bad_own profile.values 0 41 63) (fun tail => stripKnown (tail) u42)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    forceHead (sat_bad_own profile.values 0 42 63) (fun tail => stripKnown (tail) u43)
  have u2674 : truth profile.values (Atom.bad 0 44 63) = false :=
    forceHead (sat_bad_own profile.values 0 44 63) (fun tail => stripKnown (tail) u45)
  have u2758 : truth profile.values (Atom.bad 0 56 63) = false :=
    forceHead (sat_bad_own profile.values 0 56 63) (fun tail => stripKnown (tail) u57)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 63) u2405) (fun tail => tail)
  have u1776 : truth profile.values (Atom.bad 1 22 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 93) u1775) (fun tail => stripKnown (stripKnown (tail) u1777) u1778)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 91) u2474) (fun tail => stripKnown (stripKnown (tail) u1668) u1667)
  have u2675 : truth profile.values (Atom.bad 1 19 63) = true :=
    forceHead (stripKnown (stripKnown (step7931 profile) u1423) u2674) (fun tail => tail)
  have u2759 : truth profile.values (Atom.bad 1 7 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 13) u2758) (fun tail => stripKnown (stripKnown (tail) u1316) u1315)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 22 63) u1776) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 21 63) u2475) (fun tail => tail)
  have u84 : truth profile.values (Atom.value 1 19) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 19 63) u2675) (fun tail => tail)
  have u72 : truth profile.values (Atom.value 1 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 7 63) u2759) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u657 : truth profile.values (Atom.cut 1 9 22) = false :=
    forceHead (sat_cut_left profile.values 1 9 22) (fun tail => stripKnown (tail) u74)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u656 : truth profile.values (Atom.cut 1 10 21) = false :=
    forceHead (sat_cut_right profile.values 1 10 21) (fun tail => stripKnown (tail) u86)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 19 (by decide)) (fun tail => stripKnown (tail) u84)
  have u654 : truth profile.values (Atom.cut 1 12 19) = false :=
    forceHead (sat_cut_right profile.values 1 12 19) (fun tail => stripKnown (tail) u84)
  have u659 : truth profile.values (Atom.cut 1 7 24) = false :=
    forceHead (sat_cut_left profile.values 1 7 24) (fun tail => stripKnown (tail) u72)
  have u658 : truth profile.values (Atom.cut 1 8 23) = false :=
    forceHead (sat_cut_left profile.values 1 8 23) (fun tail => stripKnown (tail) u73)
  have u653 : truth profile.values (Atom.cut 1 13 18) = false :=
    forceHead (sat_cut_right profile.values 1 13 18) (fun tail => stripKnown (tail) u83)
  have u655 : truth profile.values (Atom.cut 1 11 20) = false :=
    forceHead (sat_cut_right profile.values 1 11 20) (fun tail => stripKnown (tail) u85)
  have u661 : truth profile.values (Atom.cut 1 5 26) = false :=
    forceHead (sat_cut_left profile.values 1 5 26) (fun tail => stripKnown (tail) u70)
  have u652 : truth profile.values (Atom.cut 1 14 17) = false :=
    forceHead (sat_cut_right profile.values 1 14 17) (fun tail => stripKnown (tail) u82)
  have u663 : truth profile.values (Atom.cut 1 3 28) = false :=
    forceHead (sat_cut_left profile.values 1 3 28) (fun tail => stripKnown (tail) u68)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7786 profile) u659) u660) u657) inv651) u654) u656) u652) u653) u658) inv666) u655) u663) u662) u661

theorem step8666 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 38), false), ((Atom.value 2 17), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv103 : truth profile.values (Atom.value 1 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 38), false)) (List.Mem.head _) h)
  have inv146 : truth profile.values (Atom.value 2 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 17), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (step8340 profile) (fun tail => tail)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (step8441 profile) (fun tail => tail)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (step8386 profile) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u3002 : truth profile.values (Atom.bad 0 16 25) = false :=
    forceHead (step8574 profile) (fun tail => tail)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (step8352 profile) (fun tail => tail)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (step8375 profile) (fun tail => tail)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (step8321 profile) (fun tail => tail)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (step8337 profile) (fun tail => tail)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (step8308 profile) (fun tail => tail)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (step8404 profile) (fun tail => tail)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (step8434 profile) (fun tail => tail)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (step8121 profile) (fun tail => tail)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    forceHead (step8107 profile) (fun tail => tail)
  have u1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    forceHead (step8161 profile) (fun tail => tail)
  have u1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    forceHead (step8134 profile) (fun tail => tail)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (step8397 profile) (fun tail => tail)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (step8368 profile) (fun tail => tail)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (step8317 profile) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (step8377 profile) (fun tail => tail)
  have u450 : truth profile.values (Atom.cut 0 16 41) = false :=
    forceHead (step8444 profile) (fun tail => tail)
  have u452 : truth profile.values (Atom.cut 0 8 49) = false :=
    forceHead (step8414 profile) (fun tail => tail)
  have u448 : truth profile.values (Atom.cut 0 24 33) = false :=
    forceHead (step8354 profile) (fun tail => tail)
  have u514 : truth profile.values (Atom.cut 0 8 54) = false :=
    forceHead (step8419 profile) (fun tail => tail)
  have u513 : truth profile.values (Atom.cut 0 10 52) = false :=
    forceHead (step8328 profile) (fun tail => tail)
  have u506 : truth profile.values (Atom.cut 0 24 38) = false :=
    forceHead (step8359 profile) (fun tail => tail)
  have u505 : truth profile.values (Atom.cut 0 26 36) = false :=
    forceHead (step8311 profile) (fun tail => tail)
  have u510 : truth profile.values (Atom.cut 0 16 46) = false :=
    forceHead (step8449 profile) (fun tail => tail)
  have u509 : truth profile.values (Atom.cut 0 18 44) = false :=
    forceHead (step8344 profile) (fun tail => tail)
  have u517 : truth profile.values (Atom.cut 0 2 60) = false :=
    forceHead (step8390 profile) (fun tail => tail)
  have u1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    forceHead (step8216 profile) (fun tail => tail)
  have u1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    forceHead (step8127 profile) (fun tail => tail)
  have u2783 : truth profile.values (Atom.bad 0 8 56) = false :=
    forceHead (step8581 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    forceHead (sat_cut_left profile.values 2 17 40) (fun tail => stripKnown (tail) inv146)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_left profile.values 2 17 34) (fun tail => stripKnown (tail) inv146)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_right profile.values 2 10 17) (fun tail => stripKnown (tail) inv146)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (step8662 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_left profile.values 1 6 9) (fun tail => stripKnown (tail) u71)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step8661 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u1772 : truth profile.values (Atom.bad 1 6 38) = false :=
    forceHead (sat_bad_pool profile.values 1 6 38) (fun tail => stripKnown (tail) u684)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) u7)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) u33)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u3003 : truth profile.values (Atom.bad 0 16 54) = false :=
    forceHead (sat_bad_pool profile.values 0 16 54) (fun tail => stripKnown (tail) u426)
  have u503 : truth profile.values (Atom.cut 0 30 32) = false :=
    forceHead (sat_cut_right profile.values 0 30 32) (fun tail => stripKnown (tail) u33)
  have u447 : truth profile.values (Atom.cut 0 25 32) = false :=
    forceHead (sat_cut_right profile.values 0 25 32) (fun tail => stripKnown (tail) u33)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u515 : truth profile.values (Atom.cut 0 6 56) = false :=
    forceHead (sat_cut_left profile.values 0 6 56) (fun tail => stripKnown (tail) u7)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_left profile.values 0 6 25) (fun tail => stripKnown (tail) u7)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) u7)
  have u516 : truth profile.values (Atom.cut 0 4 58) = false :=
    forceHead (sat_cut_left profile.values 0 4 58) (fun tail => stripKnown (tail) u5)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u508 : truth profile.values (Atom.cut 0 20 42) = false :=
    forceHead (sat_cut_left profile.values 0 20 42) (fun tail => stripKnown (tail) u21)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_right profile.values 0 11 20) (fun tail => stripKnown (tail) u21)
  have u512 : truth profile.values (Atom.cut 0 12 50) = false :=
    forceHead (sat_cut_left profile.values 0 12 50) (fun tail => stripKnown (tail) u13)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) u13)
  have u504 : truth profile.values (Atom.cut 0 28 34) = false :=
    forceHead (sat_cut_left profile.values 0 28 34) (fun tail => stripKnown (tail) u29)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_right profile.values 0 3 28) (fun tail => stripKnown (tail) u29)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1774 : truth profile.values (Atom.bad 2 32 38) = false :=
    forceHead (sat_bad_pool profile.values 2 32 38) (fun tail => stripKnown (tail) u1042)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) inv131)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u3070 : truth profile.values (Atom.bad 2 9 25) = false :=
    forceHead (sat_bad_pool profile.values 2 9 25) (fun tail => stripKnown (tail) u976)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    forceHead (sat_cut_left profile.values 2 1 56) (fun tail => stripKnown (tail) inv130)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) inv130)
  have u1766 : truth profile.values (Atom.bad 1 38 63) = false :=
    forceHead (sat_bad_own profile.values 1 38 63) (fun tail => stripKnown (tail) inv103)
  have u1797 : truth profile.values (Atom.bad 1 38 47) = false :=
    forceHead (sat_bad_own profile.values 1 38 47) (fun tail => stripKnown (tail) inv103)
  have u1798 : truth profile.values (Atom.bad 1 38 54) = false :=
    forceHead (sat_bad_own profile.values 1 38 54) (fun tail => stripKnown (tail) inv103)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 255) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1766) u1767) u1768)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 473) u3009) u3008) u1766) (fun tail => tail)
  have u3069 : truth profile.values (Atom.bad 2 9 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 311) u3003) u3002) u1798) u1797) u3070) (fun tail => tail)
  have u26 : truth profile.values (Atom.value 0 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 25 63) u1765) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 25 63) u3075) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 9 47) u3069) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 25 (by decide)) (fun tail => stripKnown (tail) u154)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u451 : truth profile.values (Atom.cut 0 9 48) = false :=
    forceHead (sat_cut_left profile.values 0 9 48) (fun tail => stripKnown (tail) u10)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_right profile.values 0 14 17) (fun tail => stripKnown (tail) u18)
  have u449 : truth profile.values (Atom.cut 0 17 40) = false :=
    forceHead (sat_cut_left profile.values 0 17 40) (fun tail => stripKnown (tail) u18)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_right profile.values 2 3 24) (fun tail => stripKnown (tail) u153)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_right profile.values 2 5 24) (fun tail => stripKnown (tail) u153)
  have u1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    forceHead (sat_cut_left profile.values 2 24 33) (fun tail => stripKnown (tail) u153)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u453 : truth profile.values (Atom.cut 0 1 56) = false :=
    forceHead (sat_cut_left profile.values 0 1 56) (fun tail => stripKnown (tail) u2)
  have u308 : truth profile.values (Atom.pool 0 31) = false :=
    forceHead (sat_pool profile.values 0 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (stripKnown (stripKnown (step7817 profile) u982) u983) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u985) u987) u986)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) u995) u999) u993) u997) (fun tail => tail)
  have u1170 : truth profile.values (Atom.pool 2 57) = false :=
    forceHead (stripKnown (step7835 profile) u1165) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1166) u1163) u1164) u1169) u1167)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) u222) u223) u224) u225) u226) u227)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u454 : truth profile.values (Atom.pool 0 57) = false :=
    forceHead (sat_pool profile.values 0 57) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u447) u448) u449) u450) u451) u452) u453)
  have u1769 : truth profile.values (Atom.bad 0 25 31) = false :=
    forceHead (sat_bad_pool profile.values 0 25 31) (fun tail => stripKnown (tail) u308)
  have u3081 : truth profile.values (Atom.bad 2 1 27) = false :=
    forceHead (sat_bad_pool profile.values 2 1 27) (fun tail => stripKnown (tail) u988)
  have u3104 : truth profile.values (Atom.bad 2 1 29) = false :=
    forceHead (sat_bad_pool profile.values 2 1 29) (fun tail => stripKnown (tail) u1000)
  have u1773 : truth profile.values (Atom.bad 2 32 57) = false :=
    forceHead (sat_bad_pool profile.values 2 32 57) (fun tail => stripKnown (tail) u1170)
  have u2782 : truth profile.values (Atom.bad 0 8 15) = false :=
    forceHead (sat_bad_pool profile.values 0 8 15) (fun tail => stripKnown (tail) u228)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u1770 : truth profile.values (Atom.bad 0 25 57) = false :=
    forceHead (sat_bad_pool profile.values 0 25 57) (fun tail => stripKnown (tail) u454)
  have u1771 : truth profile.values (Atom.bad 1 6 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 498) u1769) u1770) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1772) u1773) u1774)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u666 : truth profile.values (Atom.pool 1 31) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 6 31) u1771) (fun tail => tail)
  have u651 : truth profile.values (Atom.cut 1 15 16) = false :=
    forceHead (sat_cut_right profile.values 1 15 16) (fun tail => stripKnown (tail) u81)
  have u518 : truth profile.values (Atom.pool 0 62) = true :=
    forceHead (step8664 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3104) u3081) u1117) inv131) inv130)
  have u507 : truth profile.values (Atom.cut 0 22 40) = false :=
    forceHead (step8665 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u651) u666) inv131) inv130)
  have u511 : truth profile.values (Atom.cut 0 14 48) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 62) u518) u503) u504) u505) u506) u507) u508) u509) u510) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u512) u513) u514) u515) u516) u517)
  have u49 : truth profile.values (Atom.value 0 48) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 14 48) u511) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 48 50 (by decide)) u49) (fun tail => tail)
  have u57 : truth profile.values (Atom.value 0 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 48 56 (by decide)) u49) (fun tail => tail)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    forceHead (sat_bad_own profile.values 0 50 63) (fun tail => stripKnown (tail) u51)
  have u2758 : truth profile.values (Atom.bad 0 56 63) = false :=
    forceHead (sat_bad_own profile.values 0 56 63) (fun tail => stripKnown (tail) u57)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (step8042 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1112) u2783) u2782) u2494) u1340)
  have u2759 : truth profile.values (Atom.bad 1 7 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 13) u2758) (fun tail => stripKnown (stripKnown (tail) u1316) u1315)
  have u579 : truth profile.values (Atom.cut 1 7 8) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step8297 profile) u49) u580) u70) (fun tail => tail)
  have u72 : truth profile.values (Atom.value 1 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 7 63) u2759) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 7 8) u579) u72

theorem step8667 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 48), false), ((Atom.bad 0 8 15), true), ((Atom.cut 1 6 9), true), ((Atom.bad 2 0 7), true)] := by
  classical
  by_contra hfalse
  have inv49 : truth profile.values (Atom.value 0 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 48), false)) (List.Mem.head _) h)
  have inv2782 : truth profile.values (Atom.bad 0 8 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv580 : truth profile.values (Atom.cut 1 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 7), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    forceHead (step8216 profile) (fun tail => tail)
  have u1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    forceHead (step8127 profile) (fun tail => tail)
  have u2783 : truth profile.values (Atom.bad 0 8 56) = false :=
    forceHead (step8581 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 48 50 (by decide)) inv49) (fun tail => tail)
  have u57 : truth profile.values (Atom.value 0 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 48 56 (by decide)) inv49) (fun tail => tail)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    forceHead (sat_bad_own profile.values 0 50 63) (fun tail => stripKnown (tail) u51)
  have u2758 : truth profile.values (Atom.bad 0 56 63) = false :=
    forceHead (sat_bad_own profile.values 0 56 63) (fun tail => stripKnown (tail) u57)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (step8042 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1112) u2783) inv2782) u2494) u1340)
  have u2759 : truth profile.values (Atom.bad 1 7 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 13) u2758) (fun tail => stripKnown (stripKnown (tail) u1316) inv1315)
  have u579 : truth profile.values (Atom.cut 1 7 8) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step8297 profile) inv49) inv580) u70) (fun tail => tail)
  have u72 : truth profile.values (Atom.value 1 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 7 63) u2759) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 7 8) u579) u72

theorem step8668 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 41), true), ((Atom.cut 1 10 48), true), ((Atom.cut 1 16 42), true), ((Atom.cut 1 24 34), true), ((Atom.pool 1 58), false)] := by
  classical
  by_contra hfalse
  have inv106 : truth profile.values (Atom.value 1 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 41), true)) (List.Mem.head _) h)
  have inv817 : truth profile.values (Atom.cut 1 10 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 48), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv816 : truth profile.values (Atom.cut 1 16 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv814 : truth profile.values (Atom.cut 1 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 41 (by decide)) (fun tail => stripKnown (tail) inv106)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 41 (by decide)) (fun tail => stripKnown (tail) inv106)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_right profile.values 1 18 40) (fun tail => stripKnown (tail) u105)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7804 profile) inv817) inv820) u818) inv814) u813) u815) inv816

theorem step8669 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 17), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv146 : truth profile.values (Atom.value 2 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 17), true)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8395 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (step8410 profile) (fun tail => tail)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (step8397 profile) (fun tail => tail)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (step8368 profile) (fun tail => tail)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (step8317 profile) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (step8377 profile) (fun tail => tail)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (step8623 profile) (fun tail => tail)
  have u2906 : truth profile.values (Atom.bad 0 4 22) = false :=
    forceHead (step8603 profile) (fun tail => tail)
  have u514 : truth profile.values (Atom.cut 0 8 54) = false :=
    forceHead (step8419 profile) (fun tail => tail)
  have u513 : truth profile.values (Atom.cut 0 10 52) = false :=
    forceHead (step8328 profile) (fun tail => tail)
  have u506 : truth profile.values (Atom.cut 0 24 38) = false :=
    forceHead (step8359 profile) (fun tail => tail)
  have u505 : truth profile.values (Atom.cut 0 26 36) = false :=
    forceHead (step8311 profile) (fun tail => tail)
  have u510 : truth profile.values (Atom.cut 0 16 46) = false :=
    forceHead (step8449 profile) (fun tail => tail)
  have u509 : truth profile.values (Atom.cut 0 18 44) = false :=
    forceHead (step8344 profile) (fun tail => tail)
  have u517 : truth profile.values (Atom.cut 0 2 60) = false :=
    forceHead (step8390 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (step8662 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u580 : truth profile.values (Atom.cut 1 6 9) = false :=
    forceHead (sat_cut_left profile.values 1 6 9) (fun tail => stripKnown (tail) u71)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (step8660 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step8645 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u503 : truth profile.values (Atom.cut 0 30 32) = false :=
    forceHead (sat_cut_right profile.values 0 30 32) (fun tail => stripKnown (tail) u33)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) u33)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u515 : truth profile.values (Atom.cut 0 6 56) = false :=
    forceHead (sat_cut_left profile.values 0 6 56) (fun tail => stripKnown (tail) u7)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) u7)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_right profile.values 0 1 12) (fun tail => stripKnown (tail) u13)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2889 : truth profile.values (Atom.bad 0 12 13) = false :=
    forceHead (sat_bad_pool profile.values 0 12 13) (fun tail => stripKnown (tail) u216)
  have u516 : truth profile.values (Atom.cut 0 4 58) = false :=
    forceHead (sat_cut_left profile.values 0 4 58) (fun tail => stripKnown (tail) u5)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u508 : truth profile.values (Atom.cut 0 20 42) = false :=
    forceHead (sat_cut_left profile.values 0 20 42) (fun tail => stripKnown (tail) u21)
  have u512 : truth profile.values (Atom.cut 0 12 50) = false :=
    forceHead (sat_cut_left profile.values 0 12 50) (fun tail => stripKnown (tail) u13)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_left profile.values 0 12 33) (fun tail => stripKnown (tail) u13)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) u13)
  have u504 : truth profile.values (Atom.cut 0 28 34) = false :=
    forceHead (sat_cut_left profile.values 0 28 34) (fun tail => stripKnown (tail) u29)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_left profile.values 2 2 20) (fun tail => stripKnown (tail) inv131)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (step7813 profile) (fun tail => stripKnown (stripKnown (tail) u959) u961)
  have u2194 : truth profile.values (Atom.bad 2 18 22) = false :=
    forceHead (sat_bad_pool profile.values 2 18 22) (fun tail => stripKnown (tail) u962)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) inv130)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_left profile.values 2 17 34) (fun tail => stripKnown (tail) inv146)
  have u103 : truth profile.values (Atom.value 1 38) = false :=
    forceHead (step8666 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv146) inv131) inv130)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 38 (by decide)) (fun tail => stripKnown (tail) u103)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_right profile.values 1 24 34) (fun tail => stripKnown (tail) u99)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7473 profile) (fun tail => stripKnown (stripKnown (tail) u820) u99)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    forceHead (sat_bad_own profile.values 1 50 51) (fun tail => stripKnown (tail) u115)
  have u2041 : truth profile.values (Atom.bad 1 50 62) = false :=
    forceHead (sat_bad_own profile.values 1 50 62) (fun tail => stripKnown (tail) u115)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (step7873 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u1634)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_left profile.values 0 9 36) (fun tail => stripKnown (tail) u10)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u357) u358) u359) u360) u361) u362) u363)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) u222) u223) u224) u225) u226) u227)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2905 : truth profile.values (Atom.bad 0 4 45) = false :=
    forceHead (sat_bad_pool profile.values 0 4 45) (fun tail => stripKnown (tail) u364)
  have u2782 : truth profile.values (Atom.bad 0 8 15) = false :=
    forceHead (sat_bad_pool profile.values 0 8 15) (fun tail => stripKnown (tail) u228)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (step8004 profile) (fun tail => stripKnown (stripKnown (tail) u2801) u2802)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_right profile.values 1 10 48) (fun tail => stripKnown (tail) u113)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (step8667 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2782) u580) u1315)
  have u511 : truth profile.values (Atom.cut 0 14 48) = false :=
    forceHead (sat_cut_right profile.values 0 14 48) (fun tail => stripKnown (tail) u49)
  have u106 : truth profile.values (Atom.value 1 41) = true :=
    forceHead (step8668 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u817) u816) u814) u820)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = false :=
    forceHead (sat_bad_own profile.values 1 41 63) (fun tail => stripKnown (tail) u106)
  have u2600 : truth profile.values (Atom.bad 1 41 59) = false :=
    forceHead (sat_bad_own profile.values 1 41 59) (fun tail => stripKnown (tail) u106)
  have u2601 : truth profile.values (Atom.bad 1 41 45) = false :=
    forceHead (sat_bad_own profile.values 1 41 45) (fun tail => stripKnown (tail) u106)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 271) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2405) u1778) u1777)
  have u2193 : truth profile.values (Atom.bad 2 18 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 439) u2905) u2906) u2601) u2600) u2194) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 22 63) u2404) (fun tail => tail)
  have u147 : truth profile.values (Atom.value 2 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 18 59) u2193) (fun tail => tail)
  have u507 : truth profile.values (Atom.cut 0 22 40) = false :=
    forceHead (sat_cut_left profile.values 0 22 40) (fun tail => stripKnown (tail) u23)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_left profile.values 2 18 33) (fun tail => stripKnown (tail) u147)
  have u518 : truth profile.values (Atom.pool 0 62) = false :=
    forceHead (sat_pool profile.values 0 62) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u503) u504) u505) u506) u507) u508) u509) u510) u511) u512) u513) u514) u515) u516) u517)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u2890 : truth profile.values (Atom.bad 0 12 62) = false :=
    forceHead (sat_bad_pool profile.values 0 12 62) (fun tail => stripKnown (tail) u518)
  have u3097 : truth profile.values (Atom.bad 2 1 51) = false :=
    forceHead (sat_bad_pool profile.values 2 1 51) (fun tail => stripKnown (tail) u1122)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7990 profile) u2890) u2889) u2041) u2040) u3097

theorem step8670 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.head _) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (step8487 profile) (fun tail => tail)
  have u2865 : truth profile.values (Atom.bad 0 0 19) = false :=
    forceHead (step8595 profile) (fun tail => tail)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u354 : truth profile.values (Atom.cut 0 8 36) = false :=
    forceHead (step8409 profile) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = true :=
    forceHead (step8643 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 28 63) u2668) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u353 : truth profile.values (Atom.cut 0 12 32) = false :=
    forceHead (sat_cut_left profile.values 0 12 32) (fun tail => stripKnown (tail) u13)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (stripKnown (step7378 profile) u21) (fun tail => tail)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u355 : truth profile.values (Atom.cut 0 4 40) = false :=
    forceHead (sat_cut_left profile.values 0 4 40) (fun tail => stripKnown (tail) u5)
  have u356 : truth profile.values (Atom.pool 0 44) = false :=
    forceHead (sat_pool profile.values 0 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u353) u354) u355)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    forceHead (sat_bad_pool profile.values 0 0 21) (fun tail => stripKnown (tail) u242)
  have u2866 : truth profile.values (Atom.bad 0 0 44) = false :=
    forceHead (sat_bad_pool profile.values 0 0 44) (fun tail => stripKnown (tail) u356)
  have u2901 : truth profile.values (Atom.bad 0 4 29) = false :=
    forceHead (sat_bad_pool profile.values 0 4 29) (fun tail => stripKnown (tail) u284)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (step8644 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u2902 : truth profile.values (Atom.bad 0 4 38) = false :=
    forceHead (sat_bad_pool profile.values 0 4 38) (fun tail => stripKnown (tail) u326)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (step8660 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step8661 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (step7789 profile) (fun tail => stripKnown (stripKnown (tail) u681) u682)
  have u1915 : truth profile.values (Atom.bad 1 34 38) = false :=
    forceHead (sat_bad_pool profile.values 1 34 38) (fun tail => stripKnown (tail) u684)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (step8669 profile) (fun tail => stripKnown (stripKnown (tail) inv131) inv130)
  have u148 : truth profile.values (Atom.value 2 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 19 (by decide)) u146) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 21 (by decide)) u146) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 25 (by decide)) u146) (fun tail => tail)
  have u3189 : truth profile.values (Atom.bad 2 19 63) = false :=
    forceHead (sat_bad_own profile.values 2 19 63) (fun tail => stripKnown (tail) u148)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u3127 : truth profile.values (Atom.bad 2 25 59) = false :=
    forceHead (sat_bad_own profile.values 2 25 59) (fun tail => stripKnown (tail) u154)
  have u3128 : truth profile.values (Atom.bad 2 25 29) = false :=
    forceHead (sat_bad_own profile.values 2 25 29) (fun tail => stripKnown (tail) u154)
  have u1422 : truth profile.values (Atom.bad 1 44 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 449) u2866) u2865) (fun tail => stripKnown (tail) u3189)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) u2972) (fun tail => stripKnown (tail) u3143)
  have u1914 : truth profile.values (Atom.bad 1 34 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 464) u2902) u2901) u1915) (fun tail => stripKnown (stripKnown (tail) u3128) u3127)
  have u109 : truth profile.values (Atom.value 1 44) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 44 63) u1422) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 59) u1914) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 44 (by decide)) (fun tail => stripKnown (tail) u109)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 44 (by decide)) (fun tail => stripKnown (tail) u109)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_right profile.values 1 16 42) (fun tail => stripKnown (tail) u107)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_right profile.values 1 24 34) (fun tail => stripKnown (tail) u99)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_right profile.values 1 18 40) (fun tail => stripKnown (tail) u105)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_left profile.values 1 10 48) (fun tail => stripKnown (tail) u75)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7804 profile) u817) u820) u818) u814) u813) u815) u816

theorem step8671 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 2), false)] := by
  classical
  by_contra hfalse
  have inv131 : truth profile.values (Atom.value 2 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), false)) (List.Mem.head _) h)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (step8364 profile) (fun tail => tail)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8395 profile) (fun tail => tail)
  have u239 : truth profile.values (Atom.cut 0 5 16) = false :=
    forceHead (step8426 profile) (fun tail => tail)
  have u2979 : truth profile.values (Atom.bad 0 0 58) = false :=
    forceHead (step8522 profile) (fun tail => tail)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (step8585 profile) (fun tail => tail)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (step8507 profile) (fun tail => tail)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (step8487 profile) (fun tail => tail)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (step8537 profile) (fun tail => tail)
  have u2847 : truth profile.values (Atom.bad 0 0 27) = false :=
    forceHead (step8620 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (step8236 profile) (fun tail => tail)
  have u2932 : truth profile.values (Atom.bad 0 24 58) = false :=
    forceHead (step8516 profile) (fun tail => tail)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 3 (by decide)) inv131) (fun tail => tail)
  have u135 : truth profile.values (Atom.value 2 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 6 (by decide)) inv131) (fun tail => tail)
  have u139 : truth profile.values (Atom.value 2 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 10 (by decide)) inv131) (fun tail => tail)
  have u147 : truth profile.values (Atom.value 2 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 18 (by decide)) inv131) (fun tail => tail)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 2 34 (by decide)) inv131) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 7 (by decide)) u132) (fun tail => tail)
  have u140 : truth profile.values (Atom.value 2 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 11 (by decide)) u132) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 35 (by decide)) u132) (fun tail => tail)
  have u143 : truth profile.values (Atom.value 2 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 6 14 (by decide)) u135) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 10 26 (by decide)) u139) (fun tail => tail)
  have u171 : truth profile.values (Atom.value 2 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 10 42 (by decide)) u139) (fun tail => tail)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 18 50 (by decide)) u147) (fun tail => tail)
  have u2121 : truth profile.values (Atom.bad 2 34 39) = false :=
    forceHead (sat_bad_own profile.values 2 34 39) (fun tail => stripKnown (tail) u163)
  have u2122 : truth profile.values (Atom.bad 2 34 58) = false :=
    forceHead (sat_bad_own profile.values 2 34 58) (fun tail => stripKnown (tail) u163)
  have u3225 : truth profile.values (Atom.bad 2 7 63) = false :=
    forceHead (sat_bad_own profile.values 2 7 63) (fun tail => stripKnown (tail) u136)
  have u156 : truth profile.values (Atom.value 2 27) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 11 27 (by decide)) u140) (fun tail => tail)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u159 : truth profile.values (Atom.value 2 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 30 (by decide)) u143) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 26 58 (by decide)) u155) (fun tail => tail)
  have u2144 : truth profile.values (Atom.bad 2 42 63) = false :=
    forceHead (sat_bad_own profile.values 2 42 63) (fun tail => stripKnown (tail) u171)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u3221 : truth profile.values (Atom.bad 2 27 63) = false :=
    forceHead (sat_bad_own profile.values 2 27 63) (fun tail => stripKnown (tail) u156)
  have u2367 : truth profile.values (Atom.bad 2 30 63) = false :=
    forceHead (sat_bad_own profile.values 2 30 63) (fun tail => stripKnown (tail) u159)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7765 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u2166)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u195 : truth profile.values (Atom.cut 0 1 4) = false :=
    forceHead (sat_cut_left profile.values 0 1 4) (fun tail => stripKnown (tail) u2)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_left profile.values 0 1 6) (fun tail => stripKnown (tail) u2)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u241 : truth profile.values (Atom.cut 0 1 20) = false :=
    forceHead (sat_cut_left profile.values 0 1 20) (fun tail => stripKnown (tail) u2)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) u2)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) u5)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u240 : truth profile.values (Atom.cut 0 4 17) = false :=
    forceHead (sat_cut_left profile.values 0 4 17) (fun tail => stripKnown (tail) u5)
  have u317 : truth profile.values (Atom.cut 0 4 32) = false :=
    forceHead (sat_cut_left profile.values 0 4 32) (fun tail => stripKnown (tail) u5)
  have u196 : truth profile.values (Atom.pool 0 5) = false :=
    forceHead (sat_pool profile.values 0 5) (fun tail => stripKnown (tail) u195)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (sat_pool profile.values 0 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u239) u240) u241)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u318 : truth profile.values (Atom.pool 0 36) = false :=
    forceHead (sat_pool profile.values 0 36) (fun tail => stripKnown (tail) u317)
  have u2978 : truth profile.values (Atom.bad 0 0 5) = false :=
    forceHead (sat_bad_pool profile.values 0 0 5) (fun tail => stripKnown (tail) u196)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    forceHead (sat_bad_pool profile.values 0 0 7) (fun tail => stripKnown (tail) u202)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    forceHead (sat_bad_pool profile.values 0 0 21) (fun tail => stripKnown (tail) u242)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    forceHead (sat_bad_pool profile.values 0 0 33) (fun tail => stripKnown (tail) u310)
  have u2848 : truth profile.values (Atom.bad 0 0 36) = false :=
    forceHead (sat_bad_pool profile.values 0 0 36) (fun tail => stripKnown (tail) u318)
  have u2467 : truth profile.values (Atom.bad 1 5 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 718) u2978) u2979) (fun tail => stripKnown (tail) u2166)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 377) u2819) u2818) (fun tail => stripKnown (tail) u3225)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 691) u2960) u2961) (fun tail => stripKnown (tail) u2098)
  have u2475 : truth profile.values (Atom.bad 1 21 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 637) u2972) u2973) (fun tail => stripKnown (tail) u2144)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 484) u3030) u3031) (fun tail => stripKnown (tail) u2367)
  have u1376 : truth profile.values (Atom.bad 1 36 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 476) u2848) u2847) (fun tail => stripKnown (tail) u3221)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 5 63) u2467) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 13 63) u2495) (fun tail => tail)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 21 63) u2475) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 36 63) u1376) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_left profile.values 1 5 24) (fun tail => stripKnown (tail) u70)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_left profile.values 1 5 34) (fun tail => stripKnown (tail) u70)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_left profile.values 1 13 16) (fun tail => stripKnown (tail) u78)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_right profile.values 1 8 21) (fun tail => stripKnown (tail) u86)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_left profile.values 1 4 25) (fun tail => stripKnown (tail) u69)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_left profile.values 1 9 20) (fun tail => stripKnown (tail) u74)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_left profile.values 1 12 17) (fun tail => stripKnown (tail) u77)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (stripKnown (step7784 profile) u639) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u638) u637) u636) u640)
  have u2548 : truth profile.values (Atom.bad 1 5 39) = false :=
    forceHead (sat_bad_pool profile.values 1 5 39) (fun tail => stripKnown (tail) u692)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (step7798 profile) (fun tail => stripKnown (stripKnown (tail) u753) u754)
  have u2549 : truth profile.values (Atom.bad 1 5 29) = false :=
    forceHead (sat_bad_pool profile.values 1 5 29) (fun tail => stripKnown (tail) u642)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u2931 : truth profile.values (Atom.bad 0 24 29) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 502) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2932) u2549) u2548) u2122) u2121)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (step7759 profile) u77) u2097) u1606) (fun tail => stripKnown (stripKnown (tail) u3182) u2098)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 24 29) u2931) u284

theorem step8697 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.head _) h)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (step8671 profile) (fun tail => tail)
  exact stripKnown (stripKnown (step8670 profile) u131) inv130

theorem step8703 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 3), true)] := by
  classical
  by_contra hfalse
  have inv132 : truth profile.values (Atom.value 2 3) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 3), true)) (List.Mem.head _) h)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (step8697 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 2 1 3 (by decide)) u130) inv132

theorem step8707 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 33), true)] := by
  classical
  by_contra hfalse
  have inv162 : truth profile.values (Atom.value 2 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), true)) (List.Mem.head _) h)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (step8697 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 2 1 33 (by decide)) u130) inv162

theorem step8734 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 49), true)] := by
  classical
  by_contra hfalse
  have inv2343 : truth profile.values (Atom.bad 1 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 49), true)) (List.Mem.head _) h)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (step8697 profile) (fun tail => tail)
  exact stripKnown (stripKnown (step8625 profile) u130) inv2343

theorem step8768 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 35), true)] := by
  classical
  by_contra hfalse
  have inv164 : truth profile.values (Atom.value 2 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 35), true)) (List.Mem.head _) h)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (step8703 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 2 3 35 (by decide)) u132) inv164

end BinaryPMMS
