import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof03
import PMMS.Proof05
import PMMS.Proof06
import PMMS.Proof12
import PMMS.Proof13
import PMMS.Proof14
import PMMS.Proof15
import PMMS.Proof16
import PMMS.Proof17
import PMMS.Proof18
import PMMS.Proof19
import PMMS.Proof20

namespace BinaryPMMS

theorem step8239 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 21 32), false)] := by
  classical
  by_contra hfalse
  have inv769 : truth profile.values (Atom.cut 1 21 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 21 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 21 32) inv769) u97

theorem step8240 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 22 32), false)] := by
  classical
  by_contra hfalse
  have inv777 : truth profile.values (Atom.cut 1 22 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 22 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 22 32) inv777) u97

theorem step8241 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 23 32), false)] := by
  classical
  by_contra hfalse
  have inv785 : truth profile.values (Atom.cut 1 23 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 23 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 23 32) inv785) u97

theorem step8242 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 24 32), false)] := by
  classical
  by_contra hfalse
  have inv801 : truth profile.values (Atom.cut 1 24 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 24 32) inv801) u97

theorem step8243 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 25 32), false)] := by
  classical
  by_contra hfalse
  have inv805 : truth profile.values (Atom.cut 1 25 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 25 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 25 32) inv805) u97

theorem step8244 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 26 32), false)] := by
  classical
  by_contra hfalse
  have inv813 : truth profile.values (Atom.cut 1 26 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 26 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 26 32) inv813) u97

theorem step8245 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 27 32), false)] := by
  classical
  by_contra hfalse
  have inv821 : truth profile.values (Atom.cut 1 27 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 27 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 27 32) inv821) u97

theorem step8246 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 28 32), false)] := by
  classical
  by_contra hfalse
  have inv837 : truth profile.values (Atom.cut 1 28 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 28 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 28 32) inv837) u97

theorem step8247 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 29 32), false)] := by
  classical
  by_contra hfalse
  have inv845 : truth profile.values (Atom.cut 1 29 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 29 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 29 32) inv845) u97

theorem step8248 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 30 32), false)] := by
  classical
  by_contra hfalse
  have inv861 : truth profile.values (Atom.cut 1 30 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 30 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 30 32) inv861) u97

theorem step8250 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 35), false)] := by
  classical
  by_contra hfalse
  have inv674 : truth profile.values (Atom.pool 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 35), false)) (List.Mem.head _) h)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (step8221 profile) (fun tail => tail)
  exact stripKnown (stripKnown (step7787 profile) inv674) u671

theorem step8253 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 48), false)] := by
  classical
  by_contra hfalse
  have inv748 : truth profile.values (Atom.pool 1 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 48), false)) (List.Mem.head _) h)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (step8234 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 1 48) inv748) u747

theorem step8254 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 35), false)] := by
  classical
  by_contra hfalse
  have inv1606 : truth profile.values (Atom.bad 1 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 35), false)) (List.Mem.head _) h)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step8250 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 35) inv1606) u674

theorem step8255 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 32 35), false)] := by
  classical
  by_contra hfalse
  have inv1609 : truth profile.values (Atom.bad 1 32 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 32 35), false)) (List.Mem.head _) h)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step8250 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 32 35) inv1609) u674

theorem step8257 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 34 35), false)] := by
  classical
  by_contra hfalse
  have inv2058 : truth profile.values (Atom.bad 1 34 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 35), false)) (List.Mem.head _) h)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (step8250 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 34 35) inv2058) u674

theorem step8269 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 48), false)] := by
  classical
  by_contra hfalse
  have inv1294 : truth profile.values (Atom.bad 1 0 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 48), false)) (List.Mem.head _) h)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (step8253 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 48) inv1294) u748

theorem step8270 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 8), false), ((Atom.value 0 3), false), ((Atom.bad 0 58 63), true)] := by
  classical
  by_contra hfalse
  have inv9 : truth profile.values (Atom.value 0 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 8), false)) (List.Mem.head _) h)
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 58 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (step8230 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u695 : truth profile.values (Atom.cut 1 9 32) = false :=
    forceHead (step8227 profile) (fun tail => tail)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (step8124 profile) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) inv4) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) inv4) (fun tail => tail)
  have u1426 : truth profile.values (Atom.bad 0 19 51) = false :=
    forceHead (sat_bad_own profile.values 0 19 51) (fun tail => stripKnown (tail) u20)
  have u1425 : truth profile.values (Atom.bad 0 19 31) = false :=
    forceHead (sat_bad_own profile.values 0 19 31) (fun tail => stripKnown (tail) u20)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 11 (by decide)) inv4) (fun tail => tail)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u10 : truth profile.values (Atom.value 0 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 9 (by decide)) inv9) (fun tail => tail)
  have u11 : truth profile.values (Atom.value 0 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 10 (by decide)) inv9) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 12 (by decide)) inv9) (fun tail => tail)
  have u2935 : truth profile.values (Atom.bad 0 8 61) = false :=
    forceHead (sat_bad_own profile.values 0 8 61) (fun tail => stripKnown (tail) inv9)
  have u2936 : truth profile.values (Atom.bad 0 8 10) = false :=
    forceHead (sat_bad_own profile.values 0 8 10) (fun tail => stripKnown (tail) inv9)
  have u2996 : truth profile.values (Atom.bad 0 8 9) = false :=
    forceHead (sat_bad_own profile.values 0 8 9) (fun tail => stripKnown (tail) inv9)
  have u2997 : truth profile.values (Atom.bad 0 8 62) = false :=
    forceHead (sat_bad_own profile.values 0 8 62) (fun tail => stripKnown (tail) inv9)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 13 (by decide)) u10) (fun tail => tail)
  have u26 : truth profile.values (Atom.value 0 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 25 (by decide)) u10) (fun tail => tail)
  have u42 : truth profile.values (Atom.value 0 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 41 (by decide)) u10) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 10 14 (by decide)) u11) (fun tail => tail)
  have u43 : truth profile.values (Atom.value 0 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 10 42 (by decide)) u11) (fun tail => tail)
  have u2676 : truth profile.values (Atom.bad 0 12 63) = false :=
    forceHead (sat_bad_own profile.values 0 12 63) (fun tail => stripKnown (tail) u13)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (step8052 profile) u2997) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1392) u1389) u2935) u2936) u2996)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = false :=
    forceHead (sat_bad_own profile.values 0 13 63) (fun tail => stripKnown (tail) u14)
  have u58 : truth profile.values (Atom.value 0 57) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 25 57 (by decide)) u26) (fun tail => tail)
  have u1775 : truth profile.values (Atom.bad 0 41 63) = false :=
    forceHead (sat_bad_own profile.values 0 41 63) (fun tail => stripKnown (tail) u42)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    forceHead (sat_bad_own profile.values 0 14 63) (fun tail => stripKnown (tail) u15)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = false :=
    forceHead (sat_bad_own profile.values 0 42 63) (fun tail => stripKnown (tail) u43)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 36 (by decide)) (fun tail => stripKnown (tail) u101)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_right profile.values 1 8 36) (fun tail => stripKnown (tail) u101)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (stripKnown (step7873 profile) u1633) u1636) (fun tail => tail)
  have u1761 : truth profile.values (Atom.bad 0 57 63) = false :=
    forceHead (sat_bad_own profile.values 0 57 63) (fun tail => stripKnown (tail) u58)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = true :=
    forceHead (stripKnown (step7912 profile) u1809) (fun tail => stripKnown (tail) u2384)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_left profile.values 1 4 8) (fun tail => stripKnown (tail) u69)
  have u598 : truth profile.values (Atom.cut 1 4 17) = false :=
    forceHead (sat_cut_left profile.values 1 4 17) (fun tail => stripKnown (tail) u69)
  have u602 : truth profile.values (Atom.cut 1 4 18) = false :=
    forceHead (sat_cut_left profile.values 1 4 18) (fun tail => stripKnown (tail) u69)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_left profile.values 1 4 40) (fun tail => stripKnown (tail) u69)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 49 63) u2385) (fun tail => tail)
  have u570 : truth profile.values (Atom.pool 1 12) = false :=
    forceHead (sat_pool profile.values 1 12) (fun tail => stripKnown (tail) u569)
  have u1588 : truth profile.values (Atom.bad 1 32 44) = false :=
    forceHead (sat_bad_pool profile.values 1 32 44) (fun tail => stripKnown (tail) u714)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (stripKnown (step7526 profile) u115) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_right profile.values 1 8 49) (fun tail => stripKnown (tail) u114)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = false :=
    forceHead (sat_bad_pool profile.values 1 0 12) (fun tail => stripKnown (tail) u570)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_right profile.values 1 8 34) (fun tail => stripKnown (tail) u99)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7473 profile) u115) (fun tail => stripKnown (tail) u99)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_right profile.values 1 9 48) (fun tail => stripKnown (tail) u113)
  have u1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    forceHead (sat_bad_pool profile.values 1 0 51) (fun tail => stripKnown (tail) u764)
  have u1587 : truth profile.values (Atom.bad 1 32 51) = false :=
    forceHead (sat_bad_pool profile.values 1 32 51) (fun tail => stripKnown (tail) u764)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_left profile.values 1 17 40) (fun tail => stripKnown (tail) u82)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u696 : truth profile.values (Atom.cut 1 8 33) = false :=
    forceHead (sat_cut_right profile.values 1 8 33) (fun tail => stripKnown (tail) u98)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_right profile.values 1 24 33) (fun tail => stripKnown (tail) u98)
  have u597 : truth profile.values (Atom.cut 1 5 16) = false :=
    forceHead (sat_cut_right profile.values 1 5 16) (fun tail => stripKnown (tail) u81)
  have u601 : truth profile.values (Atom.cut 1 6 16) = false :=
    forceHead (sat_cut_right profile.values 1 6 16) (fun tail => stripKnown (tail) u81)
  have u613 : truth profile.values (Atom.cut 1 8 16) = false :=
    forceHead (sat_cut_right profile.values 1 8 16) (fun tail => stripKnown (tail) u81)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) u81)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (step7792 profile) (fun tail => stripKnown (stripKnown (tail) u699) u700)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = false :=
    forceHead (sat_bad_pool profile.values 1 0 58) (fun tail => stripKnown (tail) u820)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 656) u2676) u1585) u1584) (fun tail => tail)
  have u1589 : truth profile.values (Atom.bad 2 12 31) = true :=
    forceHead (step7869 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1425) u1588) u1587) u1426)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) u808) u809) u810) u805)
  have u698 : truth profile.values (Atom.pool 1 41) = false :=
    forceHead (step7791 profile) (fun tail => stripKnown (stripKnown (tail) u695) u696)
  have u600 : truth profile.values (Atom.pool 1 21) = false :=
    forceHead (stripKnown (step7778 profile) u597) (fun tail => stripKnown (tail) u598)
  have u604 : truth profile.values (Atom.pool 1 22) = false :=
    forceHead (step7779 profile) (fun tail => stripKnown (stripKnown (tail) u602) u601)
  have u614 : truth profile.values (Atom.pool 1 24) = false :=
    forceHead (sat_pool profile.values 1 24) (fun tail => stripKnown (tail) u613)
  have u1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    forceHead (sat_bad_pool profile.values 1 0 39) (fun tail => stripKnown (tail) u692)
  have u2143 : truth profile.values (Atom.bad 1 0 42) = false :=
    forceHead (sat_bad_pool profile.values 1 0 42) (fun tail => stripKnown (tail) u702)
  have u3133 : truth profile.values (Atom.bad 2 5 63) = true :=
    forceHead (stripKnown (stripKnown (step7981 profile) u2165) inv2466) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 51 63) u3192) (fun tail => tail)
  have u1024 : truth profile.values (Atom.pool 2 31) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 12 31) u1589) (fun tail => tail)
  have u2275 : truth profile.values (Atom.bad 1 0 57) = false :=
    forceHead (sat_bad_pool profile.values 1 0 57) (fun tail => stripKnown (tail) u812)
  have u2297 : truth profile.values (Atom.bad 1 0 41) = false :=
    forceHead (sat_bad_pool profile.values 1 0 41) (fun tail => stripKnown (tail) u698)
  have u2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    forceHead (sat_bad_pool profile.values 1 0 21) (fun tail => stripKnown (tail) u600)
  have u2298 : truth profile.values (Atom.bad 1 0 22) = false :=
    forceHead (sat_bad_pool profile.values 1 0 22) (fun tail => stripKnown (tail) u604)
  have u1363 : truth profile.values (Atom.bad 1 0 24) = false :=
    forceHead (sat_bad_pool profile.values 1 0 24) (fun tail => stripKnown (tail) u614)
  have u1364 : truth profile.values (Atom.bad 2 24 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 216) u1309) u1362) u1363) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 63) u3133) (fun tail => tail)
  have u148 : truth profile.values (Atom.value 2 19) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 19 51 (by decide)) (fun tail => stripKnown (tail) u180)
  have u2277 : truth profile.values (Atom.bad 2 6 63) = true :=
    forceHead (step7902 profile) (fun tail => stripKnown (stripKnown (tail) u1761) u2275)
  have u2299 : truth profile.values (Atom.bad 2 22 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 186) u1775) u2297) u2298) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 182) u2474) u2143) u2142) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 63) u1364) (fun tail => tail)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 17 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u147 : truth profile.values (Atom.value 2 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 18 19 (by decide)) (fun tail => stripKnown (tail) u148)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 6 63) u2277) (fun tail => tail)
  have u151 : truth profile.values (Atom.value 2 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 22 63) u2299) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 21 63) u3143) (fun tail => tail)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_right profile.values 2 7 24) (fun tail => stripKnown (tail) u153)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_right profile.values 2 14 17) (fun tail => stripKnown (tail) u146)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_right profile.values 2 13 18) (fun tail => stripKnown (tail) u147)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 22 (by decide)) (fun tail => stripKnown (tail) u151)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_right profile.values 2 9 22) (fun tail => stripKnown (tail) u151)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_right profile.values 2 10 21) (fun tail => stripKnown (tail) u150)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_right profile.values 2 11 20) (fun tail => stripKnown (tail) u149)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7820 profile) u1011) u1014) u1019) u1009) u1022) u1024) u1013) u1010) u1018) u1017) u1021) u1015) u1023

theorem step8271 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 9), false), ((Atom.value 1 4), true), ((Atom.value 1 16), true), ((Atom.value 0 7), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv10 : truth profile.values (Atom.value 0 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 9), false)) (List.Mem.head _) h)
  have inv69 : truth profile.values (Atom.value 1 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv81 : truth profile.values (Atom.value 1 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv8 : truth profile.values (Atom.value 0 7) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 7), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (step8240 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u1139 : truth profile.values (Atom.cut 2 6 48) = false :=
    forceHead (step8105 profile) (fun tail => tail)
  have u1135 : truth profile.values (Atom.cut 2 22 32) = false :=
    forceHead (step8158 profile) (fun tail => tail)
  have u1138 : truth profile.values (Atom.cut 2 16 38) = false :=
    forceHead (step8131 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) inv69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u782 : truth profile.values (Atom.cut 1 4 50) = false :=
    forceHead (sat_cut_left profile.values 1 4 50) (fun tail => stripKnown (tail) inv69)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) inv81)
  have u780 : truth profile.values (Atom.cut 1 16 38) = false :=
    forceHead (sat_cut_left profile.values 1 16 38) (fun tail => stripKnown (tail) inv81)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) inv81)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) inv8) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) inv8)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 58 (by decide)) inv27) (fun tail => tail)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 13 (by decide)) inv10) (fun tail => tail)
  have u1779 : truth profile.values (Atom.bad 0 9 63) = false :=
    forceHead (sat_bad_own profile.values 0 9 63) (fun tail => stripKnown (tail) inv10)
  have u1801 : truth profile.values (Atom.bad 0 9 15) = false :=
    forceHead (sat_bad_own profile.values 0 9 15) (fun tail => stripKnown (tail) inv10)
  have u1802 : truth profile.values (Atom.bad 0 9 57) = false :=
    forceHead (sat_bad_own profile.values 0 9 57) (fun tail => stripKnown (tail) inv10)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = false :=
    forceHead (sat_bad_own profile.values 0 13 63) (fun tail => stripKnown (tail) u14)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (stripKnown (step7873 profile) u1633) u1636) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_right profile.values 1 8 18) (fun tail => stripKnown (tail) u83)
  have u779 : truth profile.values (Atom.cut 1 18 36) = false :=
    forceHead (sat_cut_left profile.values 1 18 36) (fun tail => stripKnown (tail) u83)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7473 profile) u115) (fun tail => stripKnown (tail) u99)
  have u781 : truth profile.values (Atom.cut 1 6 48) = false :=
    forceHead (sat_cut_right profile.values 1 6 48) (fun tail => stripKnown (tail) u113)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_right profile.values 1 9 48) (fun tail => stripKnown (tail) u113)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7801 profile) u779) u781) u782) u778) u777) (fun tail => stripKnown (tail) u780)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = false :=
    forceHead (sat_bad_pool profile.values 1 0 58) (fun tail => stripKnown (tail) u820)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u2290 : truth profile.values (Atom.bad 1 48 54) = false :=
    forceHead (sat_bad_pool profile.values 1 48 54) (fun tail => stripKnown (tail) u784)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    forceHead (sat_bad_pool profile.values 1 0 54) (fun tail => stripKnown (tail) u784)
  have u3133 : truth profile.values (Atom.bad 2 5 63) = true :=
    forceHead (stripKnown (stripKnown (step7981 profile) u2165) u2466) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u2306 : truth profile.values (Atom.bad 2 54 63) = true :=
    forceHead (stripKnown (stripKnown (step7903 profile) u2305) u1779) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 63) u3133) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u183 : truth profile.values (Atom.value 2 54) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 54 63) u2306) (fun tail => tail)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_right profile.values 2 2 5) (fun tail => stripKnown (tail) u134)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_left profile.values 2 5 10) (fun tail => stripKnown (tail) u134)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u151 : truth profile.values (Atom.value 2 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 22 54 (by decide)) (fun tail => stripKnown (tail) u183)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 38 54 (by decide)) (fun tail => stripKnown (tail) u183)
  have u181 : truth profile.values (Atom.value 2 52) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 52 54 (by decide)) (fun tail => stripKnown (tail) u183)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) u130)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_left profile.values 2 1 14) (fun tail => stripKnown (tail) u130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1137 : truth profile.values (Atom.cut 2 18 36) = false :=
    forceHead (sat_cut_right profile.values 2 18 36) (fun tail => stripKnown (tail) u165)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 22 (by decide)) (fun tail => stripKnown (tail) u151)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 22 (by decide)) (fun tail => stripKnown (tail) u151)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step8014 profile) u167) (fun tail => tail)
  have u1141 : truth profile.values (Atom.cut 2 2 52) = false :=
    forceHead (sat_cut_right profile.values 2 2 52) (fun tail => stripKnown (tail) u181)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 6 (by decide)) (fun tail => stripKnown (tail) u135)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_left profile.values 2 6 9) (fun tail => stripKnown (tail) u135)
  have u1136 : truth profile.values (Atom.cut 2 20 34) = false :=
    forceHead (sat_cut_left profile.values 2 20 34) (fun tail => stripKnown (tail) u149)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 351) u1313) (fun tail => stripKnown (stripKnown (tail) u1315) u1316)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_left profile.values 2 2 13) (fun tail => stripKnown (tail) u131)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7811 profile) u939) u938) u943) u942) (fun tail => tail)
  have u1142 : truth profile.values (Atom.pool 2 54) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7832 profile) u1137) u1139) u1136) u1138) u1135) (fun tail => stripKnown (tail) u1141)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = true :=
    forceHead (stripKnown (step7844 profile) u1311) (fun tail => stripKnown (tail) u1309)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  have u2291 : truth profile.values (Atom.bad 2 6 15) = false :=
    forceHead (sat_bad_pool profile.values 2 6 15) (fun tail => stripKnown (tail) u944)
  have u2292 : truth profile.values (Atom.bad 2 6 54) = false :=
    forceHead (sat_bad_pool profile.values 2 6 54) (fun tail => stripKnown (tail) u1142)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 63) u1310) (fun tail => tail)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u2289 : truth profile.values (Atom.bad 1 48 57) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 348) u1802) u1801) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2290) u2291) u2292)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_left profile.values 1 24 33) (fun tail => stripKnown (tail) u89)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_right profile.values 1 17 40) (fun tail => stripKnown (tail) u105)
  have u812 : truth profile.values (Atom.pool 1 57) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 48 57) u2289) (fun tail => tail)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7803 profile) u806) u812) u807) u808) u809) u810) u805

theorem step8272 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 50), true), ((Atom.value 1 4), true), ((Atom.value 1 16), true), ((Atom.value 0 3), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv115 : truth profile.values (Atom.value 1 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 50), true)) (List.Mem.head _) h)
  have inv69 : truth profile.values (Atom.value 1 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv81 : truth profile.values (Atom.value 1 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (step8238 profile) (fun tail => tail)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (step8242 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    forceHead (step8164 profile) (fun tail => tail)
  have u1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    forceHead (step8137 profile) (fun tail => tail)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (step8230 profile) (fun tail => tail)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (step8246 profile) (fun tail => tail)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u861 : truth profile.values (Atom.cut 1 30 32) = false :=
    forceHead (step8248 profile) (fun tail => tail)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (step8123 profile) (fun tail => tail)
  have u1219 : truth profile.values (Atom.cut 2 30 32) = false :=
    forceHead (step8166 profile) (fun tail => tail)
  have u1227 : truth profile.values (Atom.cut 2 14 48) = false :=
    forceHead (step8111 profile) (fun tail => tail)
  have u1226 : truth profile.values (Atom.cut 2 16 46) = false :=
    forceHead (step8139 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (step8186 profile) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) inv4) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (step8271 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv69) inv81) u8) inv27)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_right profile.values 0 4 9) (fun tail => stripKnown (tail) u10)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 58 (by decide)) inv27) (fun tail => tail)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8270 profile) (fun tail => stripKnown (stripKnown (tail) inv4) u2466)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_right profile.values 0 5 8) (fun tail => stripKnown (tail) u9)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2039 : truth profile.values (Atom.bad 0 1 13) = false :=
    forceHead (sat_bad_pool profile.values 0 1 13) (fun tail => stripKnown (tail) u216)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) inv81)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_left profile.values 1 4 48) (fun tail => stripKnown (tail) inv69)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u765) u766) u767)
  have u1546 : truth profile.values (Atom.bad 1 0 52) = false :=
    forceHead (sat_bad_pool profile.values 1 0 52) (fun tail => stripKnown (tail) u768)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) inv69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_right profile.values 1 3 4) (fun tail => stripKnown (tail) inv69)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (step7772 profile) (fun tail => stripKnown (tail) u557)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    forceHead (sat_bad_pool profile.values 1 0 7) (fun tail => stripKnown (tail) u560)
  have u874 : truth profile.values (Atom.cut 1 4 58) = false :=
    forceHead (sat_cut_left profile.values 1 4 58) (fun tail => stripKnown (tail) inv69)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) inv69)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_left profile.values 1 4 40) (fun tail => stripKnown (tail) inv69)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_right profile.values 1 3 16) (fun tail => stripKnown (tail) inv81)
  have u594 : truth profile.values (Atom.pool 1 19) = false :=
    forceHead (step7777 profile) (fun tail => stripKnown (tail) u591)
  have u1591 : truth profile.values (Atom.bad 1 0 19) = false :=
    forceHead (sat_bad_pool profile.values 1 0 19) (fun tail => stripKnown (tail) u594)
  have u868 : truth profile.values (Atom.cut 1 16 46) = false :=
    forceHead (sat_cut_left profile.values 1 16 46) (fun tail => stripKnown (tail) inv81)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) inv81)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) inv81)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) inv81)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) inv81)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) inv4) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) inv4) (fun tail => tail)
  have u1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    forceHead (sat_bad_own profile.values 0 19 63) (fun tail => stripKnown (tail) u20)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 11 (by decide)) inv4) (fun tail => tail)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u1506 : truth profile.values (Atom.bad 0 3 27) = false :=
    forceHead (sat_bad_own profile.values 0 3 27) (fun tail => stripKnown (tail) inv4)
  have u1505 : truth profile.values (Atom.bad 0 3 39) = false :=
    forceHead (sat_bad_own profile.values 0 3 39) (fun tail => stripKnown (tail) inv4)
  have u1435 : truth profile.values (Atom.bad 0 3 63) = false :=
    forceHead (sat_bad_own profile.values 0 3 63) (fun tail => stripKnown (tail) inv4)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u870 : truth profile.values (Atom.cut 1 12 50) = false :=
    forceHead (sat_cut_right profile.values 1 12 50) (fun tail => stripKnown (tail) inv115)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (stripKnown (step7526 profile) inv115) (fun tail => tail)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_right profile.values 1 8 18) (fun tail => stripKnown (tail) u83)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_right profile.values 1 9 18) (fun tail => stripKnown (tail) u83)
  have u867 : truth profile.values (Atom.cut 1 18 44) = false :=
    forceHead (sat_cut_left profile.values 1 18 44) (fun tail => stripKnown (tail) u83)
  have u862 : truth profile.values (Atom.cut 1 28 34) = false :=
    forceHead (sat_cut_right profile.values 1 28 34) (fun tail => stripKnown (tail) u99)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7473 profile) inv115) (fun tail => stripKnown (tail) u99)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_right profile.values 1 8 48) (fun tail => stripKnown (tail) u113)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_right profile.values 1 12 48) (fun tail => stripKnown (tail) u113)
  have u869 : truth profile.values (Atom.cut 1 14 48) = false :=
    forceHead (sat_cut_right profile.values 1 14 48) (fun tail => stripKnown (tail) u113)
  have u2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    forceHead (sat_bad_pool profile.values 1 50 51) (fun tail => stripKnown (tail) u764)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = false :=
    forceHead (sat_bad_pool profile.values 1 0 58) (fun tail => stripKnown (tail) u820)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u3133 : truth profile.values (Atom.bad 2 5 63) = true :=
    forceHead (stripKnown (stripKnown (step7981 profile) u2165) u2466) (fun tail => tail)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = false :=
    forceHead (sat_bad_pool profile.values 1 0 56) (fun tail => stripKnown (tail) u804)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 63) u3133) (fun tail => tail)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 702) u1313) u1369) u1370) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_right profile.values 2 2 5) (fun tail => stripKnown (tail) u134)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u185 : truth profile.values (Atom.value 2 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 56 63) u1371) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_right profile.values 2 2 37) (fun tail => stripKnown (tail) u166)
  have u909 : truth profile.values (Atom.cut 2 1 2) = false :=
    forceHead (sat_cut_left profile.values 2 1 2) (fun tail => stripKnown (tail) u130)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) u130)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u1231 : truth profile.values (Atom.cut 2 6 56) = false :=
    forceHead (sat_cut_right profile.values 2 6 56) (fun tail => stripKnown (tail) u185)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_right profile.values 2 2 33) (fun tail => stripKnown (tail) u162)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_right profile.values 2 3 36) (fun tail => stripKnown (tail) u165)
  have u1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    forceHead (sat_cut_right profile.values 2 24 36) (fun tail => stripKnown (tail) u165)
  have u1221 : truth profile.values (Atom.cut 2 26 36) = false :=
    forceHead (sat_cut_right profile.values 2 26 36) (fun tail => stripKnown (tail) u165)
  have u910 : truth profile.values (Atom.pool 2 3) = false :=
    forceHead (sat_pool profile.values 2 3) (fun tail => stripKnown (tail) u909)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_right profile.values 2 2 24) (fun tail => stripKnown (tail) u153)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_right profile.values 2 6 24) (fun tail => stripKnown (tail) u153)
  have u1222 : truth profile.values (Atom.cut 2 24 38) = false :=
    forceHead (sat_cut_left profile.values 2 24 38) (fun tail => stripKnown (tail) u153)
  have u1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    forceHead (sat_cut_right profile.values 2 20 40) (fun tail => stripKnown (tail) u169)
  have u1223 : truth profile.values (Atom.cut 2 22 40) = false :=
    forceHead (sat_cut_right profile.values 2 22 40) (fun tail => stripKnown (tail) u169)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u1437 : truth profile.values (Atom.bad 2 0 3) = false :=
    forceHead (sat_bad_pool profile.values 2 0 3) (fun tail => stripKnown (tail) u910)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 351) u1313) (fun tail => stripKnown (stripKnown (tail) u1315) u1316)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1202 : truth profile.values (Atom.pool 2 60) = false :=
    forceHead (step7838 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1197) u1198) u1196) u1195)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u1570 : truth profile.values (Atom.bad 2 36 39) = false :=
    forceHead (sat_bad_pool profile.values 2 36 39) (fun tail => stripKnown (tail) u1050)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1438 : truth profile.values (Atom.bad 2 0 60) = false :=
    forceHead (sat_bad_pool profile.values 2 0 60) (fun tail => stripKnown (tail) u1202)
  have u1571 : truth profile.values (Atom.bad 2 36 60) = false :=
    forceHead (sat_bad_pool profile.values 2 36 60) (fun tail => stripKnown (tail) u1202)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = true :=
    forceHead (stripKnown (step7855 profile) u1433) (fun tail => stripKnown (tail) u1431)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u873 : truth profile.values (Atom.cut 1 6 56) = false :=
    forceHead (sat_cut_right profile.values 1 6 56) (fun tail => stripKnown (tail) u121)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u1436 : truth profile.values (Atom.bad 1 60 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 360) u1435) (fun tail => stripKnown (stripKnown (tail) u1437) u1438)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 28 63) u1432) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_right profile.values 1 3 24) (fun tail => stripKnown (tail) u89)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u864 : truth profile.values (Atom.cut 1 24 38) = false :=
    forceHead (sat_cut_left profile.values 1 24 38) (fun tail => stripKnown (tail) u89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_right profile.values 1 20 40) (fun tail => stripKnown (tail) u105)
  have u865 : truth profile.values (Atom.cut 1 22 40) = false :=
    forceHead (sat_cut_right profile.values 1 22 40) (fun tail => stripKnown (tail) u105)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u125 : truth profile.values (Atom.value 1 60) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 60 63) u1436) (fun tail => tail)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_right profile.values 1 3 8) (fun tail => stripKnown (tail) u73)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_left profile.values 1 8 36) (fun tail => stripKnown (tail) u73)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u872 : truth profile.values (Atom.cut 1 8 54) = false :=
    forceHead (sat_cut_left profile.values 1 8 54) (fun tail => stripKnown (tail) u73)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u117 : truth profile.values (Atom.value 1 52) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 52 60 (by decide)) (fun tail => stripKnown (tail) u125)
  have u866 : truth profile.values (Atom.cut 1 20 42) = false :=
    forceHead (sat_cut_left profile.values 1 20 42) (fun tail => stripKnown (tail) u85)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (step7773 profile) (fun tail => stripKnown (tail) u565)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) u1607) (fun tail => tail)
  have u863 : truth profile.values (Atom.cut 1 26 36) = false :=
    forceHead (sat_cut_right profile.values 1 26 36) (fun tail => stripKnown (tail) u101)
  have u871 : truth profile.values (Atom.cut 1 10 52) = false :=
    forceHead (sat_cut_right profile.values 1 10 52) (fun tail => stripKnown (tail) u117)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7807 profile) u873) u867) u865) u862) u866) u864) u868) u863) u861) u874) u869) u870) u871) u872) (fun tail => tail)
  have u1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    forceHead (sat_bad_pool profile.values 1 0 11) (fun tail => stripKnown (tail) u568)
  have u1592 : truth profile.values (Atom.bad 1 0 44) = false :=
    forceHead (sat_bad_pool profile.values 1 0 44) (fun tail => stripKnown (tail) u714)
  have u1569 : truth profile.values (Atom.bad 1 24 60) = false :=
    forceHead (sat_bad_pool profile.values 1 24 60) (fun tail => stripKnown (tail) u844)
  have u1614 : truth profile.values (Atom.bad 1 0 60) = false :=
    forceHead (sat_bad_pool profile.values 1 0 60) (fun tail => stripKnown (tail) u844)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 28 63) u1608) (fun tail => tail)
  have u2041 : truth profile.values (Atom.bad 1 50 62) = false :=
    forceHead (sat_bad_pool profile.values 1 50 62) (fun tail => stripKnown (tail) u876)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 666) u1389) u1545) u1546) (fun tail => tail)
  have u1593 : truth profile.values (Atom.bad 2 44 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 558) u1421) u1591) u1592) (fun tail => tail)
  have u1568 : truth profile.values (Atom.bad 1 24 27) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 612) u1506) u1505) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1569) u1570) u1571)
  have u1615 : truth profile.values (Atom.bad 2 60 63) = true :=
    forceHead (stripKnown (stripKnown (step7871 profile) u1435) u1614) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_right profile.values 2 2 28) (fun tail => stripKnown (tail) u157)
  have u1220 : truth profile.values (Atom.cut 2 28 34) = false :=
    forceHead (sat_cut_left profile.values 2 28 34) (fun tail => stripKnown (tail) u157)
  have u181 : truth profile.values (Atom.value 2 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 52 63) u1547) (fun tail => tail)
  have u173 : truth profile.values (Atom.value 2 44) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 44 63) u1593) (fun tail => tail)
  have u630 : truth profile.values (Atom.pool 1 27) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 24 27) u1568) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 60 63) u1615) (fun tail => tail)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_right profile.values 2 10 20) (fun tail => stripKnown (tail) u149)
  have u1224 : truth profile.values (Atom.cut 2 20 42) = false :=
    forceHead (sat_cut_left profile.values 2 20 42) (fun tail => stripKnown (tail) u149)
  have u1229 : truth profile.values (Atom.cut 2 10 52) = false :=
    forceHead (sat_cut_right profile.values 2 10 52) (fun tail => stripKnown (tail) u181)
  have u1225 : truth profile.values (Atom.cut 2 18 44) = false :=
    forceHead (sat_cut_right profile.values 2 18 44) (fun tail => stripKnown (tail) u173)
  have u624 : truth profile.values (Atom.cut 1 10 17) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step7783 profile) u630) u627) u625) (fun tail => stripKnown (stripKnown (tail) u626) u623)
  have u1233 : truth profile.values (Atom.cut 2 2 60) = false :=
    forceHead (sat_cut_right profile.values 2 2 60) (fun tail => stripKnown (tail) u189)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (step7819 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1003) u1005) u1001) u1007)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 10 17) u624) (fun tail => tail)
  have u1234 : truth profile.values (Atom.pool 2 62) = false :=
    forceHead (stripKnown (step7840 profile) u1221) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1220) u1233) u1223) u1224) u1222) u1226) u1229) u1225) u1227) u1231) u1219)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 14 (by decide)) u75) (fun tail => tail)
  have u2043 : truth profile.values (Atom.bad 2 12 62) = false :=
    forceHead (sat_bad_pool profile.values 2 12 62) (fun tail => stripKnown (tail) u1234)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 14 30 (by decide)) u79) (fun tail => tail)
  have u1808 : truth profile.values (Atom.bad 1 14 63) = false :=
    forceHead (sat_bad_own profile.values 1 14 63) (fun tail => stripKnown (tail) u79)
  have u2038 : truth profile.values (Atom.bad 0 1 51) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step7889 profile) u2043) u2041) u2040) (fun tail => stripKnown (tail) u2039)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u1807 : truth profile.values (Atom.bad 0 49 63) = true :=
    forceHead (stripKnown (stripKnown (step7881 profile) u1809) u1808) (fun tail => tail)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 1 51) u2038) (fun tail => tail)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) u1824)
  have u50 : truth profile.values (Atom.value 0 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 49 63) u1807) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7328 profile) u50) u406) u34

theorem step8273 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 5), true), ((Atom.value 2 1), true), ((Atom.value 1 4), true), ((Atom.value 1 16), true), ((Atom.value 0 3), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv134 : truth profile.values (Atom.value 2 5) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 5), true)) (List.Mem.head _) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv69 : truth profile.values (Atom.value 1 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv81 : truth profile.values (Atom.value 1 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (step8238 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (step8242 profile) (fun tail => tail)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (step8230 profile) (fun tail => tail)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (step8246 profile) (fun tail => tail)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (step8123 profile) (fun tail => tail)
  have u1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    forceHead (step8164 profile) (fun tail => tail)
  have u1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    forceHead (step8137 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    forceHead (step8162 profile) (fun tail => tail)
  have u1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    forceHead (step8108 profile) (fun tail => tail)
  have u1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    forceHead (step8135 profile) (fun tail => tail)
  have u1219 : truth profile.values (Atom.cut 2 30 32) = false :=
    forceHead (step8166 profile) (fun tail => tail)
  have u1227 : truth profile.values (Atom.cut 2 14 48) = false :=
    forceHead (step8111 profile) (fun tail => tail)
  have u1226 : truth profile.values (Atom.cut 2 16 46) = false :=
    forceHead (step8139 profile) (fun tail => tail)
  have u1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    forceHead (step8107 profile) (fun tail => tail)
  have u1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    forceHead (step8161 profile) (fun tail => tail)
  have u1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    forceHead (step8134 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (step8186 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u861 : truth profile.values (Atom.cut 1 30 32) = false :=
    forceHead (step8248 profile) (fun tail => tail)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u909 : truth profile.values (Atom.cut 2 1 2) = false :=
    forceHead (sat_cut_left profile.values 2 1 2) (fun tail => stripKnown (tail) inv130)
  have u910 : truth profile.values (Atom.pool 2 3) = false :=
    forceHead (sat_pool profile.values 2 3) (fun tail => stripKnown (tail) u909)
  have u1437 : truth profile.values (Atom.bad 2 0 3) = false :=
    forceHead (sat_bad_pool profile.values 2 0 3) (fun tail => stripKnown (tail) u910)
  have u1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    forceHead (sat_cut_left profile.values 2 1 56) (fun tail => stripKnown (tail) inv130)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step8272 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv69) inv81) inv4) inv27)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (step7873 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u1634)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) inv4) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (step8271 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv69) inv81) u8) inv27)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_left profile.values 0 9 36) (fun tail => stripKnown (tail) u10)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 58 (by decide)) inv27) (fun tail => tail)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8270 profile) (fun tail => stripKnown (stripKnown (tail) inv4) u2466)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (sat_cut_left profile.values 0 8 37) (fun tail => stripKnown (tail) u9)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_left profile.values 0 13 32) (fun tail => stripKnown (tail) u14)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_left profile.values 0 12 33) (fun tail => stripKnown (tail) u13)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u357) u358) u359) u360) u361) u362) u363)
  have u2045 : truth profile.values (Atom.bad 0 1 45) = false :=
    forceHead (sat_bad_pool profile.values 0 1 45) (fun tail => stripKnown (tail) u364)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_left profile.values 0 13 16) (fun tail => stripKnown (tail) u14)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_left profile.values 0 5 24) (fun tail => stripKnown (tail) u6)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_left profile.values 0 9 20) (fun tail => stripKnown (tail) u10)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2931 : truth profile.values (Atom.bad 0 24 29) = false :=
    forceHead (sat_bad_pool profile.values 0 24 29) (fun tail => stripKnown (tail) u284)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_left profile.values 0 1 6) (fun tail => stripKnown (tail) u2)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) u5)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (sat_cut_right profile.values 0 2 5) (fun tail => stripKnown (tail) u6)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u2462 : truth profile.values (Atom.bad 0 6 7) = false :=
    forceHead (sat_bad_pool profile.values 0 6 7) (fun tail => stripKnown (tail) u202)
  have u235 : truth profile.values (Atom.cut 0 1 18) = false :=
    forceHead (sat_cut_left profile.values 0 1 18) (fun tail => stripKnown (tail) u2)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) inv81)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_left profile.values 1 4 48) (fun tail => stripKnown (tail) inv69)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u765) u766) u767)
  have u1546 : truth profile.values (Atom.bad 1 0 52) = false :=
    forceHead (sat_bad_pool profile.values 1 0 52) (fun tail => stripKnown (tail) u768)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) inv69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_right profile.values 1 3 4) (fun tail => stripKnown (tail) inv69)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (step7772 profile) (fun tail => stripKnown (tail) u557)
  have u2464 : truth profile.values (Atom.bad 1 1 7) = false :=
    forceHead (sat_bad_pool profile.values 1 1 7) (fun tail => stripKnown (tail) u560)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    forceHead (sat_bad_pool profile.values 1 0 7) (fun tail => stripKnown (tail) u560)
  have u874 : truth profile.values (Atom.cut 1 4 58) = false :=
    forceHead (sat_cut_left profile.values 1 4 58) (fun tail => stripKnown (tail) inv69)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) inv69)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_left profile.values 1 4 40) (fun tail => stripKnown (tail) inv69)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) inv69)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_right profile.values 1 3 16) (fun tail => stripKnown (tail) inv81)
  have u594 : truth profile.values (Atom.pool 1 19) = false :=
    forceHead (step7777 profile) (fun tail => stripKnown (tail) u591)
  have u2046 : truth profile.values (Atom.bad 1 18 19) = false :=
    forceHead (sat_bad_pool profile.values 1 18 19) (fun tail => stripKnown (tail) u594)
  have u1591 : truth profile.values (Atom.bad 1 0 19) = false :=
    forceHead (sat_bad_pool profile.values 1 0 19) (fun tail => stripKnown (tail) u594)
  have u868 : truth profile.values (Atom.cut 1 16 46) = false :=
    forceHead (sat_cut_left profile.values 1 16 46) (fun tail => stripKnown (tail) inv81)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) inv81)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) inv81)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) inv81)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) inv81)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) inv81)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) inv4) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) inv4) (fun tail => tail)
  have u1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    forceHead (sat_bad_own profile.values 0 19 63) (fun tail => stripKnown (tail) u20)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 11 (by decide)) inv4) (fun tail => tail)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u1435 : truth profile.values (Atom.bad 0 3 63) = false :=
    forceHead (sat_bad_own profile.values 0 3 63) (fun tail => stripKnown (tail) inv4)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 30 (by decide)) inv27) (fun tail => tail)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_right profile.values 2 2 5) (fun tail => stripKnown (tail) inv134)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) inv134)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) inv134)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) inv134)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 351) u1313) (fun tail => stripKnown (stripKnown (tail) u1315) u1316)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u873 : truth profile.values (Atom.cut 1 6 56) = false :=
    forceHead (sat_cut_right profile.values 1 6 56) (fun tail => stripKnown (tail) u121)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_left profile.values 1 24 33) (fun tail => stripKnown (tail) u89)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_left profile.values 1 24 34) (fun tail => stripKnown (tail) u89)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u864 : truth profile.values (Atom.cut 1 24 38) = false :=
    forceHead (sat_cut_left profile.values 1 24 38) (fun tail => stripKnown (tail) u89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_right profile.values 1 17 40) (fun tail => stripKnown (tail) u105)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_right profile.values 1 18 40) (fun tail => stripKnown (tail) u105)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_right profile.values 1 20 40) (fun tail => stripKnown (tail) u105)
  have u865 : truth profile.values (Atom.cut 1 22 40) = false :=
    forceHead (sat_cut_right profile.values 1 22 40) (fun tail => stripKnown (tail) u105)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_right profile.values 1 8 48) (fun tail => stripKnown (tail) u113)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_right profile.values 1 9 48) (fun tail => stripKnown (tail) u113)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_right profile.values 1 10 48) (fun tail => stripKnown (tail) u113)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_right profile.values 1 12 48) (fun tail => stripKnown (tail) u113)
  have u869 : truth profile.values (Atom.cut 1 14 48) = false :=
    forceHead (sat_cut_right profile.values 1 14 48) (fun tail => stripKnown (tail) u113)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_right profile.values 1 3 8) (fun tail => stripKnown (tail) u73)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_left profile.values 1 8 36) (fun tail => stripKnown (tail) u73)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u872 : truth profile.values (Atom.cut 1 8 54) = false :=
    forceHead (sat_cut_left profile.values 1 8 54) (fun tail => stripKnown (tail) u73)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) u808) u809) u810) u805)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7804 profile) u817) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u818) u814) u813) u815) u816)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (step7773 profile) (fun tail => stripKnown (tail) u565)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) u1607) (fun tail => tail)
  have u2465 : truth profile.values (Atom.bad 1 1 57) = false :=
    forceHead (sat_bad_pool profile.values 1 1 57) (fun tail => stripKnown (tail) u812)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    forceHead (sat_bad_pool profile.values 1 34 58) (fun tail => stripKnown (tail) u820)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = false :=
    forceHead (sat_bad_pool profile.values 1 0 56) (fun tail => stripKnown (tail) u804)
  have u1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    forceHead (sat_bad_pool profile.values 1 0 11) (fun tail => stripKnown (tail) u568)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = false :=
    forceHead (sat_bad_pool profile.values 1 0 26) (fun tail => stripKnown (tail) u622)
  have u1592 : truth profile.values (Atom.bad 1 0 44) = false :=
    forceHead (sat_bad_pool profile.values 1 0 44) (fun tail => stripKnown (tail) u714)
  have u1614 : truth profile.values (Atom.bad 1 0 60) = false :=
    forceHead (sat_bad_pool profile.values 1 0 60) (fun tail => stripKnown (tail) u844)
  have u157 : truth profile.values (Atom.value 2 28) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 28 63) u1608) (fun tail => tail)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 702) u1313) u1369) u1370) (fun tail => tail)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 666) u1389) u1545) u1546) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) u2158) u2157) (fun tail => tail)
  have u1593 : truth profile.values (Atom.bad 2 44 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 558) u1421) u1591) u1592) (fun tail => tail)
  have u1615 : truth profile.values (Atom.bad 2 60 63) = true :=
    forceHead (stripKnown (stripKnown (step7871 profile) u1435) u1614) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 20 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 24 28 (by decide)) (fun tail => stripKnown (tail) u157)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_right profile.values 2 2 28) (fun tail => stripKnown (tail) u157)
  have u1220 : truth profile.values (Atom.cut 2 28 34) = false :=
    forceHead (sat_cut_left profile.values 2 28 34) (fun tail => stripKnown (tail) u157)
  have u185 : truth profile.values (Atom.value 2 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 56 63) u1371) (fun tail => tail)
  have u181 : truth profile.values (Atom.value 2 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 52 63) u1547) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 63) u3136) (fun tail => tail)
  have u173 : truth profile.values (Atom.value 2 44) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 44 63) u1593) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 60 63) u1615) (fun tail => tail)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_right profile.values 2 9 20) (fun tail => stripKnown (tail) u149)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_right profile.values 2 10 20) (fun tail => stripKnown (tail) u149)
  have u1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    forceHead (sat_cut_left profile.values 2 20 40) (fun tail => stripKnown (tail) u149)
  have u1224 : truth profile.values (Atom.cut 2 20 42) = false :=
    forceHead (sat_cut_left profile.values 2 20 42) (fun tail => stripKnown (tail) u149)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_right profile.values 2 2 24) (fun tail => stripKnown (tail) u153)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_right profile.values 2 6 24) (fun tail => stripKnown (tail) u153)
  have u1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    forceHead (sat_cut_left profile.values 2 24 33) (fun tail => stripKnown (tail) u153)
  have u1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    forceHead (sat_cut_left profile.values 2 24 34) (fun tail => stripKnown (tail) u153)
  have u1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    forceHead (sat_cut_left profile.values 2 24 36) (fun tail => stripKnown (tail) u153)
  have u1222 : truth profile.values (Atom.cut 2 24 38) = false :=
    forceHead (sat_cut_left profile.values 2 24 38) (fun tail => stripKnown (tail) u153)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    forceHead (sat_cut_right profile.values 2 2 56) (fun tail => stripKnown (tail) u185)
  have u1231 : truth profile.values (Atom.cut 2 6 56) = false :=
    forceHead (sat_cut_right profile.values 2 6 56) (fun tail => stripKnown (tail) u185)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 52 (by decide)) (fun tail => stripKnown (tail) u181)
  have u1229 : truth profile.values (Atom.cut 2 10 52) = false :=
    forceHead (sat_cut_right profile.values 2 10 52) (fun tail => stripKnown (tail) u181)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_right profile.values 2 2 37) (fun tail => stripKnown (tail) u166)
  have u1225 : truth profile.values (Atom.cut 2 18 44) = false :=
    forceHead (sat_cut_right profile.values 2 18 44) (fun tail => stripKnown (tail) u173)
  have u1233 : truth profile.values (Atom.cut 2 2 60) = false :=
    forceHead (sat_cut_right profile.values 2 2 60) (fun tail => stripKnown (tail) u189)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) u995) u999) u993) u997) (fun tail => tail)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (step7819 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1003) u1005) u1001) u1007)
  have u1202 : truth profile.values (Atom.pool 2 60) = false :=
    forceHead (step7838 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1197) u1198) u1196) u1195)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    forceHead (sat_cut_right profile.values 2 17 40) (fun tail => stripKnown (tail) u169)
  have u1173 : truth profile.values (Atom.cut 2 18 40) = false :=
    forceHead (sat_cut_right profile.values 2 18 40) (fun tail => stripKnown (tail) u169)
  have u1223 : truth profile.values (Atom.cut 2 22 40) = false :=
    forceHead (sat_cut_right profile.values 2 22 40) (fun tail => stripKnown (tail) u169)
  have u1178 : truth profile.values (Atom.pool 2 58) = false :=
    forceHead (stripKnown (step7836 profile) u1173) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1172) u1174) u1177) u1175) u1171)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_right profile.values 2 3 36) (fun tail => stripKnown (tail) u165)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_right profile.values 2 9 36) (fun tail => stripKnown (tail) u165)
  have u1221 : truth profile.values (Atom.cut 2 26 36) = false :=
    forceHead (sat_cut_right profile.values 2 26 36) (fun tail => stripKnown (tail) u165)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1234 : truth profile.values (Atom.pool 2 62) = false :=
    forceHead (stripKnown (step7840 profile) u1221) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1220) u1233) u1223) u1224) u1222) u1226) u1229) u1225) u1227) u1231) u1219)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (sat_bad_pool profile.values 2 5 29) (fun tail => stripKnown (tail) u1000)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u1438 : truth profile.values (Atom.bad 2 0 60) = false :=
    forceHead (sat_bad_pool profile.values 2 0 60) (fun tail => stripKnown (tail) u1202)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1170 : truth profile.values (Atom.pool 2 57) = false :=
    forceHead (stripKnown (step7835 profile) u1165) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1166) u1163) u1164) u1169) u1167)
  have u1682 : truth profile.values (Atom.bad 2 0 58) = false :=
    forceHead (sat_bad_pool profile.values 2 0 58) (fun tail => stripKnown (tail) u1178)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u1905 : truth profile.values (Atom.bad 2 56 62) = false :=
    forceHead (sat_bad_pool profile.values 2 56 62) (fun tail => stripKnown (tail) u1234)
  have u2049 : truth profile.values (Atom.bad 2 44 62) = false :=
    forceHead (sat_bad_pool profile.values 2 44 62) (fun tail => stripKnown (tail) u1234)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 244) u2376) (fun tail => stripKnown (stripKnown (tail) u1824) u1823)
  have u1436 : truth profile.values (Atom.bad 1 60 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 360) u1435) (fun tail => stripKnown (stripKnown (tail) u1437) u1438)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u1904 : truth profile.values (Atom.bad 2 56 57) = false :=
    forceHead (sat_bad_pool profile.values 2 56 57) (fun tail => stripKnown (tail) u1170)
  have u2467 : truth profile.values (Atom.bad 1 5 63) = true :=
    forceHead (stripKnown (step7918 profile) u1682) (fun tail => stripKnown (tail) u2466)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    forceHead (sat_bad_pool profile.values 2 5 39) (fun tail => stripKnown (tail) u1050)
  have u2048 : truth profile.values (Atom.bad 2 44 45) = false :=
    forceHead (sat_bad_pool profile.values 2 44 45) (fun tail => stripKnown (tail) u1080)
  have u2463 : truth profile.values (Atom.bad 0 6 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 703) u2462) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2464) u2465) u1905) u1904)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u125 : truth profile.values (Atom.value 1 60) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 60 63) u1436) (fun tail => tail)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 5 63) u2467) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 6 62) u2463) (fun tail => tail)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 28 60 (by decide)) (fun tail => stripKnown (tail) u125)
  have u109 : truth profile.values (Atom.value 1 44) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 44 60 (by decide)) (fun tail => stripKnown (tail) u125)
  have u117 : truth profile.values (Atom.value 1 52) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 52 60 (by decide)) (fun tail => stripKnown (tail) u125)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_left profile.values 1 5 34) (fun tail => stripKnown (tail) u70)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 28 (by decide)) (fun tail => stripKnown (tail) u93)
  have u862 : truth profile.values (Atom.cut 1 28 34) = false :=
    forceHead (sat_cut_left profile.values 1 28 34) (fun tail => stripKnown (tail) u93)
  have u867 : truth profile.values (Atom.cut 1 18 44) = false :=
    forceHead (sat_cut_right profile.values 1 18 44) (fun tail => stripKnown (tail) u109)
  have u871 : truth profile.values (Atom.cut 1 10 52) = false :=
    forceHead (sat_cut_right profile.values 1 10 52) (fun tail => stripKnown (tail) u117)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u863 : truth profile.values (Atom.cut 1 26 36) = false :=
    forceHead (sat_cut_right profile.values 1 26 36) (fun tail => stripKnown (tail) u101)
  have u234 : truth profile.values (Atom.cut 0 2 17) = false :=
    forceHead (sat_cut_left profile.values 0 2 17) (fun tail => stripKnown (tail) u3)
  have u870 : truth profile.values (Atom.cut 1 12 50) = false :=
    forceHead (sat_cut_left profile.values 1 12 50) (fun tail => stripKnown (tail) u77)
  have u866 : truth profile.values (Atom.cut 1 20 42) = false :=
    forceHead (sat_cut_left profile.values 1 20 42) (fun tail => stripKnown (tail) u85)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7807 profile) u873) u867) u865) u862) u866) u864) u868) u863) u861) u874) u869) u870) u871) u872) (fun tail => tail)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (sat_bad_pool profile.values 1 34 39) (fun tail => stripKnown (tail) u692)
  have u2047 : truth profile.values (Atom.bad 1 18 62) = false :=
    forceHead (sat_bad_pool profile.values 1 18 62) (fun tail => stripKnown (tail) u876)
  have u2932 : truth profile.values (Atom.bad 0 24 58) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 266) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2931) u1752) u1751) u3154) u3153)
  have u2044 : truth profile.values (Atom.bad 0 1 19) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 642) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2045) u2046) u2047) u2048) u2049)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 24 58) u2932) (fun tail => tail)
  have u236 : truth profile.values (Atom.pool 0 19) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 1 19) u2044) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 24 (by decide)) (fun tail => stripKnown (tail) u25)
  have u233 : truth profile.values (Atom.cut 0 3 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 19) u236) (fun tail => stripKnown (stripKnown (tail) u234) u235)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 3 16) u233) u17

theorem step8274 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 1), true), ((Atom.value 1 4), true), ((Atom.value 1 16), true), ((Atom.value 0 3), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.head _) h)
  have inv69 : truth profile.values (Atom.value 1 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv81 : truth profile.values (Atom.value 1 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) inv69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) inv81)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) inv4) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) inv4) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (step8273 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv130) inv69) inv81) inv4) inv27)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 37 (by decide)) u134) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    forceHead (sat_bad_own profile.values 2 37 63) (fun tail => stripKnown (tail) u166)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) (fun tail => stripKnown (stripKnown (tail) u2157) u3136)
  have u622 : truth profile.values (Atom.pool 1 26) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 26) u2158) (fun tail => tail)
  have u620 : truth profile.values (Atom.cut 1 8 18) = true :=
    forceHead (stripKnown (stripKnown (step7782 profile) u622) u619) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 8 18) u620) (fun tail => tail)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 8 12 (by decide)) u73) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 8 24 (by decide)) u73) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step8080 profile) u77) u1031) u1431) u1809) u1029) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u180 : truth profile.values (Atom.value 2 51) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 51 63) u3192) (fun tail => tail)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (step7844 profile) (fun tail => stripKnown (stripKnown (tail) u1310) u1309)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step8016 profile) u180) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) u1050

theorem step8275 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 4), true), ((Atom.value 1 16), true), ((Atom.value 0 3), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv69 : truth profile.values (Atom.value 1 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), true)) (List.Mem.head _) h)
  have inv81 : truth profile.values (Atom.value 1 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u677 : truth profile.values (Atom.cut 1 5 32) = false :=
    forceHead (step8223 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u3035 : truth profile.values (Atom.bad 2 1 33) = false :=
    forceHead (step8188 profile) (fun tail => tail)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) inv81)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 58 (by decide)) inv27) (fun tail => tail)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8270 profile) (fun tail => stripKnown (stripKnown (tail) inv4) u2466)
  have u205 : truth profile.values (Atom.cut 0 2 8) = false :=
    forceHead (sat_cut_right profile.values 0 2 8) (fun tail => stripKnown (tail) u9)
  have u206 : truth profile.values (Atom.pool 0 10) = false :=
    forceHead (sat_pool profile.values 0 10) (fun tail => stripKnown (tail) u205)
  have u2539 : truth profile.values (Atom.bad 0 2 10) = false :=
    forceHead (sat_bad_pool profile.values 0 2 10) (fun tail => stripKnown (tail) u206)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) inv4) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 30 (by decide)) inv27) (fun tail => tail)
  have u63 : truth profile.values (Atom.value 0 62) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 30 62 (by decide)) u31) (fun tail => tail)
  have u2374 : truth profile.values (Atom.bad 0 62 63) = false :=
    forceHead (sat_bad_own profile.values 0 62 63) (fun tail => stripKnown (tail) u63)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u678 : truth profile.values (Atom.cut 1 4 33) = false :=
    forceHead (sat_cut_left profile.values 1 4 33) (fun tail => stripKnown (tail) inv69)
  have u680 : truth profile.values (Atom.pool 1 37) = false :=
    forceHead (step7788 profile) (fun tail => stripKnown (stripKnown (tail) u678) u677)
  have u2157 : truth profile.values (Atom.bad 1 0 37) = false :=
    forceHead (sat_bad_pool profile.values 1 0 37) (fun tail => stripKnown (tail) u680)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (step8271 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv69) inv81) u8) inv27)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) u2)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3028 : truth profile.values (Atom.bad 0 32 33) = false :=
    forceHead (sat_bad_pool profile.values 0 32 33) (fun tail => stripKnown (tail) u310)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step8272 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv69) inv81) inv4) inv27)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (step7873 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u1634)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_left profile.values 0 12 16) (fun tail => stripKnown (tail) u13)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) u5)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) u274) u275)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    forceHead (sat_bad_pool profile.values 0 0 28) (fun tail => stripKnown (tail) u276)
  have u130 : truth profile.values (Atom.value 2 1) = true :=
    forceHead (step8274 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv69) inv81) inv4) inv27)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) u130) (fun tail => tail)
  have u3033 : truth profile.values (Atom.bad 2 1 63) = false :=
    forceHead (sat_bad_own profile.values 2 1 63) (fun tail => stripKnown (tail) u130)
  have u3034 : truth profile.values (Atom.bad 2 1 31) = false :=
    forceHead (sat_bad_own profile.values 2 1 31) (fun tail => stripKnown (tail) u130)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 37 (by decide)) u134) (fun tail => tail)
  have u2372 : truth profile.values (Atom.bad 1 0 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 2) u2374) (fun tail => stripKnown (tail) u3033)
  have u182 : truth profile.values (Atom.value 2 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 21 53 (by decide)) u150) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    forceHead (sat_bad_own profile.values 2 37 63) (fun tail => stripKnown (tail) u166)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 62) u2372) (fun tail => tail)
  have u3163 : truth profile.values (Atom.bad 2 53 55) = false :=
    forceHead (sat_bad_own profile.values 2 53 55) (fun tail => stripKnown (tail) u182)
  have u3164 : truth profile.values (Atom.bad 2 53 61) = false :=
    forceHead (sat_bad_own profile.values 2 53 61) (fun tail => stripKnown (tail) u182)
  have u2158 : truth profile.values (Atom.bad 1 0 26) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 506) u2468) (fun tail => stripKnown (stripKnown (tail) u2157) u3136)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u622 : truth profile.values (Atom.pool 1 26) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 26) u2158) (fun tail => tail)
  have u1830 : truth profile.values (Atom.bad 1 30 31) = false :=
    forceHead (sat_bad_own profile.values 1 30 31) (fun tail => stripKnown (tail) u95)
  have u1831 : truth profile.values (Atom.bad 1 30 62) = false :=
    forceHead (sat_bad_own profile.values 1 30 62) (fun tail => stripKnown (tail) u95)
  have u620 : truth profile.values (Atom.cut 1 8 18) = true :=
    forceHead (stripKnown (stripKnown (step7782 profile) u622) u619) (fun tail => tail)
  have u3029 : truth profile.values (Atom.bad 0 32 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 122) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u3028) u1831) u1830) u3035) u3034)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 8 18) u620) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 62) u3029) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 8 24 (by decide)) u73) (fun tail => tail)
  have u2099 : truth profile.values (Atom.bad 1 8 61) = false :=
    forceHead (sat_bad_own profile.values 1 8 61) (fun tail => stripKnown (tail) u73)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step8026 profile) u89) u1309) u2870) (fun tail => tail)
  have u2538 : truth profile.values (Atom.bad 0 2 55) = true :=
    forceHead (step7984 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2099) u2539) u3163) u3164)
  have u316 : truth profile.values (Atom.pool 0 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 35) u2869) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 55) u2538) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 35) u316) u313) (fun tail => stripKnown (tail) u315)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 33) u314) u3

theorem step8276 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 4), false), ((Atom.value 0 3), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv69 : truth profile.values (Atom.value 1 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), false)) (List.Mem.head _) h)
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 58 (by decide)) inv27) (fun tail => tail)
  have u2559 : truth profile.values (Atom.bad 0 58 62) = false :=
    forceHead (sat_bad_own profile.values 0 58 62) (fun tail => stripKnown (tail) u59)
  have u2558 : truth profile.values (Atom.bad 0 58 59) = false :=
    forceHead (sat_bad_own profile.values 0 58 59) (fun tail => stripKnown (tail) u59)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u70 : truth profile.values (Atom.value 1 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 5 (by decide)) inv69) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 4 36 (by decide)) inv69) (fun tail => tail)
  have u2272 : truth profile.values (Atom.bad 1 4 62) = false :=
    forceHead (sat_bad_own profile.values 1 4 62) (fun tail => stripKnown (tail) inv69)
  have u102 : truth profile.values (Atom.value 1 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 5 37 (by decide)) u70) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (stripKnown (step7490 profile) u101) inv4) (fun tail => tail)
  have u3079 : truth profile.values (Atom.bad 2 1 59) = true :=
    forceHead (stripKnown (stripKnown (step7977 profile) u2559) u2272) (fun tail => stripKnown (tail) u2558)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = false :=
    forceHead (sat_bad_own profile.values 1 37 63) (fun tail => stripKnown (tail) u102)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_right profile.values 2 2 24) (fun tail => stripKnown (tail) u153)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 1 59) u3079) (fun tail => tail)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) u2469) u1678) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 37) u1677) u1038

theorem step8277 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 3), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.head _) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u59 : truth profile.values (Atom.value 0 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 26 58 (by decide)) inv27) (fun tail => tail)
  have u2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    forceHead (sat_bad_own profile.values 0 58 63) (fun tail => stripKnown (tail) u59)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) inv4) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8270 profile) (fun tail => stripKnown (stripKnown (tail) inv4) u2466)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (sat_cut_left profile.values 0 8 17) (fun tail => stripKnown (tail) u9)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step8276 profile) (fun tail => stripKnown (stripKnown (tail) inv4) inv27)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (stripKnown (step8275 profile) u69) (fun tail => stripKnown (stripKnown (tail) inv4) inv27)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 17 (by decide)) u81) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 18 (by decide)) u81) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 24 (by decide)) u81) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 25 (by decide)) u82) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 49 (by decide)) u82) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 18 50 (by decide)) u83) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = false :=
    forceHead (sat_bad_own profile.values 1 49 63) (fun tail => stripKnown (tail) u114)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (step7844 profile) (fun tail => stripKnown (stripKnown (tail) u1310) u1309)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = true :=
    forceHead (stripKnown (stripKnown (step7912 profile) u1809) u2385) (fun tail => tail)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (step7873 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u1634)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 14 63) u2384) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step8014 profile) (fun tail => stripKnown (tail) u1050)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (sat_cut_left profile.values 0 9 16) (fun tail => stripKnown (tail) u10)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (sat_cut_left profile.values 0 2 36) (fun tail => stripKnown (tail) u3)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_left profile.values 0 1 24) (fun tail => stripKnown (tail) u2)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (sat_pool profile.values 0 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u257) u258) u259)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (sat_bad_pool profile.values 0 0 25) (fun tail => stripKnown (tail) u260)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) u3009) u2411) u2284

theorem step8278 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 16), false), ((Atom.bad 0 0 35), true)] := by
  classical
  by_contra hfalse
  have inv81 : truth profile.values (Atom.value 1 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), false)) (List.Mem.head _) h)
  have inv2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 35), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 17 (by decide)) inv81) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 24 (by decide)) inv81) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 48 (by decide)) inv81) (fun tail => tail)
  have u114 : truth profile.values (Atom.value 1 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 49 (by decide)) u82) (fun tail => tail)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = false :=
    forceHead (sat_bad_own profile.values 1 48 63) (fun tail => stripKnown (tail) u113)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = false :=
    forceHead (sat_bad_own profile.values 1 49 63) (fun tail => stripKnown (tail) u114)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = true :=
    forceHead (stripKnown (stripKnown (step7912 profile) u1809) u2385) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 14 63) u2384) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (stripKnown (stripKnown (step7343 profile) u15) u13) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 10 (by decide)) (fun tail => stripKnown (tail) u11)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_left profile.values 0 12 16) (fun tail => stripKnown (tail) u13)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) u5)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) u274) u275)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = true :=
    forceHead (stripKnown (stripKnown (step8004 profile) u1278) u2801) (fun tail => tail)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    forceHead (sat_bad_pool profile.values 0 0 28) (fun tail => stripKnown (tail) u276)
  have u390 : truth profile.values (Atom.pool 0 48) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 48) u2802) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = true :=
    forceHead (stripKnown (step8026 profile) u89) (fun tail => stripKnown (stripKnown (tail) u2870) inv2869)
  have u389 : truth profile.values (Atom.cut 0 16 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 48) u390) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 39 63) u1309) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 16 32) u389) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 35 39 (by decide)) (fun tail => stripKnown (tail) u40)
  have u35 : truth profile.values (Atom.value 0 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 34 (by decide)) u33) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 34 35 (by decide)) u35) u36

theorem step8279 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 39), true), ((Atom.value 0 39), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv168 : truth profile.values (Atom.value 2 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 39), true)) (List.Mem.head _) h)
  have inv40 : truth profile.values (Atom.value 0 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 39), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (step8242 profile) (fun tail => tail)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (step8118 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1151 : truth profile.values (Atom.cut 2 7 48) = false :=
    forceHead (step8106 profile) (fun tail => tail)
  have u1150 : truth profile.values (Atom.cut 2 16 39) = false :=
    forceHead (step8132 profile) (fun tail => tail)
  have u1143 : truth profile.values (Atom.cut 2 23 32) = false :=
    forceHead (step8159 profile) (fun tail => tail)
  have u1334 : truth profile.values (Atom.bad 2 16 56) = false :=
    forceHead (step8215 profile) (fun tail => tail)
  have u715 : truth profile.values (Atom.cut 1 13 32) = false :=
    forceHead (step8231 profile) (fun tail => tail)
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
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) u81)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 7 39 (by decide)) (fun tail => stripKnown (tail) inv40)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (sat_cut_left profile.values 0 7 8) (fun tail => stripKnown (tail) u8)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_left profile.values 0 3 12) (fun tail => stripKnown (tail) u4)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (sat_cut_left profile.values 0 2 13) (fun tail => stripKnown (tail) u3)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (sat_cut_left profile.values 0 5 10) (fun tail => stripKnown (tail) u6)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) u7)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) u222) u223) u224) u225) u226) u227)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 35 39 (by decide)) (fun tail => stripKnown (tail) inv40)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_right profile.values 0 16 32) (fun tail => stripKnown (tail) u33)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (sat_bad_pool profile.values 0 0 48) (fun tail => stripKnown (tail) u390)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (step8004 profile) (fun tail => stripKnown (stripKnown (tail) u2801) u2802)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_right profile.values 1 8 48) (fun tail => stripKnown (tail) u113)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u1332 : truth profile.values (Atom.bad 1 40 56) = false :=
    forceHead (sat_bad_pool profile.values 1 40 56) (fun tail => stripKnown (tail) u804)
  have u441 : truth profile.values (Atom.cut 0 1 54) = false :=
    forceHead (sat_cut_left profile.values 0 1 54) (fun tail => stripKnown (tail) u2)
  have u435 : truth profile.values (Atom.cut 0 7 48) = false :=
    forceHead (sat_cut_left profile.values 0 7 48) (fun tail => stripKnown (tail) u8)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 37 39 (by decide)) (fun tail => stripKnown (tail) inv40)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u431 : truth profile.values (Atom.cut 0 19 36) = false :=
    forceHead (sat_cut_right profile.values 0 19 36) (fun tail => stripKnown (tail) u37)
  have u440 : truth profile.values (Atom.cut 0 2 53) = false :=
    forceHead (sat_cut_left profile.values 0 2 53) (fun tail => stripKnown (tail) u3)
  have u437 : truth profile.values (Atom.cut 0 5 50) = false :=
    forceHead (sat_cut_left profile.values 0 5 50) (fun tail => stripKnown (tail) u6)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u429 : truth profile.values (Atom.cut 0 21 34) = false :=
    forceHead (sat_cut_right profile.values 0 21 34) (fun tail => stripKnown (tail) u35)
  have u434 : truth profile.values (Atom.cut 0 16 39) = false :=
    forceHead (sat_cut_right profile.values 0 16 39) (fun tail => stripKnown (tail) inv40)
  have u428 : truth profile.values (Atom.cut 0 22 33) = false :=
    forceHead (sat_cut_right profile.values 0 22 33) (fun tail => stripKnown (tail) u34)
  have u439 : truth profile.values (Atom.cut 0 3 52) = false :=
    forceHead (sat_cut_left profile.values 0 3 52) (fun tail => stripKnown (tail) u4)
  have u430 : truth profile.values (Atom.cut 0 20 35) = false :=
    forceHead (sat_cut_right profile.values 0 20 35) (fun tail => stripKnown (tail) u36)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 38 39 (by decide)) (fun tail => stripKnown (tail) inv40)
  have u433 : truth profile.values (Atom.cut 0 17 38) = false :=
    forceHead (sat_cut_right profile.values 0 17 38) (fun tail => stripKnown (tail) u39)
  have u438 : truth profile.values (Atom.cut 0 4 51) = false :=
    forceHead (sat_cut_left profile.values 0 4 51) (fun tail => stripKnown (tail) u5)
  have u432 : truth profile.values (Atom.cut 0 18 37) = false :=
    forceHead (sat_cut_right profile.values 0 18 37) (fun tail => stripKnown (tail) u38)
  have u436 : truth profile.values (Atom.cut 0 6 49) = false :=
    forceHead (sat_cut_left profile.values 0 6 49) (fun tail => stripKnown (tail) u7)
  have u427 : truth profile.values (Atom.cut 0 23 32) = false :=
    forceHead (sat_cut_right profile.values 0 23 32) (fun tail => stripKnown (tail) u33)
  have u442 : truth profile.values (Atom.pool 0 55) = false :=
    forceHead (sat_pool profile.values 0 55) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u427) u428) u429) u430) u431) u432) u433) u434) u435) u436) u437) u438) u439) u440) u441)
  have u1725 : truth profile.values (Atom.bad 0 37 55) = false :=
    forceHead (sat_bad_pool profile.values 0 37 55) (fun tail => stripKnown (tail) u442)
  have u1324 : truth profile.values (Atom.bad 0 39 55) = false :=
    forceHead (sat_bad_pool profile.values 0 39 55) (fun tail => stripKnown (tail) u442)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (sat_cut_left profile.values 0 2 45) (fun tail => stripKnown (tail) u3)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) u7)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_right profile.values 0 9 38) (fun tail => stripKnown (tail) u39)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_right profile.values 0 13 34) (fun tail => stripKnown (tail) u35)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_left profile.values 0 7 40) (fun tail => stripKnown (tail) u8)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_right profile.values 0 14 33) (fun tail => stripKnown (tail) u34)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (sat_cut_right profile.values 0 10 37) (fun tail => stripKnown (tail) u38)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) u5)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_right profile.values 0 11 36) (fun tail => stripKnown (tail) u37)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_right profile.values 0 12 35) (fun tail => stripKnown (tail) u36)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (sat_cut_right profile.values 0 8 39) (fun tail => stripKnown (tail) inv40)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) u33)
  have u388 : truth profile.values (Atom.pool 0 47) = false :=
    forceHead (sat_pool profile.values 0 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u373) u374) u375) u376) u377) u378) u379) u380) u381) u382) u383) u384) u385) u386) u387)
  have u1329 : truth profile.values (Atom.bad 0 7 47) = false :=
    forceHead (sat_bad_pool profile.values 0 7 47) (fun tail => stripKnown (tail) u388)
  have u1323 : truth profile.values (Atom.bad 0 39 47) = false :=
    forceHead (sat_bad_pool profile.values 0 39 47) (fun tail => stripKnown (tail) u388)
  have u253 : truth profile.values (Atom.cut 0 1 22) = false :=
    forceHead (sat_cut_left profile.values 0 1 22) (fun tail => stripKnown (tail) u2)
  have u248 : truth profile.values (Atom.cut 0 6 17) = false :=
    forceHead (sat_cut_left profile.values 0 6 17) (fun tail => stripKnown (tail) u7)
  have u251 : truth profile.values (Atom.cut 0 3 20) = false :=
    forceHead (sat_cut_left profile.values 0 3 20) (fun tail => stripKnown (tail) u4)
  have u247 : truth profile.values (Atom.cut 0 7 16) = false :=
    forceHead (sat_cut_left profile.values 0 7 16) (fun tail => stripKnown (tail) u8)
  have u249 : truth profile.values (Atom.cut 0 5 18) = false :=
    forceHead (sat_cut_left profile.values 0 5 18) (fun tail => stripKnown (tail) u6)
  have u252 : truth profile.values (Atom.cut 0 2 21) = false :=
    forceHead (sat_cut_left profile.values 0 2 21) (fun tail => stripKnown (tail) u3)
  have u250 : truth profile.values (Atom.cut 0 4 19) = false :=
    forceHead (sat_cut_left profile.values 0 4 19) (fun tail => stripKnown (tail) u5)
  have u254 : truth profile.values (Atom.pool 0 23) = false :=
    forceHead (sat_pool profile.values 0 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u247) u248) u249) u250) u251) u252) u253)
  have u1330 : truth profile.values (Atom.bad 0 7 23) = false :=
    forceHead (sat_bad_pool profile.values 0 7 23) (fun tail => stripKnown (tail) u254)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_right profile.values 0 9 36) (fun tail => stripKnown (tail) u37)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (sat_cut_right profile.values 0 8 37) (fun tail => stripKnown (tail) u38)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) u33)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_right profile.values 0 12 33) (fun tail => stripKnown (tail) u34)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u357) u358) u359) u360) u361) u362) u363)
  have u1726 : truth profile.values (Atom.bad 0 37 45) = false :=
    forceHead (sat_bad_pool profile.values 0 37 45) (fun tail => stripKnown (tail) u364)
  have u613 : truth profile.values (Atom.cut 1 8 16) = false :=
    forceHead (sat_cut_right profile.values 1 8 16) (fun tail => stripKnown (tail) u81)
  have u614 : truth profile.values (Atom.pool 1 24) = false :=
    forceHead (sat_pool profile.values 1 24) (fun tail => stripKnown (tail) u613)
  have u1326 : truth profile.values (Atom.bad 1 8 24) = false :=
    forceHead (sat_bad_pool profile.values 1 8 24) (fun tail => stripKnown (tail) u614)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u2468 : truth profile.values (Atom.bad 0 26 63) = false :=
    forceHead (sat_bad_own profile.values 0 26 63) (fun tail => stripKnown (tail) inv27)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 39 (by decide)) (fun tail => stripKnown (tail) inv168)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 35 39 (by decide)) (fun tail => stripKnown (tail) inv168)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 37 39 (by decide)) (fun tail => stripKnown (tail) inv168)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 38 39 (by decide)) (fun tail => stripKnown (tail) inv168)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1146 : truth profile.values (Atom.cut 2 20 35) = false :=
    forceHead (sat_cut_right profile.values 2 20 35) (fun tail => stripKnown (tail) u164)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1148 : truth profile.values (Atom.cut 2 18 37) = false :=
    forceHead (sat_cut_right profile.values 2 18 37) (fun tail => stripKnown (tail) u166)
  have u1149 : truth profile.values (Atom.cut 2 17 38) = false :=
    forceHead (sat_cut_right profile.values 2 17 38) (fun tail => stripKnown (tail) u167)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u1155 : truth profile.values (Atom.cut 2 3 52) = false :=
    forceHead (sat_cut_left profile.values 2 3 52) (fun tail => stripKnown (tail) u132)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u1153 : truth profile.values (Atom.cut 2 5 50) = false :=
    forceHead (sat_cut_left profile.values 2 5 50) (fun tail => stripKnown (tail) u134)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u1152 : truth profile.values (Atom.cut 2 6 49) = false :=
    forceHead (sat_cut_left profile.values 2 6 49) (fun tail => stripKnown (tail) u135)
  have u1144 : truth profile.values (Atom.cut 2 22 33) = false :=
    forceHead (sat_cut_right profile.values 2 22 33) (fun tail => stripKnown (tail) u162)
  have u1145 : truth profile.values (Atom.cut 2 21 34) = false :=
    forceHead (sat_cut_right profile.values 2 21 34) (fun tail => stripKnown (tail) u163)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_right profile.values 2 1 36) (fun tail => stripKnown (tail) u165)
  have u1147 : truth profile.values (Atom.cut 2 19 36) = false :=
    forceHead (sat_cut_right profile.values 2 19 36) (fun tail => stripKnown (tail) u165)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) u130)
  have u1157 : truth profile.values (Atom.cut 2 1 54) = false :=
    forceHead (sat_cut_left profile.values 2 1 54) (fun tail => stripKnown (tail) u130)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) u131)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) u131)
  have u1156 : truth profile.values (Atom.cut 2 2 53) = false :=
    forceHead (sat_cut_left profile.values 2 2 53) (fun tail => stripKnown (tail) u131)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7814 profile) u965) u964) u969) u968) u963) u967) (fun tail => tail)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1158 : truth profile.values (Atom.pool 2 55) = false :=
    forceHead (step7833 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1148) u1149) u1143) u1146) u1153) u1156) u1145) u1150) u1151) u1144) u1147) u1152) u1155) u1157)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u1333 : truth profile.values (Atom.bad 2 16 23) = false :=
    forceHead (sat_bad_pool profile.values 2 16 23) (fun tail => stripKnown (tail) u970)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u2126 : truth profile.values (Atom.bad 2 18 26) = false :=
    forceHead (sat_bad_pool profile.values 2 18 26) (fun tail => stripKnown (tail) u980)
  have u1327 : truth profile.values (Atom.bad 2 16 55) = false :=
    forceHead (sat_bad_pool profile.values 2 16 55) (fun tail => stripKnown (tail) u1158)
  have u2125 : truth profile.values (Atom.bad 2 18 55) = false :=
    forceHead (sat_bad_pool profile.values 2 18 55) (fun tail => stripKnown (tail) u1158)
  have u1331 : truth profile.values (Atom.bad 1 40 47) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 432) u1329) u1330) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1332) u1333) u1334)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 253) u2468) (fun tail => stripKnown (stripKnown (tail) u1678) u1677)
  have u1325 : truth profile.values (Atom.bad 1 8 47) = true :=
    forceHead (step7845 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1327) u1324) u1326) u1323)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 40 47) u1331) (fun tail => tail)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 47) u1325) (fun tail => tail)
  have u719 : truth profile.values (Atom.cut 1 5 40) = false :=
    forceHead (sat_cut_right profile.values 1 5 40) (fun tail => stripKnown (tail) u105)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u718 : truth profile.values (Atom.cut 1 8 37) = false :=
    forceHead (sat_cut_right profile.values 1 8 37) (fun tail => stripKnown (tail) u102)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u716 : truth profile.values (Atom.cut 1 12 33) = false :=
    forceHead (sat_cut_right profile.values 1 12 33) (fun tail => stripKnown (tail) u98)
  have u717 : truth profile.values (Atom.cut 1 9 36) = false :=
    forceHead (sat_cut_right profile.values 1 9 36) (fun tail => stripKnown (tail) u101)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u720 : truth profile.values (Atom.cut 1 4 41) = false :=
    forceHead (sat_cut_left profile.values 1 4 41) (fun tail => stripKnown (tail) u69)
  have u722 : truth profile.values (Atom.pool 1 45) = false :=
    forceHead (step7794 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u720) u715) u716) u718) u717) u719)
  have u2124 : truth profile.values (Atom.bad 1 8 26) = false :=
    forceHead (sat_bad_pool profile.values 1 8 26) (fun tail => stripKnown (tail) u622)
  have u2123 : truth profile.values (Atom.bad 1 8 45) = false :=
    forceHead (sat_bad_pool profile.values 1 8 45) (fun tail => stripKnown (tail) u722)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 195) u1726) u1725) u2123) u2124) u2125) u2126

theorem step8280 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 39), true), ((Atom.bad 1 24 63), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv40 : truth profile.values (Atom.value 0 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 39), true)) (List.Mem.head _) h)
  have inv1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 24 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  have u1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    forceHead (step8216 profile) (fun tail => tail)
  have u1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    forceHead (step8127 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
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
  have u613 : truth profile.values (Atom.cut 1 8 16) = false :=
    forceHead (sat_cut_right profile.values 1 8 16) (fun tail => stripKnown (tail) u81)
  have u614 : truth profile.values (Atom.pool 1 24) = false :=
    forceHead (sat_pool profile.values 1 24) (fun tail => stripKnown (tail) u613)
  have u1363 : truth profile.values (Atom.bad 1 0 24) = false :=
    forceHead (sat_bad_pool profile.values 1 0 24) (fun tail => stripKnown (tail) u614)
  have u205 : truth profile.values (Atom.cut 0 2 8) = false :=
    forceHead (sat_cut_left profile.values 0 2 8) (fun tail => stripKnown (tail) u3)
  have u206 : truth profile.values (Atom.pool 0 10) = false :=
    forceHead (sat_pool profile.values 0 10) (fun tail => stripKnown (tail) u205)
  have u2936 : truth profile.values (Atom.bad 0 8 10) = false :=
    forceHead (sat_bad_pool profile.values 0 8 10) (fun tail => stripKnown (tail) u206)
  have u203 : truth profile.values (Atom.cut 0 1 8) = false :=
    forceHead (sat_cut_left profile.values 0 1 8) (fun tail => stripKnown (tail) u2)
  have u204 : truth profile.values (Atom.pool 0 9) = false :=
    forceHead (sat_pool profile.values 0 9) (fun tail => stripKnown (tail) u203)
  have u2996 : truth profile.values (Atom.bad 0 8 9) = false :=
    forceHead (sat_bad_pool profile.values 0 8 9) (fun tail => stripKnown (tail) u204)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (sat_cut_left profile.values 0 2 37) (fun tail => stripKnown (tail) u3)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (sat_cut_left profile.values 0 2 13) (fun tail => stripKnown (tail) u3)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_left profile.values 0 1 38) (fun tail => stripKnown (tail) u2)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_left profile.values 0 3 36) (fun tail => stripKnown (tail) u4)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_left profile.values 0 3 12) (fun tail => stripKnown (tail) u4)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 7 39 (by decide)) (fun tail => stripKnown (tail) inv40)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 35 39 (by decide)) (fun tail => stripKnown (tail) inv40)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (sat_cut_left profile.values 0 7 8) (fun tail => stripKnown (tail) u8)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_left profile.values 0 7 32) (fun tail => stripKnown (tail) u8)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_right profile.values 0 4 35) (fun tail => stripKnown (tail) u36)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (sat_cut_left profile.values 0 5 10) (fun tail => stripKnown (tail) u6)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_left profile.values 0 5 34) (fun tail => stripKnown (tail) u6)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) u7)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) u7)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) u222) u223) u224) u225) u226) u227)
  have u2816 : truth profile.values (Atom.bad 0 0 39) = false :=
    forceHead (sat_bad_pool profile.values 0 0 39) (fun tail => stripKnown (tail) u334)
  have u2782 : truth profile.values (Atom.bad 0 8 15) = false :=
    forceHead (sat_bad_pool profile.values 0 8 15) (fun tail => stripKnown (tail) u228)
  have u168 : truth profile.values (Atom.value 2 39) = true :=
    forceHead (step8279 profile) (fun tail => stripKnown (stripKnown (tail) inv40) inv27)
  have u3228 : truth profile.values (Atom.bad 2 39 63) = false :=
    forceHead (sat_bad_own profile.values 2 39 63) (fun tail => stripKnown (tail) u168)
  have u2817 : truth profile.values (Atom.bad 0 0 24) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 620) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2816) inv1310) u3228)
  have u256 : truth profile.values (Atom.pool 0 24) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 24) u2817) (fun tail => tail)
  have u255 : truth profile.values (Atom.cut 0 8 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 24) u256) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 8 16) u255) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 8 16) u255) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 9 (by decide)) u9) (fun tail => tail)
  have u11 : truth profile.values (Atom.value 0 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 10 (by decide)) u9) (fun tail => tail)
  have u25 : truth profile.values (Atom.value 0 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 24 (by decide)) u9) (fun tail => tail)
  have u2783 : truth profile.values (Atom.bad 0 8 56) = false :=
    forceHead (sat_bad_own profile.values 0 8 56) (fun tail => stripKnown (tail) u9)
  have u2935 : truth profile.values (Atom.bad 0 8 61) = false :=
    forceHead (sat_bad_own profile.values 0 8 61) (fun tail => stripKnown (tail) u9)
  have u2997 : truth profile.values (Atom.bad 0 8 62) = false :=
    forceHead (sat_bad_own profile.values 0 8 62) (fun tail => stripKnown (tail) u9)
  have u19 : truth profile.values (Atom.value 0 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 16 18 (by decide)) u17) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 9 11 (by decide)) u10) (fun tail => tail)
  have u15 : truth profile.values (Atom.value 0 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 10 14 (by decide)) u11) (fun tail => tail)
  have u2760 : truth profile.values (Atom.bad 0 24 63) = false :=
    forceHead (sat_bad_own profile.values 0 24 63) (fun tail => stripKnown (tail) u25)
  have u51 : truth profile.values (Atom.value 0 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 18 50 (by decide)) u19) (fun tail => tail)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    forceHead (sat_bad_own profile.values 0 14 63) (fun tail => stripKnown (tail) u15)
  have u1362 : truth profile.values (Atom.bad 1 0 39) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 512) u2760) u1363) (fun tail => stripKnown (tail) u3228)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    forceHead (sat_bad_own profile.values 0 50 63) (fun tail => stripKnown (tail) u51)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (stripKnown (step8052 profile) u2997) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1392) u1389) u2935) u2936) u2996)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = true :=
    forceHead (stripKnown (step7912 profile) u1809) (fun tail => stripKnown (tail) u2384)
  have u692 : truth profile.values (Atom.pool 1 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 39) u1362) (fun tail => tail)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (step8042 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1112) u2783) u2782) u2494) u1340)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 36 (by decide)) (fun tail => stripKnown (tail) u101)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_right profile.values 1 3 36) (fun tail => stripKnown (tail) u101)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 49 63) u2385) (fun tail => tail)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_left profile.values 1 5 34) (fun tail => stripKnown (tail) u70)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_left profile.values 1 4 35) (fun tail => stripKnown (tail) u69)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u686 : truth profile.values (Atom.cut 1 6 33) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7790 profile) u689) u692) u688) u685) u687) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 6 33) u686) u98

theorem step8281 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 24), true), ((Atom.pool 0 28), false)] := by
  classical
  by_contra hfalse
  have inv25 : truth profile.values (Atom.value 0 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 24), true)) (List.Mem.head _) h)
  have inv276 : truth profile.values (Atom.pool 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 28), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 24 (by decide)) (fun tail => stripKnown (tail) inv25)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 24 (by decide)) (fun tail => stripKnown (tail) inv25)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_right profile.values 0 4 24) (fun tail => stripKnown (tail) inv25)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 28) inv276) u273) u274) u275

theorem step8282 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 8), false), ((Atom.value 0 20), false)] := by
  classical
  by_contra hfalse
  have inv73 : truth profile.values (Atom.value 1 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), false)) (List.Mem.head _) h)
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 22 (by decide)) inv21) (fun tail => tail)
  have u55 : truth profile.values (Atom.value 0 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 22 54 (by decide)) u23) (fun tail => tail)
  have u2431 : truth profile.values (Atom.bad 0 54 62) = false :=
    forceHead (sat_bad_own profile.values 0 54 62) (fun tail => stripKnown (tail) u55)
  have u2430 : truth profile.values (Atom.bad 0 54 55) = false :=
    forceHead (sat_bad_own profile.values 0 54 55) (fun tail => stripKnown (tail) u55)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 21 (by decide)) inv21) (fun tail => tail)
  have u54 : truth profile.values (Atom.value 0 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 21 53 (by decide)) u22) (fun tail => tail)
  have u1708 : truth profile.values (Atom.bad 0 53 61) = false :=
    forceHead (sat_bad_own profile.values 0 53 61) (fun tail => stripKnown (tail) u54)
  have u1707 : truth profile.values (Atom.bad 0 53 55) = false :=
    forceHead (sat_bad_own profile.values 0 53 55) (fun tail => stripKnown (tail) u54)
  have u53 : truth profile.values (Atom.value 0 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 52 (by decide)) inv21) (fun tail => tail)
  have u2694 : truth profile.values (Atom.bad 0 52 63) = false :=
    forceHead (sat_bad_own profile.values 0 52 63) (fun tail => stripKnown (tail) u53)
  have u74 : truth profile.values (Atom.value 1 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 8 9 (by decide)) inv73) (fun tail => tail)
  have u2099 : truth profile.values (Atom.bad 1 8 61) = false :=
    forceHead (sat_bad_own profile.values 1 8 61) (fun tail => stripKnown (tail) inv73)
  have u2340 : truth profile.values (Atom.bad 1 8 62) = false :=
    forceHead (sat_bad_own profile.values 1 8 62) (fun tail => stripKnown (tail) inv73)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 11 (by decide)) u74) (fun tail => tail)
  have u2101 : truth profile.values (Atom.bad 2 2 55) = true :=
    forceHead (stripKnown (step7895 profile) u2099) (fun tail => stripKnown (stripKnown (tail) u1707) u1708)
  have u3047 : truth profile.values (Atom.bad 2 1 55) = true :=
    forceHead (stripKnown (stripKnown (step7973 profile) u2431) u2340) (fun tail => stripKnown (tail) u2430)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = false :=
    forceHead (sat_bad_own profile.values 1 11 63) (fun tail => stripKnown (tail) u76)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 2 55) u2101) (fun tail => tail)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 1 55) u3047) (fun tail => tail)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 31) u2694) u2695) u1392) (fun tail => tail)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) u131)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) u130)
  have u926 : truth profile.values (Atom.pool 2 11) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 11) u1391) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7810 profile) u925) u926) u924

theorem step8283 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), false)) (List.Mem.head _) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (step8224 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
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
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) inv89)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (step8280 profile) (fun tail => stripKnown (stripKnown (tail) u1310) inv27)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u2870 : truth profile.values (Atom.bad 0 0 28) = true :=
    forceHead (stripKnown (stripKnown (step8026 profile) inv89) u1309) (fun tail => stripKnown (tail) u2869)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = true :=
    forceHead (step7844 profile) (fun tail => stripKnown (stripKnown (tail) u1310) u1309)
  have u276 : truth profile.values (Atom.pool 0 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 28) u2870) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 39) u1311) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (step7450 profile) (fun tail => stripKnown (tail) u276)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step8014 profile) (fun tail => stripKnown (tail) u1050)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 28 (by decide)) u21) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u25 : truth profile.values (Atom.value 0 24) = true :=
    forceHead (step8281 profile) (fun tail => stripKnown (tail) u276)
  have u26 : truth profile.values (Atom.value 0 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 24 25 (by decide)) u25) (fun tail => tail)
  have u58 : truth profile.values (Atom.value 0 57) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 25 57 (by decide)) u26) (fun tail => tail)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = false :=
    forceHead (sat_bad_own profile.values 0 25 63) (fun tail => stripKnown (tail) u26)
  have u1906 : truth profile.values (Atom.bad 0 57 59) = false :=
    forceHead (sat_bad_own profile.values 0 57 59) (fun tail => stripKnown (tail) u58)
  have u1907 : truth profile.values (Atom.bad 0 57 61) = false :=
    forceHead (sat_bad_own profile.values 0 57 61) (fun tail => stripKnown (tail) u58)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (step8282 profile) (fun tail => stripKnown (tail) u21)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (step7781 profile) (fun tail => stripKnown (stripKnown (tail) u615) u616)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 510) u1765) u2282) (fun tail => stripKnown (tail) u2284)
  have u684 : truth profile.values (Atom.pool 1 38) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 38) u2283) (fun tail => tail)
  have u682 : truth profile.values (Atom.cut 1 4 34) = true :=
    forceHead (stripKnown (stripKnown (step7789 profile) u684) u681) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 4 34) u682) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 4 34) u682) (fun tail => tail)
  have u2167 : truth profile.values (Atom.bad 1 4 61) = false :=
    forceHead (sat_bad_own profile.values 1 4 61) (fun tail => stripKnown (tail) u69)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 35 (by decide)) u99) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (step7369 profile) (fun tail => stripKnown (stripKnown (tail) u21) u99)
  have u2169 : truth profile.values (Atom.bad 2 2 59) = true :=
    forceHead (stripKnown (step7898 profile) u2167) (fun tail => stripKnown (stripKnown (tail) u1907) u1906)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    forceHead (sat_bad_own profile.values 1 35 63) (fun tail => stripKnown (tail) u100)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 2 59) u2169) (fun tail => tail)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = true :=
    forceHead (step7930 profile) (fun tail => stripKnown (stripKnown (tail) u2668) u2669)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1032 : truth profile.values (Atom.pool 2 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 35) u1433) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 35) u1032) u1029) u1030) u1031

theorem step8284 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 28), false), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv276 : truth profile.values (Atom.pool 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 28), false)) (List.Mem.head _) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (step8148 profile) (fun tail => tail)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u821 : truth profile.values (Atom.cut 1 27 32) = false :=
    forceHead (step8245 profile) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8283 profile) (fun tail => stripKnown (tail) inv27)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u832 : truth profile.values (Atom.cut 1 8 51) = false :=
    forceHead (sat_cut_left profile.values 1 8 51) (fun tail => stripKnown (tail) u73)
  have u824 : truth profile.values (Atom.cut 1 24 35) = false :=
    forceHead (sat_cut_left profile.values 1 24 35) (fun tail => stripKnown (tail) u89)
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
  have u828 : truth profile.values (Atom.cut 1 16 43) = false :=
    forceHead (sat_cut_left profile.values 1 16 43) (fun tail => stripKnown (tail) u81)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (step7450 profile) (fun tail => stripKnown (tail) inv276)
  have u25 : truth profile.values (Atom.value 0 24) = true :=
    forceHead (step8281 profile) (fun tail => stripKnown (tail) inv276)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 21 (by decide)) u21) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 22 (by decide)) u21) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 28 (by decide)) u21) (fun tail => tail)
  have u53 : truth profile.values (Atom.value 0 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 52 (by decide)) u21) (fun tail => tail)
  have u2822 : truth profile.values (Atom.bad 0 24 59) = false :=
    forceHead (sat_bad_own profile.values 0 24 59) (fun tail => stripKnown (tail) u25)
  have u2823 : truth profile.values (Atom.bad 0 24 28) = false :=
    forceHead (sat_bad_own profile.values 0 24 28) (fun tail => stripKnown (tail) u25)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = false :=
    forceHead (sat_bad_own profile.values 0 21 63) (fun tail => stripKnown (tail) u22)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = false :=
    forceHead (sat_bad_own profile.values 0 22 63) (fun tail => stripKnown (tail) u23)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u2694 : truth profile.values (Atom.bad 0 52 63) = false :=
    forceHead (sat_bad_own profile.values 0 52 63) (fun tail => stripKnown (tail) u53)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) u2668) u1607) u1606) (fun tail => tail)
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
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_right profile.values 2 2 33) (fun tail => stripKnown (tail) u162)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_right profile.values 2 1 34) (fun tail => stripKnown (tail) u163)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) u130)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) u130)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) u130)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) u131)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_left profile.values 2 2 20) (fun tail => stripKnown (tail) u131)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) u131)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (step7812 profile) (fun tail => stripKnown (stripKnown (tail) u957) u955)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (step7824 profile) (fun tail => stripKnown (stripKnown (tail) u1055) u1053)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (stripKnown (step7810 profile) u925) (fun tail => stripKnown (tail) u924)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (step7813 profile) (fun tail => stripKnown (stripKnown (tail) u959) u961)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = false :=
    forceHead (sat_bad_pool profile.values 2 4 39) (fun tail => stripKnown (tail) u1050)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = false :=
    forceHead (sat_bad_pool profile.values 2 0 11) (fun tail => stripKnown (tail) u926)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) u2668) (fun tail => tail)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 31) u2694) (fun tail => stripKnown (stripKnown (tail) u1392) u1391)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 271) u2404) (fun tail => stripKnown (stripKnown (tail) u1778) u1777)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 273) u1665) (fun tail => stripKnown (stripKnown (tail) u1667) u1668)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u76 : truth profile.values (Atom.value 1 11) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 11 63) u2695) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 63) u2405) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_right profile.values 1 4 35) (fun tail => stripKnown (tail) u100)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u829 : truth profile.values (Atom.cut 1 11 48) = false :=
    forceHead (sat_cut_left profile.values 1 11 48) (fun tail => stripKnown (tail) u76)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u826 : truth profile.values (Atom.cut 1 18 41) = false :=
    forceHead (sat_cut_right profile.values 1 18 41) (fun tail => stripKnown (tail) u106)
  have u827 : truth profile.values (Atom.cut 1 17 42) = false :=
    forceHead (sat_cut_right profile.values 1 17 42) (fun tail => stripKnown (tail) u107)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_left profile.values 1 3 36) (fun tail => stripKnown (tail) u68)
  have u833 : truth profile.values (Atom.cut 1 3 56) = false :=
    forceHead (sat_cut_left profile.values 1 3 56) (fun tail => stripKnown (tail) u68)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u822 : truth profile.values (Atom.cut 1 26 33) = false :=
    forceHead (sat_cut_right profile.values 1 26 33) (fun tail => stripKnown (tail) u98)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u823 : truth profile.values (Atom.cut 1 25 34) = false :=
    forceHead (sat_cut_right profile.values 1 25 34) (fun tail => stripKnown (tail) u99)
  have u831 : truth profile.values (Atom.cut 1 9 50) = false :=
    forceHead (sat_cut_left profile.values 1 9 50) (fun tail => stripKnown (tail) u74)
  have u830 : truth profile.values (Atom.cut 1 10 49) = false :=
    forceHead (sat_cut_left profile.values 1 10 49) (fun tail => stripKnown (tail) u75)
  have u825 : truth profile.values (Atom.cut 1 19 40) = false :=
    forceHead (sat_cut_right profile.values 1 19 40) (fun tail => stripKnown (tail) u105)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u836 : truth profile.values (Atom.pool 1 59) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7805 profile) u833) u825) u821) u823) u827) u826) u822) u824) u828) u830) u829) u832) (fun tail => stripKnown (tail) u831)
  have u2752 : truth profile.values (Atom.bad 1 35 39) = false :=
    forceHead (sat_bad_pool profile.values 1 35 39) (fun tail => stripKnown (tail) u692)
  have u2753 : truth profile.values (Atom.bad 1 35 59) = false :=
    forceHead (sat_bad_pool profile.values 1 35 59) (fun tail => stripKnown (tail) u836)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7950 profile) u1562) u2822) u2823) u2753) u2752

theorem step8285 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 20), false), ((Atom.value 2 2), true), ((Atom.value 2 1), true), ((Atom.value 0 26), false)] := by
  classical
  by_contra hfalse
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.head _) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv27 : truth profile.values (Atom.value 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 26), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u695 : truth profile.values (Atom.cut 1 9 32) = false :=
    forceHead (step8227 profile) (fun tail => tail)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (step8228 profile) (fun tail => tail)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (step8116 profile) (fun tail => tail)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (step8147 profile) (fun tail => tail)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (step8117 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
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
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (step8229 profile) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (step8237 profile) (fun tail => tail)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (step8149 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u731 : truth profile.values (Atom.cut 1 15 32) = false :=
    forceHead (step8233 profile) (fun tail => tail)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (step8152 profile) (fun tail => tail)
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
  have u3090 : truth profile.values (Atom.bad 2 33 53) = false :=
    forceHead (sat_bad_pool profile.values 2 33 53) (fun tail => stripKnown (tail) u1134)
  have u1673 : truth profile.values (Atom.bad 2 32 53) = false :=
    forceHead (sat_bad_pool profile.values 2 32 53) (fun tail => stripKnown (tail) u1134)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_right profile.values 2 11 36) (fun tail => stripKnown (tail) u165)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_right profile.values 2 14 33) (fun tail => stripKnown (tail) u162)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_right profile.values 2 10 33) (fun tail => stripKnown (tail) u162)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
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
  have u2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    forceHead (sat_bad_pool profile.values 1 0 21) (fun tail => stripKnown (tail) u600)
  have u742 : truth profile.values (Atom.cut 1 4 43) = false :=
    forceHead (sat_cut_left profile.values 1 4 43) (fun tail => stripKnown (tail) u69)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_left profile.values 1 4 26) (fun tail => stripKnown (tail) u69)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u735 : truth profile.values (Atom.cut 1 11 36) = false :=
    forceHead (sat_cut_right profile.values 1 11 36) (fun tail => stripKnown (tail) u101)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u732 : truth profile.values (Atom.cut 1 14 33) = false :=
    forceHead (sat_cut_right profile.values 1 14 33) (fun tail => stripKnown (tail) u98)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u741 : truth profile.values (Atom.cut 1 5 42) = false :=
    forceHead (sat_cut_left profile.values 1 5 42) (fun tail => stripKnown (tail) u70)
  have u736 : truth profile.values (Atom.cut 1 10 37) = false :=
    forceHead (sat_cut_right profile.values 1 10 37) (fun tail => stripKnown (tail) u102)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) inv131)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (stripKnown (step7825 profile) u1059) (fun tail => stripKnown (tail) u1057)
  have u1674 : truth profile.values (Atom.bad 2 32 42) = false :=
    forceHead (sat_bad_pool profile.values 2 32 42) (fun tail => stripKnown (tail) u1060)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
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
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) inv131)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) inv131)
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
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) inv130)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) inv130)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (step8284 profile) (fun tail => stripKnown (tail) inv27)
  have u2858 : truth profile.values (Atom.bad 0 16 28) = false :=
    forceHead (sat_bad_pool profile.values 0 16 28) (fun tail => stripKnown (tail) u276)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_left profile.values 1 8 34) (fun tail => stripKnown (tail) u73)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (step7792 profile) (fun tail => stripKnown (stripKnown (tail) u699) u700)
  have u2143 : truth profile.values (Atom.bad 1 0 42) = false :=
    forceHead (sat_bad_pool profile.values 1 0 42) (fun tail => stripKnown (tail) u702)
  have u1672 : truth profile.values (Atom.bad 1 10 42) = false :=
    forceHead (sat_bad_pool profile.values 1 10 42) (fun tail => stripKnown (tail) u702)
  have u696 : truth profile.values (Atom.cut 1 8 33) = false :=
    forceHead (sat_cut_left profile.values 1 8 33) (fun tail => stripKnown (tail) u73)
  have u698 : truth profile.values (Atom.pool 1 41) = false :=
    forceHead (step7791 profile) (fun tail => stripKnown (stripKnown (tail) u695) u696)
  have u2297 : truth profile.values (Atom.bad 1 0 41) = false :=
    forceHead (sat_bad_pool profile.values 1 0 41) (fun tail => stripKnown (tail) u698)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u738 : truth profile.values (Atom.cut 1 8 39) = false :=
    forceHead (sat_cut_left profile.values 1 8 39) (fun tail => stripKnown (tail) u73)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_left profile.values 1 8 35) (fun tail => stripKnown (tail) u73)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_right profile.values 1 6 24) (fun tail => stripKnown (tail) u89)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_left profile.values 1 16 35) (fun tail => stripKnown (tail) u81)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_right profile.values 1 14 16) (fun tail => stripKnown (tail) u81)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 21 (by decide)) inv21) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 22 (by decide)) inv21) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 28 (by decide)) inv21) (fun tail => tail)
  have u2911 : truth profile.values (Atom.bad 0 20 53) = false :=
    forceHead (sat_bad_own profile.values 0 20 53) (fun tail => stripKnown (tail) inv21)
  have u2912 : truth profile.values (Atom.bad 0 20 30) = false :=
    forceHead (sat_bad_own profile.values 0 20 30) (fun tail => stripKnown (tail) inv21)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = false :=
    forceHead (sat_bad_own profile.values 0 21 63) (fun tail => stripKnown (tail) u22)
  have u1669 : truth profile.values (Atom.bad 0 21 31) = false :=
    forceHead (sat_bad_own profile.values 0 21 31) (fun tail => stripKnown (tail) u22)
  have u1670 : truth profile.values (Atom.bad 0 21 53) = false :=
    forceHead (sat_bad_own profile.values 0 21 53) (fun tail => stripKnown (tail) u22)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = false :=
    forceHead (sat_bad_own profile.values 0 22 63) (fun tail => stripKnown (tail) u23)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 273) u1665) (fun tail => stripKnown (stripKnown (tail) u1667) u1668)
  have u2144 : truth profile.values (Atom.bad 2 42 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 546) u1665) u2142) u2143) (fun tail => tail)
  have u1671 : truth profile.values (Atom.bad 1 10 31) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 516) u1669) u1670) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1672) u1673) u1674)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 271) u2404) (fun tail => stripKnown (stripKnown (tail) u1778) u1777)
  have u3068 : truth profile.values (Atom.bad 2 41 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 542) u2404) u2298) u2297) (fun tail => tail)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) u2668) u1607) u1606) (fun tail => tail)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) u2668) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u171 : truth profile.values (Atom.value 2 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 42 63) u2144) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 10 31) u1671) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 63) u2405) (fun tail => tail)
  have u170 : truth profile.values (Atom.value 2 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 41 63) u3068) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 35 63) u3182) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 42 (by decide)) (fun tail => stripKnown (tail) u171)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 42 (by decide)) (fun tail => stripKnown (tail) u171)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_left profile.values 1 10 20) (fun tail => stripKnown (tail) u75)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u740 : truth profile.values (Atom.cut 1 6 41) = false :=
    forceHead (sat_cut_right profile.values 1 6 41) (fun tail => stripKnown (tail) u106)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 41 (by decide)) (fun tail => stripKnown (tail) u170)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_right profile.values 2 6 41) (fun tail => stripKnown (tail) u170)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u734 : truth profile.values (Atom.cut 1 12 35) = false :=
    forceHead (sat_cut_right profile.values 1 12 35) (fun tail => stripKnown (tail) u100)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u733 : truth profile.values (Atom.cut 1 13 34) = false :=
    forceHead (sat_cut_right profile.values 1 13 34) (fun tail => stripKnown (tail) u99)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_right profile.values 1 3 40) (fun tail => stripKnown (tail) u105)
  have u739 : truth profile.values (Atom.cut 1 7 40) = false :=
    forceHead (sat_cut_right profile.values 1 7 40) (fun tail => stripKnown (tail) u105)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_right profile.values 2 9 34) (fun tail => stripKnown (tail) u163)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_right profile.values 2 13 34) (fun tail => stripKnown (tail) u163)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_right profile.values 2 3 40) (fun tail => stripKnown (tail) u169)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_right profile.values 2 7 40) (fun tail => stripKnown (tail) u169)
  have u737 : truth profile.values (Atom.cut 1 9 38) = false :=
    forceHead (sat_cut_left profile.values 1 9 38) (fun tail => stripKnown (tail) u74)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u743 : truth profile.values (Atom.cut 1 3 44) = false :=
    forceHead (sat_cut_left profile.values 1 3 44) (fun tail => stripKnown (tail) u68)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (step7793 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u707) u706) u703) u704) u705)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (step7799 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u761) u759) u757) u758) u760)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (stripKnown (step7826 profile) u1065) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1067) u1063) u1062) u1066) u1061)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u746 : truth profile.values (Atom.pool 1 47) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7796 profile) u735) u740) u731) u733) u734) u732) u742) u736) u738) u737) u739) u741) (fun tail => stripKnown (tail) u743)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (stripKnown (step7829 profile) u1097) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1094) u1089) u1102) u1103) u1101) u1090) u1093) u1095) u1091) u1099) u1098)
  have u1998 : truth profile.values (Atom.bad 1 10 43) = false :=
    forceHead (sat_bad_pool profile.values 1 10 43) (fun tail => stripKnown (tail) u710)
  have u2689 : truth profile.values (Atom.bad 1 35 51) = false :=
    forceHead (sat_bad_pool profile.values 1 35 51) (fun tail => stripKnown (tail) u764)
  have u3089 : truth profile.values (Atom.bad 2 33 43) = false :=
    forceHead (sat_bad_pool profile.values 2 33 43) (fun tail => stripKnown (tail) u1068)
  have u1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    forceHead (sat_bad_pool profile.values 2 16 51) (fun tail => stripKnown (tail) u1122)
  have u2688 : truth profile.values (Atom.bad 1 35 47) = false :=
    forceHead (sat_bad_pool profile.values 1 35 47) (fun tail => stripKnown (tail) u746)
  have u1596 : truth profile.values (Atom.bad 2 12 47) = false :=
    forceHead (sat_bad_pool profile.values 2 12 47) (fun tail => stripKnown (tail) u1104)
  have u1999 : truth profile.values (Atom.bad 1 10 30) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 518) u2912) u2911) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1998) u3090) u3089)
  have u2857 : truth profile.values (Atom.bad 0 16 51) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step7957 profile) u1596) u2858) u2688) (fun tail => stripKnown (tail) u2689)
  have u650 : truth profile.values (Atom.pool 1 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 10 30) u1999) (fun tail => tail)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 16 51) u2857) (fun tail => tail)
  have u644 : truth profile.values (Atom.cut 1 12 18) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7785 profile) u650) u647) u648) u646) u645) (fun tail => stripKnown (tail) u643)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (step7532 profile) (fun tail => stripKnown (tail) u406)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 12 18) u644) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step8068 profile) u77) u36) u1449

end BinaryPMMS
