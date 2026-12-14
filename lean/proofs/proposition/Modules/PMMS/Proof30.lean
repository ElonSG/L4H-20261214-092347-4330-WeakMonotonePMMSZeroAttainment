import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof13
import PMMS.Proof16
import PMMS.Proof20
import PMMS.Proof27
import PMMS.Proof28
import PMMS.Proof29

namespace BinaryPMMS

theorem step8833 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 33 47), false)] := by
  classical
  by_contra hfalse
  have inv3041 : truth profile.values (Atom.bad 2 33 47) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 47), false)) (List.Mem.head _) h)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (step8707 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 2 33 47) inv3041) u162

theorem step8860 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 49), true)] := by
  classical
  by_contra hfalse
  have inv752 : truth profile.values (Atom.pool 1 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 49), true)) (List.Mem.head _) h)
  have u2343 : truth profile.values (Atom.bad 1 0 49) = true :=
    forceHead (step8734 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 49) u2343) inv752

theorem step8888 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 35 47), false)] := by
  classical
  by_contra hfalse
  have inv3187 : truth profile.values (Atom.bad 2 35 47) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 35 47), false)) (List.Mem.head _) h)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (step8768 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 2 35 47) inv3187) u164

theorem step8889 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 35 51), false)] := by
  classical
  by_contra hfalse
  have inv3188 : truth profile.values (Atom.bad 2 35 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 35 51), false)) (List.Mem.head _) h)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (step8768 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 2 35 51) inv3188) u164

theorem step8943 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 16 33), true)] := by
  classical
  by_contra hfalse
  have inv750 : truth profile.values (Atom.cut 1 16 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 33), true)) (List.Mem.head _) h)
  have u752 : truth profile.values (Atom.pool 1 49) = true :=
    forceHead (step8860 profile) (fun tail => tail)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (step8235 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7797 profile) u752) inv750) u749

theorem step8995 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 16), true)] := by
  classical
  by_contra hfalse
  have inv81 : truth profile.values (Atom.value 1 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), true)) (List.Mem.head _) h)
  have u750 : truth profile.values (Atom.cut 1 16 33) = true :=
    forceHead (step8943 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 1 16 33) u750) inv81

theorem step9004 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 48), true)] := by
  classical
  by_contra hfalse
  have inv113 : truth profile.values (Atom.value 1 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 48), true)) (List.Mem.head _) h)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (step8995 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 1 16 48 (by decide)) u81) inv113

theorem step9015 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 16 51), false)] := by
  classical
  by_contra hfalse
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), false)) (List.Mem.head _) h)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (step8995 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 16 51) inv1594) u81

theorem step9016 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 16 28), false)] := by
  classical
  by_contra hfalse
  have inv1595 : truth profile.values (Atom.bad 1 16 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 28), false)) (List.Mem.head _) h)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (step8995 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 16 28) inv1595) u81

theorem step9029 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 16 49), false)] := by
  classical
  by_contra hfalse
  have inv2353 : truth profile.values (Atom.bad 1 16 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 49), false)) (List.Mem.head _) h)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (step8995 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 16 49) inv2353) u81

theorem step9030 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 16 30), false)] := by
  classical
  by_contra hfalse
  have inv2354 : truth profile.values (Atom.bad 1 16 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 30), false)) (List.Mem.head _) h)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (step8995 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 16 30) inv2354) u81

theorem step9118 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 48 63), false)] := by
  classical
  by_contra hfalse
  have inv1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 48 63), false)) (List.Mem.head _) h)
  have u113 : truth profile.values (Atom.value 1 48) = true :=
    forceHead (step9004 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 1 48 63) inv1278) u113

theorem step9138 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 12), false)] := by
  classical
  by_contra hfalse
  have inv13 : truth profile.values (Atom.value 0 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 12), false)) (List.Mem.head _) h)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (step9015 profile) (fun tail => tail)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (step9016 profile) (fun tail => tail)
  have u3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    forceHead (step8888 profile) (fun tail => tail)
  have u3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    forceHead (step8889 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7294 profile) inv13) u3188) u1595) u1594) u3187

theorem step9144 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 14 47), true)] := by
  classical
  by_contra hfalse
  have inv2394 : truth profile.values (Atom.bad 0 14 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 14 47), true)) (List.Mem.head _) h)
  have u2354 : truth profile.values (Atom.bad 1 16 30) = false :=
    forceHead (step9030 profile) (fun tail => tail)
  have u3041 : truth profile.values (Atom.bad 2 33 47) = false :=
    forceHead (step8833 profile) (fun tail => tail)
  have u3042 : truth profile.values (Atom.bad 2 33 49) = false :=
    forceHead (step8197 profile) (fun tail => tail)
  have u2395 : truth profile.values (Atom.bad 0 14 30) = false :=
    forceHead (step8523 profile) (fun tail => tail)
  have u2353 : truth profile.values (Atom.bad 1 16 49) = false :=
    forceHead (step9029 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 569) u2395) inv2394) u2354) u2353) u3041) u3042

theorem step9266 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 15), true)] := by
  classical
  by_contra hfalse
  have inv2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 15), true)) (List.Mem.head _) h)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = false :=
    forceHead (step9118 profile) (fun tail => tail)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (step8623 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step8004 profile) u1278) inv2801) u2802

theorem step9289 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 14), false)] := by
  classical
  by_contra hfalse
  have inv15 : truth profile.values (Atom.value 0 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 14), false)) (List.Mem.head _) h)
  have u2394 : truth profile.values (Atom.bad 0 14 47) = true :=
    forceHead (step9144 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 0 14 47) u2394) inv15

theorem step9354 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 15), true)] := by
  classical
  by_contra hfalse
  have inv228 : truth profile.values (Atom.pool 0 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 15), true)) (List.Mem.head _) h)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = true :=
    forceHead (step9266 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 15) u2801) inv228

theorem step9444 (profile : BadProfile) : False := by
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (step9289 profile) (fun tail => tail)
  have u228 : truth profile.values (Atom.pool 0 15) = true :=
    forceHead (step9354 profile) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (step9138 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7343 profile) u15) u13) u228

end BinaryPMMS
