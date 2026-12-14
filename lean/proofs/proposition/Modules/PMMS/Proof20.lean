import PMMS.Allocation
import PMMS.Proof14
import PMMS.Proof17
import PMMS.Proof18
import PMMS.Proof19

namespace BinaryPMMS

theorem step8175 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 52), false)] := by
  classical
  by_contra hfalse
  have inv1126 : truth profile.values (Atom.pool 2 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 52), false)) (List.Mem.head _) h)
  have u1123 : truth profile.values (Atom.cut 2 20 32) = false :=
    forceHead (step8156 profile) (fun tail => tail)
  have u1124 : truth profile.values (Atom.cut 2 16 36) = false :=
    forceHead (step8129 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7830 profile) inv1126) u1124) u1123

theorem step8176 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 56), false)] := by
  classical
  by_contra hfalse
  have inv1162 : truth profile.values (Atom.pool 2 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 56), false)) (List.Mem.head _) h)
  have u1159 : truth profile.values (Atom.cut 2 24 32) = false :=
    forceHead (step8160 profile) (fun tail => tail)
  have u1160 : truth profile.values (Atom.cut 2 16 40) = false :=
    forceHead (step8133 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7834 profile) inv1162) u1160) u1159

theorem step8186 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 33), false)] := by
  classical
  by_contra hfalse
  have inv1823 : truth profile.values (Atom.bad 2 0 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 33), false)) (List.Mem.head _) h)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (step8171 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 33) inv1823) u1026

theorem step8188 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 1 33), false)] := by
  classical
  by_contra hfalse
  have inv3035 : truth profile.values (Atom.bad 2 1 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 33), false)) (List.Mem.head _) h)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (step8171 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 1 33) inv3035) u1026

theorem step8192 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 49), false)] := by
  classical
  by_contra hfalse
  have inv1809 : truth profile.values (Atom.bad 2 0 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 49), false)) (List.Mem.head _) h)
  have u1110 : truth profile.values (Atom.pool 2 49) = false :=
    forceHead (step8173 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 49) inv1809) u1110

theorem step8197 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 33 49), false)] := by
  classical
  by_contra hfalse
  have inv3042 : truth profile.values (Atom.bad 2 33 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 49), false)) (List.Mem.head _) h)
  have u1110 : truth profile.values (Atom.pool 2 49) = false :=
    forceHead (step8173 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 33 49) inv3042) u1110

theorem step8199 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 50), false)] := by
  classical
  by_contra hfalse
  have inv1636 : truth profile.values (Atom.bad 2 0 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 50), false)) (List.Mem.head _) h)
  have u1114 : truth profile.values (Atom.pool 2 50) = false :=
    forceHead (step8174 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 50) inv1636) u1114

theorem step8200 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 32 50), false)] := by
  classical
  by_contra hfalse
  have inv1642 : truth profile.values (Atom.bad 2 32 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 32 50), false)) (List.Mem.head _) h)
  have u1114 : truth profile.values (Atom.pool 2 50) = false :=
    forceHead (step8174 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 32 50) inv1642) u1114

theorem step8204 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 34 50), false)] := by
  classical
  by_contra hfalse
  have inv2088 : truth profile.values (Atom.bad 2 34 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 34 50), false)) (List.Mem.head _) h)
  have u1114 : truth profile.values (Atom.pool 2 50) = false :=
    forceHead (step8174 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 34 50) inv2088) u1114

theorem step8206 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 52), false)] := by
  classical
  by_contra hfalse
  have inv1392 : truth profile.values (Atom.bad 2 0 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 52), false)) (List.Mem.head _) h)
  have u1126 : truth profile.values (Atom.pool 2 52) = false :=
    forceHead (step8175 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 52) inv1392) u1126

theorem step8213 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 56), false)] := by
  classical
  by_contra hfalse
  have inv1316 : truth profile.values (Atom.bad 2 0 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 56), false)) (List.Mem.head _) h)
  have u1162 : truth profile.values (Atom.pool 2 56) = false :=
    forceHead (step8176 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 56) inv1316) u1162

theorem step8215 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 16 56), false)] := by
  classical
  by_contra hfalse
  have inv1334 : truth profile.values (Atom.bad 2 16 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 56), false)) (List.Mem.head _) h)
  have u1162 : truth profile.values (Atom.pool 2 56) = false :=
    forceHead (step8176 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 16 56) inv1334) u1162

theorem step8216 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 48 56), false)] := by
  classical
  by_contra hfalse
  have inv1340 : truth profile.values (Atom.bad 2 48 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 48 56), false)) (List.Mem.head _) h)
  have u1162 : truth profile.values (Atom.pool 2 56) = false :=
    forceHead (step8176 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 48 56) inv1340) u1162

theorem step8218 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 40 56), false)] := by
  classical
  by_contra hfalse
  have inv1361 : truth profile.values (Atom.bad 2 40 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 40 56), false)) (List.Mem.head _) h)
  have u1162 : truth profile.values (Atom.pool 2 56) = false :=
    forceHead (step8176 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 40 56) inv1361) u1162

theorem step8219 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 24 56), false)] := by
  classical
  by_contra hfalse
  have inv1368 : truth profile.values (Atom.bad 2 24 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 56), false)) (List.Mem.head _) h)
  have u1162 : truth profile.values (Atom.pool 2 56) = false :=
    forceHead (step8176 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 24 56) inv1368) u1162

theorem step8220 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), false)) (List.Mem.head _) h)
  have u1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    forceHead (step8192 profile) (fun tail => tail)
  exact stripKnown (stripKnown (step8077 profile) inv97) u1809

theorem step8221 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 3 32), false)] := by
  classical
  by_contra hfalse
  have inv671 : truth profile.values (Atom.cut 1 3 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 3 32) inv671) u97

theorem step8223 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 5 32), false)] := by
  classical
  by_contra hfalse
  have inv677 : truth profile.values (Atom.cut 1 5 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 5 32) inv677) u97

theorem step8224 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 6 32), false)] := by
  classical
  by_contra hfalse
  have inv681 : truth profile.values (Atom.cut 1 6 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 6 32) inv681) u97

theorem step8225 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 7 32), false)] := by
  classical
  by_contra hfalse
  have inv685 : truth profile.values (Atom.cut 1 7 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 7 32) inv685) u97

theorem step8227 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 9 32), false)] := by
  classical
  by_contra hfalse
  have inv695 : truth profile.values (Atom.cut 1 9 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 9 32) inv695) u97

theorem step8228 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 10 32), false)] := by
  classical
  by_contra hfalse
  have inv699 : truth profile.values (Atom.cut 1 10 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 10 32) inv699) u97

theorem step8229 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 11 32), false)] := by
  classical
  by_contra hfalse
  have inv703 : truth profile.values (Atom.cut 1 11 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 11 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 11 32) inv703) u97

theorem step8230 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 12 32), false)] := by
  classical
  by_contra hfalse
  have inv711 : truth profile.values (Atom.cut 1 12 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 12 32) inv711) u97

theorem step8231 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 13 32), false)] := by
  classical
  by_contra hfalse
  have inv715 : truth profile.values (Atom.cut 1 13 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 13 32) inv715) u97

theorem step8232 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 14 32), false)] := by
  classical
  by_contra hfalse
  have inv723 : truth profile.values (Atom.cut 1 14 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 14 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 14 32) inv723) u97

theorem step8233 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 15 32), false)] := by
  classical
  by_contra hfalse
  have inv731 : truth profile.values (Atom.cut 1 15 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 15 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 15 32) inv731) u97

theorem step8234 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 16 32), false)] := by
  classical
  by_contra hfalse
  have inv747 : truth profile.values (Atom.cut 1 16 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 16 32) inv747) u97

theorem step8235 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 17 32), false)] := by
  classical
  by_contra hfalse
  have inv749 : truth profile.values (Atom.cut 1 17 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 17 32) inv749) u97

theorem step8236 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 18 32), false)] := by
  classical
  by_contra hfalse
  have inv753 : truth profile.values (Atom.cut 1 18 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 18 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 18 32) inv753) u97

theorem step8237 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 19 32), false)] := by
  classical
  by_contra hfalse
  have inv757 : truth profile.values (Atom.cut 1 19 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 19 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 19 32) inv757) u97

theorem step8238 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 20 32), false)] := by
  classical
  by_contra hfalse
  have inv765 : truth profile.values (Atom.cut 1 20 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 32), false)) (List.Mem.head _) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (step8220 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 1 20 32) inv765) u97

end BinaryPMMS
