import PMMS.Allocation
import PMMS.Proof17
import PMMS.Proof18

namespace BinaryPMMS

theorem step8136 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 43), false)] := by
  classical
  by_contra hfalse
  have inv1186 : truth profile.values (Atom.cut 2 16 43) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 43), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 43) inv1186) u145

theorem step8137 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 44), false)] := by
  classical
  by_contra hfalse
  have inv1198 : truth profile.values (Atom.cut 2 16 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 44), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 44) inv1198) u145

theorem step8138 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 45), false)] := by
  classical
  by_contra hfalse
  have inv1210 : truth profile.values (Atom.cut 2 16 45) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 45), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 45) inv1210) u145

theorem step8139 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 46), false)] := by
  classical
  by_contra hfalse
  have inv1226 : truth profile.values (Atom.cut 2 16 46) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 46), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 46) inv1226) u145

theorem step8141 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 1 32), false)] := by
  classical
  by_contra hfalse
  have inv1025 : truth profile.values (Atom.cut 2 1 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 1 32) inv1025) u161

theorem step8143 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 3 32), false)] := by
  classical
  by_contra hfalse
  have inv1029 : truth profile.values (Atom.cut 2 3 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 3 32) inv1029) u161

theorem step8144 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 5 32), false)] := by
  classical
  by_contra hfalse
  have inv1035 : truth profile.values (Atom.cut 2 5 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 5 32) inv1035) u161

theorem step8145 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 6 32), false)] := by
  classical
  by_contra hfalse
  have inv1039 : truth profile.values (Atom.cut 2 6 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 6 32) inv1039) u161

theorem step8146 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 7 32), false)] := by
  classical
  by_contra hfalse
  have inv1043 : truth profile.values (Atom.cut 2 7 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 7 32) inv1043) u161

theorem step8147 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 9 32), false)] := by
  classical
  by_contra hfalse
  have inv1053 : truth profile.values (Atom.cut 2 9 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 9 32) inv1053) u161

theorem step8148 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 10 32), false)] := by
  classical
  by_contra hfalse
  have inv1057 : truth profile.values (Atom.cut 2 10 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 10 32) inv1057) u161

theorem step8149 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 11 32), false)] := by
  classical
  by_contra hfalse
  have inv1061 : truth profile.values (Atom.cut 2 11 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 11 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 11 32) inv1061) u161

theorem step8150 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 13 32), false)] := by
  classical
  by_contra hfalse
  have inv1073 : truth profile.values (Atom.cut 2 13 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 13 32) inv1073) u161

theorem step8151 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 14 32), false)] := by
  classical
  by_contra hfalse
  have inv1081 : truth profile.values (Atom.cut 2 14 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 14 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 14 32) inv1081) u161

theorem step8152 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 15 32), false)] := by
  classical
  by_contra hfalse
  have inv1089 : truth profile.values (Atom.cut 2 15 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 15 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 15 32) inv1089) u161

theorem step8153 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 17 32), false)] := by
  classical
  by_contra hfalse
  have inv1107 : truth profile.values (Atom.cut 2 17 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 17 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 17 32) inv1107) u161

theorem step8154 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 18 32), false)] := by
  classical
  by_contra hfalse
  have inv1111 : truth profile.values (Atom.cut 2 18 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 18 32) inv1111) u161

theorem step8155 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 19 32), false)] := by
  classical
  by_contra hfalse
  have inv1115 : truth profile.values (Atom.cut 2 19 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 19 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 19 32) inv1115) u161

theorem step8156 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 20 32), false)] := by
  classical
  by_contra hfalse
  have inv1123 : truth profile.values (Atom.cut 2 20 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 20 32) inv1123) u161

theorem step8157 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 21 32), false)] := by
  classical
  by_contra hfalse
  have inv1127 : truth profile.values (Atom.cut 2 21 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 21 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 21 32) inv1127) u161

theorem step8158 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 22 32), false)] := by
  classical
  by_contra hfalse
  have inv1135 : truth profile.values (Atom.cut 2 22 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 22 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 22 32) inv1135) u161

theorem step8159 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 23 32), false)] := by
  classical
  by_contra hfalse
  have inv1143 : truth profile.values (Atom.cut 2 23 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 23 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 23 32) inv1143) u161

theorem step8160 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 24 32), false)] := by
  classical
  by_contra hfalse
  have inv1159 : truth profile.values (Atom.cut 2 24 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 24 32) inv1159) u161

theorem step8161 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 25 32), false)] := by
  classical
  by_contra hfalse
  have inv1163 : truth profile.values (Atom.cut 2 25 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 25 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 25 32) inv1163) u161

theorem step8162 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 26 32), false)] := by
  classical
  by_contra hfalse
  have inv1171 : truth profile.values (Atom.cut 2 26 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 26 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 26 32) inv1171) u161

theorem step8163 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 27 32), false)] := by
  classical
  by_contra hfalse
  have inv1179 : truth profile.values (Atom.cut 2 27 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 27 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 27 32) inv1179) u161

theorem step8164 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 28 32), false)] := by
  classical
  by_contra hfalse
  have inv1195 : truth profile.values (Atom.cut 2 28 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 28 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 28 32) inv1195) u161

theorem step8165 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 29 32), false)] := by
  classical
  by_contra hfalse
  have inv1203 : truth profile.values (Atom.cut 2 29 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 29 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 29 32) inv1203) u161

theorem step8166 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 30 32), false)] := by
  classical
  by_contra hfalse
  have inv1219 : truth profile.values (Atom.cut 2 30 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 30 32), false)) (List.Mem.head _) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step8100 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 30 32) inv1219) u161

theorem step8171 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 33), false)] := by
  classical
  by_contra hfalse
  have inv1026 : truth profile.values (Atom.pool 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 33), false)) (List.Mem.head _) h)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (step8141 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 2 33) inv1026) u1025

theorem step8173 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 49), false)] := by
  classical
  by_contra hfalse
  have inv1110 : truth profile.values (Atom.pool 2 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 49), false)) (List.Mem.head _) h)
  have u1107 : truth profile.values (Atom.cut 2 17 32) = false :=
    forceHead (step8153 profile) (fun tail => tail)
  have u1108 : truth profile.values (Atom.cut 2 16 33) = false :=
    forceHead (step8126 profile) (fun tail => tail)
  have u1109 : truth profile.values (Atom.cut 2 1 48) = false :=
    forceHead (step8101 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 49) inv1110) u1107) u1108) u1109

theorem step8174 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 50), false)] := by
  classical
  by_contra hfalse
  have inv1114 : truth profile.values (Atom.pool 2 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 50), false)) (List.Mem.head _) h)
  have u1111 : truth profile.values (Atom.cut 2 18 32) = false :=
    forceHead (step8154 profile) (fun tail => tail)
  have u1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    forceHead (step8127 profile) (fun tail => tail)
  have u1113 : truth profile.values (Atom.cut 2 2 48) = false :=
    forceHead (step8102 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 50) inv1114) u1111) u1112) u1113

end BinaryPMMS
