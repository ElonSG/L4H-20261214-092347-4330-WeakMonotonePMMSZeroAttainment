import PMMS.Allocation
import PMMS.Proof17

namespace BinaryPMMS

theorem step8100 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 32), false)] := by
  classical
  by_contra hfalse
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 2 32 48 (by decide)) inv161) u177

theorem step8101 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 1 48), false)] := by
  classical
  by_contra hfalse
  have inv1109 : truth profile.values (Atom.cut 2 1 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 1 48) inv1109) u177

theorem step8102 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 48), false)] := by
  classical
  by_contra hfalse
  have inv1113 : truth profile.values (Atom.cut 2 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 2 48) inv1113) u177

theorem step8103 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 3 48), false)] := by
  classical
  by_contra hfalse
  have inv1119 : truth profile.values (Atom.cut 2 3 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 3 48) inv1119) u177

theorem step8104 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 5 48), false)] := by
  classical
  by_contra hfalse
  have inv1131 : truth profile.values (Atom.cut 2 5 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 5 48) inv1131) u177

theorem step8105 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 6 48), false)] := by
  classical
  by_contra hfalse
  have inv1139 : truth profile.values (Atom.cut 2 6 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 6 48) inv1139) u177

theorem step8106 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 7 48), false)] := by
  classical
  by_contra hfalse
  have inv1151 : truth profile.values (Atom.cut 2 7 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 7 48) inv1151) u177

theorem step8107 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 9 48), false)] := by
  classical
  by_contra hfalse
  have inv1167 : truth profile.values (Atom.cut 2 9 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 9 48) inv1167) u177

theorem step8108 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 10 48), false)] := by
  classical
  by_contra hfalse
  have inv1175 : truth profile.values (Atom.cut 2 10 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 10 48) inv1175) u177

theorem step8109 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 11 48), false)] := by
  classical
  by_contra hfalse
  have inv1187 : truth profile.values (Atom.cut 2 11 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 11 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 11 48) inv1187) u177

theorem step8110 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 13 48), false)] := by
  classical
  by_contra hfalse
  have inv1211 : truth profile.values (Atom.cut 2 13 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 13 48) inv1211) u177

theorem step8111 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 14 48), false)] := by
  classical
  by_contra hfalse
  have inv1227 : truth profile.values (Atom.cut 2 14 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 14 48), false)) (List.Mem.head _) h)
  have u177 : truth profile.values (Atom.value 2 48) = false :=
    forceHead (step8098 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 14 48) inv1227) u177

theorem step8115 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 3 16), false)] := by
  classical
  by_contra hfalse
  have inv949 : truth profile.values (Atom.cut 2 3 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 3 16) inv949) u145

theorem step8116 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 5 16), false)] := by
  classical
  by_contra hfalse
  have inv955 : truth profile.values (Atom.cut 2 5 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 5 16) inv955) u145

theorem step8117 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 6 16), false)] := by
  classical
  by_contra hfalse
  have inv959 : truth profile.values (Atom.cut 2 6 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 6 16) inv959) u145

theorem step8118 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 7 16), false)] := by
  classical
  by_contra hfalse
  have inv963 : truth profile.values (Atom.cut 2 7 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 7 16) inv963) u145

theorem step8119 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 9 16), false)] := by
  classical
  by_contra hfalse
  have inv973 : truth profile.values (Atom.cut 2 9 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 9 16) inv973) u145

theorem step8120 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 10 16), false)] := by
  classical
  by_contra hfalse
  have inv977 : truth profile.values (Atom.cut 2 10 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 10 16) inv977) u145

theorem step8121 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 11 16), false)] := by
  classical
  by_contra hfalse
  have inv981 : truth profile.values (Atom.cut 2 11 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 11 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 11 16) inv981) u145

theorem step8122 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 13 16), false)] := by
  classical
  by_contra hfalse
  have inv993 : truth profile.values (Atom.cut 2 13 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 13 16) inv993) u145

theorem step8123 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 14 16), false)] := by
  classical
  by_contra hfalse
  have inv1001 : truth profile.values (Atom.cut 2 14 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 14 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 14 16) inv1001) u145

theorem step8124 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 15 16), false)] := by
  classical
  by_contra hfalse
  have inv1009 : truth profile.values (Atom.cut 2 15 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 15 16), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 15 16) inv1009) u145

theorem step8126 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 33), false)] := by
  classical
  by_contra hfalse
  have inv1108 : truth profile.values (Atom.cut 2 16 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 33), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 33) inv1108) u145

theorem step8127 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 34), false)] := by
  classical
  by_contra hfalse
  have inv1112 : truth profile.values (Atom.cut 2 16 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 34), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 34) inv1112) u145

theorem step8128 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 35), false)] := by
  classical
  by_contra hfalse
  have inv1118 : truth profile.values (Atom.cut 2 16 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 35), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 35) inv1118) u145

theorem step8129 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 36), false)] := by
  classical
  by_contra hfalse
  have inv1124 : truth profile.values (Atom.cut 2 16 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 36), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 36) inv1124) u145

theorem step8130 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 37), false)] := by
  classical
  by_contra hfalse
  have inv1130 : truth profile.values (Atom.cut 2 16 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 37), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 37) inv1130) u145

theorem step8131 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 38), false)] := by
  classical
  by_contra hfalse
  have inv1138 : truth profile.values (Atom.cut 2 16 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 38), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 38) inv1138) u145

theorem step8132 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 39), false)] := by
  classical
  by_contra hfalse
  have inv1150 : truth profile.values (Atom.cut 2 16 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 39), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 39) inv1150) u145

theorem step8133 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 40), false)] := by
  classical
  by_contra hfalse
  have inv1160 : truth profile.values (Atom.cut 2 16 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 40), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 40) inv1160) u145

theorem step8134 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 41), false)] := by
  classical
  by_contra hfalse
  have inv1166 : truth profile.values (Atom.cut 2 16 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 41), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 41) inv1166) u145

theorem step8135 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 16 42), false)] := by
  classical
  by_contra hfalse
  have inv1174 : truth profile.values (Atom.cut 2 16 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 42), false)) (List.Mem.head _) h)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (step8099 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 16 42) inv1174) u145

end BinaryPMMS
