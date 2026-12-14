import PMMS.Allocation
import PMMS.Proof07

namespace BinaryPMMS

theorem step7571 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 49), false)] := by
  classical
  by_contra hfalse
  have inv1212 : truth profile.values (Atom.cut 2 12 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 49), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 49) inv1212) u141

theorem step7572 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 12 50), false)] := by
  classical
  by_contra hfalse
  have inv1228 : truth profile.values (Atom.cut 2 12 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 12 50), false)) (List.Mem.head _) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 12 50) inv1228) u141

theorem step7574 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 1 4), false)] := by
  classical
  by_contra hfalse
  have inv911 : truth profile.values (Atom.cut 2 1 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 4), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 1 4) inv911) u133

theorem step7575 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 4), false)] := by
  classical
  by_contra hfalse
  have inv913 : truth profile.values (Atom.cut 2 2 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 4), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 2 4) inv913) u133

theorem step7576 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 3 4), false)] := by
  classical
  by_contra hfalse
  have inv915 : truth profile.values (Atom.cut 2 3 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 4), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 3 4) inv915) u133

theorem step7577 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 8), false)] := by
  classical
  by_contra hfalse
  have inv927 : truth profile.values (Atom.cut 2 4 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 8), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 8) inv927) u133

theorem step7578 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 9), false)] := by
  classical
  by_contra hfalse
  have inv930 : truth profile.values (Atom.cut 2 4 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 9), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 9) inv930) u133

theorem step7579 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 10), false)] := by
  classical
  by_contra hfalse
  have inv934 : truth profile.values (Atom.cut 2 4 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 10), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 10) inv934) u133

theorem step7580 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 11), false)] := by
  classical
  by_contra hfalse
  have inv940 : truth profile.values (Atom.cut 2 4 11) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 11), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 11) inv940) u133

theorem step7582 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 17), false)] := by
  classical
  by_contra hfalse
  have inv956 : truth profile.values (Atom.cut 2 4 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 17), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 17) inv956) u133

theorem step7583 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 18), false)] := by
  classical
  by_contra hfalse
  have inv960 : truth profile.values (Atom.cut 2 4 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 18), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 18) inv960) u133

theorem step7584 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 19), false)] := by
  classical
  by_contra hfalse
  have inv966 : truth profile.values (Atom.cut 2 4 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 19), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 19) inv966) u133

theorem step7585 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 24), false)] := by
  classical
  by_contra hfalse
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 24) inv991) u133

theorem step7586 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 25), false)] := by
  classical
  by_contra hfalse
  have inv998 : truth profile.values (Atom.cut 2 4 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 25), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 25) inv998) u133

theorem step7587 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 26), false)] := by
  classical
  by_contra hfalse
  have inv1006 : truth profile.values (Atom.cut 2 4 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 26), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 26) inv1006) u133

theorem step7588 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 27), false)] := by
  classical
  by_contra hfalse
  have inv1020 : truth profile.values (Atom.cut 2 4 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 27), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 27) inv1020) u133

theorem step7590 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 33), false)] := by
  classical
  by_contra hfalse
  have inv1036 : truth profile.values (Atom.cut 2 4 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 33), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 33) inv1036) u133

theorem step7591 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 34), false)] := by
  classical
  by_contra hfalse
  have inv1040 : truth profile.values (Atom.cut 2 4 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 34), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 34) inv1040) u133

theorem step7592 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 35), false)] := by
  classical
  by_contra hfalse
  have inv1046 : truth profile.values (Atom.cut 2 4 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 35), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 35) inv1046) u133

theorem step7593 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 40), false)] := by
  classical
  by_contra hfalse
  have inv1071 : truth profile.values (Atom.cut 2 4 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 40), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 40) inv1071) u133

theorem step7594 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 41), false)] := by
  classical
  by_contra hfalse
  have inv1078 : truth profile.values (Atom.cut 2 4 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 41), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 41) inv1078) u133

theorem step7595 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 42), false)] := by
  classical
  by_contra hfalse
  have inv1086 : truth profile.values (Atom.cut 2 4 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 42), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 42) inv1086) u133

theorem step7596 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 43), false)] := by
  classical
  by_contra hfalse
  have inv1100 : truth profile.values (Atom.cut 2 4 43) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 43), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 43) inv1100) u133

theorem step7597 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 48), false)] := by
  classical
  by_contra hfalse
  have inv1125 : truth profile.values (Atom.cut 2 4 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 48), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 48) inv1125) u133

theorem step7598 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 49), false)] := by
  classical
  by_contra hfalse
  have inv1132 : truth profile.values (Atom.cut 2 4 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 49), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 49) inv1132) u133

theorem step7599 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 50), false)] := by
  classical
  by_contra hfalse
  have inv1140 : truth profile.values (Atom.cut 2 4 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 50), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 50) inv1140) u133

theorem step7600 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 51), false)] := by
  classical
  by_contra hfalse
  have inv1154 : truth profile.values (Atom.cut 2 4 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 51), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 51) inv1154) u133

theorem step7601 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 56), false)] := by
  classical
  by_contra hfalse
  have inv1201 : truth profile.values (Atom.cut 2 4 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 56), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 56) inv1201) u133

theorem step7602 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 57), false)] := by
  classical
  by_contra hfalse
  have inv1216 : truth profile.values (Atom.cut 2 4 57) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 57), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 57) inv1216) u133

theorem step7603 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 58), false)] := by
  classical
  by_contra hfalse
  have inv1232 : truth profile.values (Atom.cut 2 4 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 58), false)) (List.Mem.head _) h)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (step7557 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 4 58) inv1232) u133

theorem step7605 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 1 8), false)] := by
  classical
  by_contra hfalse
  have inv919 : truth profile.values (Atom.cut 2 1 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 8), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 1 8) inv919) u137

theorem step7606 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 8), false)] := by
  classical
  by_contra hfalse
  have inv921 : truth profile.values (Atom.cut 2 2 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 8), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 2 8) inv921) u137

end BinaryPMMS
