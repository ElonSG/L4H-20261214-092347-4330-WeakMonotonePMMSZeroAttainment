import PMMS.Allocation
import PMMS.Proof07
import PMMS.Proof08

namespace BinaryPMMS

theorem step7607 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 3 8), false)] := by
  classical
  by_contra hfalse
  have inv923 : truth profile.values (Atom.cut 2 3 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 8), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 3 8) inv923) u137

theorem step7608 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 5 8), false)] := by
  classical
  by_contra hfalse
  have inv929 : truth profile.values (Atom.cut 2 5 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 8), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 5 8) inv929) u137

theorem step7609 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 6 8), false)] := by
  classical
  by_contra hfalse
  have inv933 : truth profile.values (Atom.cut 2 6 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 8), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 6 8) inv933) u137

theorem step7610 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 7 8), false)] := by
  classical
  by_contra hfalse
  have inv937 : truth profile.values (Atom.cut 2 7 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 8), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 7 8) inv937) u137

theorem step7611 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 16), false)] := by
  classical
  by_contra hfalse
  have inv971 : truth profile.values (Atom.cut 2 8 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 16), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 16) inv971) u137

theorem step7612 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 17), false)] := by
  classical
  by_contra hfalse
  have inv974 : truth profile.values (Atom.cut 2 8 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 17), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 17) inv974) u137

theorem step7613 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 18), false)] := by
  classical
  by_contra hfalse
  have inv978 : truth profile.values (Atom.cut 2 8 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 18), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 18) inv978) u137

theorem step7614 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 19), false)] := by
  classical
  by_contra hfalse
  have inv984 : truth profile.values (Atom.cut 2 8 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 19), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 19) inv984) u137

theorem step7615 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 20), false)] := by
  classical
  by_contra hfalse
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 20) inv990) u137

theorem step7616 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 21), false)] := by
  classical
  by_contra hfalse
  have inv996 : truth profile.values (Atom.cut 2 8 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 21), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 21) inv996) u137

theorem step7617 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 22), false)] := by
  classical
  by_contra hfalse
  have inv1004 : truth profile.values (Atom.cut 2 8 22) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 22), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 22) inv1004) u137

theorem step7618 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 23), false)] := by
  classical
  by_contra hfalse
  have inv1016 : truth profile.values (Atom.cut 2 8 23) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 23), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 23) inv1016) u137

theorem step7619 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 32), false)] := by
  classical
  by_contra hfalse
  have inv1051 : truth profile.values (Atom.cut 2 8 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 32), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 32) inv1051) u137

theorem step7620 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 33), false)] := by
  classical
  by_contra hfalse
  have inv1054 : truth profile.values (Atom.cut 2 8 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 33), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 33) inv1054) u137

theorem step7621 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 34), false)] := by
  classical
  by_contra hfalse
  have inv1058 : truth profile.values (Atom.cut 2 8 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 34), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 34) inv1058) u137

theorem step7622 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 35), false)] := by
  classical
  by_contra hfalse
  have inv1064 : truth profile.values (Atom.cut 2 8 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 35), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 35) inv1064) u137

theorem step7623 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 36), false)] := by
  classical
  by_contra hfalse
  have inv1070 : truth profile.values (Atom.cut 2 8 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 36), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 36) inv1070) u137

theorem step7624 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 37), false)] := by
  classical
  by_contra hfalse
  have inv1076 : truth profile.values (Atom.cut 2 8 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 37), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 37) inv1076) u137

theorem step7625 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 38), false)] := by
  classical
  by_contra hfalse
  have inv1084 : truth profile.values (Atom.cut 2 8 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 38), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 38) inv1084) u137

theorem step7626 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 39), false)] := by
  classical
  by_contra hfalse
  have inv1096 : truth profile.values (Atom.cut 2 8 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 39), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 39) inv1096) u137

theorem step7627 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 48), false)] := by
  classical
  by_contra hfalse
  have inv1161 : truth profile.values (Atom.cut 2 8 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 48), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 48) inv1161) u137

theorem step7628 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 49), false)] := by
  classical
  by_contra hfalse
  have inv1168 : truth profile.values (Atom.cut 2 8 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 49), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 49) inv1168) u137

theorem step7629 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 50), false)] := by
  classical
  by_contra hfalse
  have inv1176 : truth profile.values (Atom.cut 2 8 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 50), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 50) inv1176) u137

theorem step7630 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 51), false)] := by
  classical
  by_contra hfalse
  have inv1190 : truth profile.values (Atom.cut 2 8 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 51), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 51) inv1190) u137

theorem step7631 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 52), false)] := by
  classical
  by_contra hfalse
  have inv1200 : truth profile.values (Atom.cut 2 8 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 52), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 52) inv1200) u137

theorem step7632 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 53), false)] := by
  classical
  by_contra hfalse
  have inv1214 : truth profile.values (Atom.cut 2 8 53) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 53), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 53) inv1214) u137

theorem step7633 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 54), false)] := by
  classical
  by_contra hfalse
  have inv1230 : truth profile.values (Atom.cut 2 8 54) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 54), false)) (List.Mem.head _) h)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (step7558 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 2 8 54) inv1230) u137

theorem step7635 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 28), false)] := by
  classical
  by_contra hfalse
  have inv992 : truth profile.values (Atom.pool 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), false)) (List.Mem.head _) h)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (step7562 profile) (fun tail => tail)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (step7615 profile) (fun tail => tail)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (step7585 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 28) inv992) u989) u990) u991

theorem step7636 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 5), false)] := by
  classical
  by_contra hfalse
  have inv912 : truth profile.values (Atom.pool 2 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 5), false)) (List.Mem.head _) h)
  have u911 : truth profile.values (Atom.cut 2 1 4) = false :=
    forceHead (step7574 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 2 5) inv912) u911

theorem step7637 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 6), false)] := by
  classical
  by_contra hfalse
  have inv914 : truth profile.values (Atom.pool 2 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 6), false)) (List.Mem.head _) h)
  have u913 : truth profile.values (Atom.cut 2 2 4) = false :=
    forceHead (step7575 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 2 6) inv914) u913

theorem step7638 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 12), false)] := by
  classical
  by_contra hfalse
  have inv928 : truth profile.values (Atom.pool 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 12), false)) (List.Mem.head _) h)
  have u927 : truth profile.values (Atom.cut 2 4 8) = false :=
    forceHead (step7577 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 2 12) inv928) u927

theorem step7639 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 13), false)] := by
  classical
  by_contra hfalse
  have inv932 : truth profile.values (Atom.pool 2 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 13), false)) (List.Mem.head _) h)
  have u930 : truth profile.values (Atom.cut 2 4 9) = false :=
    forceHead (step7578 profile) (fun tail => tail)
  have u931 : truth profile.values (Atom.cut 2 1 12) = false :=
    forceHead (step7559 profile) (fun tail => tail)
  have u929 : truth profile.values (Atom.cut 2 5 8) = false :=
    forceHead (step7608 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 13) inv932) u929) u930) u931

end BinaryPMMS
