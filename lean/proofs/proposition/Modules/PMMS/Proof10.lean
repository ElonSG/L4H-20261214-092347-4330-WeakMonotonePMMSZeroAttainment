import PMMS.Allocation
import PMMS.Proof07
import PMMS.Proof08
import PMMS.Proof09

namespace BinaryPMMS

theorem step7640 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 14), false)] := by
  classical
  by_contra hfalse
  have inv936 : truth profile.values (Atom.pool 2 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 14), false)) (List.Mem.head _) h)
  have u934 : truth profile.values (Atom.cut 2 4 10) = false :=
    forceHead (step7579 profile) (fun tail => tail)
  have u933 : truth profile.values (Atom.cut 2 6 8) = false :=
    forceHead (step7609 profile) (fun tail => tail)
  have u935 : truth profile.values (Atom.cut 2 2 12) = false :=
    forceHead (step7560 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 14) inv936) u933) u934) u935

theorem step7643 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 44), false)] := by
  classical
  by_contra hfalse
  have inv1072 : truth profile.values (Atom.pool 2 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 44), false)) (List.Mem.head _) h)
  have u1071 : truth profile.values (Atom.cut 2 4 40) = false :=
    forceHead (step7593 profile) (fun tail => tail)
  have u1069 : truth profile.values (Atom.cut 2 12 32) = false :=
    forceHead (step7566 profile) (fun tail => tail)
  have u1070 : truth profile.values (Atom.cut 2 8 36) = false :=
    forceHead (step7623 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 44) inv1072) u1069) u1070) u1071

theorem step7644 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 9), false)] := by
  classical
  by_contra hfalse
  have inv920 : truth profile.values (Atom.pool 2 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 9), false)) (List.Mem.head _) h)
  have u919 : truth profile.values (Atom.cut 2 1 8) = false :=
    forceHead (step7605 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 2 9) inv920) u919

theorem step7645 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 10), false)] := by
  classical
  by_contra hfalse
  have inv922 : truth profile.values (Atom.pool 2 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 10), false)) (List.Mem.head _) h)
  have u921 : truth profile.values (Atom.cut 2 2 8) = false :=
    forceHead (step7606 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 2 10) inv922) u921

theorem step7646 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 24), false)] := by
  classical
  by_contra hfalse
  have inv972 : truth profile.values (Atom.pool 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 24), false)) (List.Mem.head _) h)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (step7611 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 2 24) inv972) u971

theorem step7647 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 40), false)] := by
  classical
  by_contra hfalse
  have inv1052 : truth profile.values (Atom.pool 2 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 40), false)) (List.Mem.head _) h)
  have u1051 : truth profile.values (Atom.cut 2 8 32) = false :=
    forceHead (step7619 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 2 40) inv1052) u1051

theorem step7648 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 28), false)] := by
  classical
  by_contra hfalse
  have inv1434 : truth profile.values (Atom.bad 2 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 28), false)) (List.Mem.head _) h)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (step7635 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 28) inv1434) u992

theorem step7649 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 16 28), false)] := by
  classical
  by_contra hfalse
  have inv1450 : truth profile.values (Atom.bad 2 16 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 28), false)) (List.Mem.head _) h)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (step7635 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 16 28) inv1450) u992

theorem step7650 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 8 28), false)] := by
  classical
  by_contra hfalse
  have inv1486 : truth profile.values (Atom.bad 2 8 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 8 28), false)) (List.Mem.head _) h)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (step7635 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 8 28) inv1486) u992

theorem step7651 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 24 28), false)] := by
  classical
  by_contra hfalse
  have inv1504 : truth profile.values (Atom.bad 2 24 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 28), false)) (List.Mem.head _) h)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (step7635 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 24 28) inv1504) u992

theorem step7652 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 4 28), false)] := by
  classical
  by_contra hfalse
  have inv1563 : truth profile.values (Atom.bad 2 4 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 28), false)) (List.Mem.head _) h)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (step7635 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 4 28) inv1563) u992

theorem step7653 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 20 28), false)] := by
  classical
  by_contra hfalse
  have inv1575 : truth profile.values (Atom.bad 2 20 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 28), false)) (List.Mem.head _) h)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (step7635 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 20 28) inv1575) u992

theorem step7654 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 12 28), false)] := by
  classical
  by_contra hfalse
  have inv1597 : truth profile.values (Atom.bad 2 12 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 12 28), false)) (List.Mem.head _) h)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (step7635 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 12 28) inv1597) u992

theorem step7655 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 5), false)] := by
  classical
  by_contra hfalse
  have inv1681 : truth profile.values (Atom.bad 2 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 5), false)) (List.Mem.head _) h)
  have u912 : truth profile.values (Atom.pool 2 5) = false :=
    forceHead (step7636 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 5) inv1681) u912

theorem step7657 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 1 5), false)] := by
  classical
  by_contra hfalse
  have inv3080 : truth profile.values (Atom.bad 2 1 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 5), false)) (List.Mem.head _) h)
  have u912 : truth profile.values (Atom.pool 2 5) = false :=
    forceHead (step7636 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 1 5) inv3080) u912

theorem step7658 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 6), false)] := by
  classical
  by_contra hfalse
  have inv1764 : truth profile.values (Atom.bad 2 0 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 6), false)) (List.Mem.head _) h)
  have u914 : truth profile.values (Atom.pool 2 6) = false :=
    forceHead (step7637 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 6) inv1764) u914

theorem step7660 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 2 6), false)] := by
  classical
  by_contra hfalse
  have inv2170 : truth profile.values (Atom.bad 2 2 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 6), false)) (List.Mem.head _) h)
  have u914 : truth profile.values (Atom.pool 2 6) = false :=
    forceHead (step7637 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 2 6) inv2170) u914

theorem step7661 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 12), false)] := by
  classical
  by_contra hfalse
  have inv1420 : truth profile.values (Atom.bad 2 0 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 12), false)) (List.Mem.head _) h)
  have u928 : truth profile.values (Atom.pool 2 12) = false :=
    forceHead (step7638 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 12) inv1420) u928

theorem step7664 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 13), false)] := by
  classical
  by_contra hfalse
  have inv1635 : truth profile.values (Atom.bad 2 0 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 13), false)) (List.Mem.head _) h)
  have u932 : truth profile.values (Atom.pool 2 13) = false :=
    forceHead (step7639 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 13) inv1635) u932

theorem step7666 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 4 13), false)] := by
  classical
  by_contra hfalse
  have inv1934 : truth profile.values (Atom.bad 2 4 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 13), false)) (List.Mem.head _) h)
  have u932 : truth profile.values (Atom.pool 2 13) = false :=
    forceHead (step7639 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 4 13) inv1934) u932

theorem step7667 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 12 13), false)] := by
  classical
  by_contra hfalse
  have inv2042 : truth profile.values (Atom.bad 2 12 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 12 13), false)) (List.Mem.head _) h)
  have u932 : truth profile.values (Atom.pool 2 13) = false :=
    forceHead (step7639 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 12 13) inv2042) u932

theorem step7668 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 1 13), false)] := by
  classical
  by_contra hfalse
  have inv3098 : truth profile.values (Atom.bad 2 1 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 13), false)) (List.Mem.head _) h)
  have u932 : truth profile.values (Atom.pool 2 13) = false :=
    forceHead (step7639 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 1 13) inv3098) u932

theorem step7670 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 5 13), false)] := by
  classical
  by_contra hfalse
  have inv3148 : truth profile.values (Atom.bad 2 5 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 13), false)) (List.Mem.head _) h)
  have u932 : truth profile.values (Atom.pool 2 13) = false :=
    forceHead (step7639 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 5 13) inv3148) u932

theorem step7671 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 14), false)] := by
  classical
  by_contra hfalse
  have inv1810 : truth profile.values (Atom.bad 2 0 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 14), false)) (List.Mem.head _) h)
  have u936 : truth profile.values (Atom.pool 2 14) = false :=
    forceHead (step7640 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 14) inv1810) u936

theorem step7675 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 2 14), false)] := by
  classical
  by_contra hfalse
  have inv2206 : truth profile.values (Atom.bad 2 2 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 14), false)) (List.Mem.head _) h)
  have u936 : truth profile.values (Atom.pool 2 14) = false :=
    forceHead (step7640 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 2 14) inv2206) u936

theorem step7684 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 44), false)] := by
  classical
  by_contra hfalse
  have inv1424 : truth profile.values (Atom.bad 2 0 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 44), false)) (List.Mem.head _) h)
  have u1072 : truth profile.values (Atom.pool 2 44) = false :=
    forceHead (step7643 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 44) inv1424) u1072

theorem step7690 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 12 44), false)] := by
  classical
  by_contra hfalse
  have inv1590 : truth profile.values (Atom.bad 2 12 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 12 44), false)) (List.Mem.head _) h)
  have u1072 : truth profile.values (Atom.pool 2 44) = false :=
    forceHead (step7643 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 12 44) inv1590) u1072

theorem step7691 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 9), false)] := by
  classical
  by_contra hfalse
  have inv1781 : truth profile.values (Atom.bad 2 0 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 9), false)) (List.Mem.head _) h)
  have u920 : truth profile.values (Atom.pool 2 9) = false :=
    forceHead (step7644 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 9) inv1781) u920

theorem step7693 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 1 9), false)] := by
  classical
  by_contra hfalse
  have inv3048 : truth profile.values (Atom.bad 2 1 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 9), false)) (List.Mem.head _) h)
  have u920 : truth profile.values (Atom.pool 2 9) = false :=
    forceHead (step7644 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 1 9) inv3048) u920

theorem step7694 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 10), false)] := by
  classical
  by_contra hfalse
  have inv1664 : truth profile.values (Atom.bad 2 0 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 10), false)) (List.Mem.head _) h)
  have u922 : truth profile.values (Atom.pool 2 10) = false :=
    forceHead (step7645 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 10) inv1664) u922

theorem step7696 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 2 10), false)] := by
  classical
  by_contra hfalse
  have inv2102 : truth profile.values (Atom.bad 2 2 10) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 10), false)) (List.Mem.head _) h)
  have u922 : truth profile.values (Atom.pool 2 10) = false :=
    forceHead (step7645 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 2 10) inv2102) u922

theorem step7697 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 24), false)] := by
  classical
  by_contra hfalse
  have inv1312 : truth profile.values (Atom.bad 2 0 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 24), false)) (List.Mem.head _) h)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (step7646 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 0 24) inv1312) u972

end BinaryPMMS
