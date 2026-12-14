import PMMS.Allocation
import PMMS.Proof07
import PMMS.Proof08
import PMMS.Proof09
import PMMS.Proof10

namespace BinaryPMMS

theorem step7810 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 1 10), true), ((Atom.pool 2 11), false), ((Atom.cut 2 2 9), true)] := by
  classical
  by_contra hfalse
  have inv925 : truth profile.values (Atom.cut 2 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 10), true)) (List.Mem.head _) h)
  have inv926 : truth profile.values (Atom.pool 2 11) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 11), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv924 : truth profile.values (Atom.cut 2 2 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u923 : truth profile.values (Atom.cut 2 3 8) = false :=
    forceHead (step7607 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 11) inv926) u923) inv924) inv925

theorem step7811 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 5 10), true), ((Atom.cut 2 6 9), true), ((Atom.cut 2 1 14), true), ((Atom.cut 2 2 13), true), ((Atom.pool 2 15), false)] := by
  classical
  by_contra hfalse
  have inv939 : truth profile.values (Atom.cut 2 5 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 10), true)) (List.Mem.head _) h)
  have inv938 : truth profile.values (Atom.cut 2 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 9), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv943 : truth profile.values (Atom.cut 2 1 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv942 : truth profile.values (Atom.cut 2 2 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv944 : truth profile.values (Atom.pool 2 15) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 15), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u941 : truth profile.values (Atom.cut 2 3 12) = false :=
    forceHead (step7561 profile) (fun tail => tail)
  have u937 : truth profile.values (Atom.cut 2 7 8) = false :=
    forceHead (step7610 profile) (fun tail => tail)
  have u940 : truth profile.values (Atom.cut 2 4 11) = false :=
    forceHead (step7580 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 15) inv944) u937) inv938) inv939) u940) u941) inv942) inv943

theorem step7812 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 21), false), ((Atom.cut 2 1 20), true), ((Atom.cut 2 5 16), true)] := by
  classical
  by_contra hfalse
  have inv958 : truth profile.values (Atom.pool 2 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 21), false)) (List.Mem.head _) h)
  have inv957 : truth profile.values (Atom.cut 2 1 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 20), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv955 : truth profile.values (Atom.cut 2 5 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u956 : truth profile.values (Atom.cut 2 4 17) = false :=
    forceHead (step7582 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 21) inv958) inv955) u956) inv957

theorem step7813 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 22), false), ((Atom.cut 2 6 16), true), ((Atom.cut 2 2 20), true)] := by
  classical
  by_contra hfalse
  have inv962 : truth profile.values (Atom.pool 2 22) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 22), false)) (List.Mem.head _) h)
  have inv959 : truth profile.values (Atom.cut 2 6 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv961 : truth profile.values (Atom.cut 2 2 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u960 : truth profile.values (Atom.cut 2 4 18) = false :=
    forceHead (step7583 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 22) inv962) inv959) u960) inv961

theorem step7814 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 5 18), true), ((Atom.cut 2 6 17), true), ((Atom.cut 2 1 22), true), ((Atom.cut 2 2 21), true), ((Atom.cut 2 7 16), true), ((Atom.cut 2 3 20), true), ((Atom.pool 2 23), false)] := by
  classical
  by_contra hfalse
  have inv965 : truth profile.values (Atom.cut 2 5 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 18), true)) (List.Mem.head _) h)
  have inv964 : truth profile.values (Atom.cut 2 6 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 17), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv969 : truth profile.values (Atom.cut 2 1 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv968 : truth profile.values (Atom.cut 2 2 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv963 : truth profile.values (Atom.cut 2 7 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv967 : truth profile.values (Atom.cut 2 3 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv970 : truth profile.values (Atom.pool 2 23) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 23), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u966 : truth profile.values (Atom.cut 2 4 19) = false :=
    forceHead (step7584 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 23) inv970) inv963) inv964) inv965) u966) inv967) inv968) inv969

theorem step7815 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 25), false), ((Atom.cut 2 1 24), true), ((Atom.cut 2 9 16), true)] := by
  classical
  by_contra hfalse
  have inv976 : truth profile.values (Atom.pool 2 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 25), false)) (List.Mem.head _) h)
  have inv975 : truth profile.values (Atom.cut 2 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv973 : truth profile.values (Atom.cut 2 9 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u974 : truth profile.values (Atom.cut 2 8 17) = false :=
    forceHead (step7612 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 25) inv976) inv973) u974) inv975

theorem step7816 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 26), false), ((Atom.cut 2 10 16), true), ((Atom.cut 2 2 24), true)] := by
  classical
  by_contra hfalse
  have inv980 : truth profile.values (Atom.pool 2 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 26), false)) (List.Mem.head _) h)
  have inv977 : truth profile.values (Atom.cut 2 10 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv979 : truth profile.values (Atom.cut 2 2 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (step7613 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 26) inv980) inv977) u978) inv979

theorem step7817 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 10 17), true), ((Atom.cut 2 9 18), true), ((Atom.pool 2 27), false), ((Atom.cut 2 11 16), true), ((Atom.cut 2 3 24), true), ((Atom.cut 2 1 26), true), ((Atom.cut 2 2 25), true)] := by
  classical
  by_contra hfalse
  have inv982 : truth profile.values (Atom.cut 2 10 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 17), true)) (List.Mem.head _) h)
  have inv983 : truth profile.values (Atom.cut 2 9 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 18), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv988 : truth profile.values (Atom.pool 2 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 27), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv981 : truth profile.values (Atom.cut 2 11 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 11 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv985 : truth profile.values (Atom.cut 2 3 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv987 : truth profile.values (Atom.cut 2 1 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv986 : truth profile.values (Atom.cut 2 2 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (step7614 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 27) inv988) inv981) inv982) inv983) u984) inv985) inv986) inv987

theorem step7818 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 9 20), true), ((Atom.cut 2 1 28), true), ((Atom.cut 2 13 16), true), ((Atom.cut 2 5 24), true), ((Atom.pool 2 29), false)] := by
  classical
  by_contra hfalse
  have inv995 : truth profile.values (Atom.cut 2 9 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 20), true)) (List.Mem.head _) h)
  have inv999 : truth profile.values (Atom.cut 2 1 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv993 : truth profile.values (Atom.cut 2 13 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv997 : truth profile.values (Atom.cut 2 5 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1000 : truth profile.values (Atom.pool 2 29) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 29), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (step7616 profile) (fun tail => tail)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (step7563 profile) (fun tail => tail)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (step7586 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 29) inv1000) inv993) u994) inv995) u996) inv997) u998) inv999

theorem step7819 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 30), false), ((Atom.cut 2 10 20), true), ((Atom.cut 2 6 24), true), ((Atom.cut 2 14 16), true), ((Atom.cut 2 2 28), true)] := by
  classical
  by_contra hfalse
  have inv1008 : truth profile.values (Atom.pool 2 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 30), false)) (List.Mem.head _) h)
  have inv1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 20), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 14 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (step7617 profile) (fun tail => tail)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (step7564 profile) (fun tail => tail)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (step7587 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 30) inv1008) inv1001) u1002) inv1003) u1004) inv1005) u1006) inv1007

theorem step7820 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 13 18), true), ((Atom.cut 2 10 21), true), ((Atom.cut 2 5 26), true), ((Atom.cut 2 15 16), true), ((Atom.cut 2 2 29), true), ((Atom.pool 2 31), false), ((Atom.cut 2 11 20), true), ((Atom.cut 2 14 17), true), ((Atom.cut 2 6 25), true), ((Atom.cut 2 7 24), true), ((Atom.cut 2 3 28), true), ((Atom.cut 2 9 22), true), ((Atom.cut 2 1 30), true)] := by
  classical
  by_contra hfalse
  have inv1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 18), true)) (List.Mem.head _) h)
  have inv1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 21), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 15 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1024 : truth profile.values (Atom.pool 2 31) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 31), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 11 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 14 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 30), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (step7565 profile) (fun tail => tail)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (step7618 profile) (fun tail => tail)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (step7588 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 31) inv1024) inv1009) inv1010) inv1011) u1012) inv1013) inv1014) inv1015) u1016) inv1017) inv1018) inv1019) u1020) inv1021) inv1022) inv1023

theorem step7821 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 1 36), true), ((Atom.pool 2 37), false), ((Atom.cut 2 5 32), true)] := by
  classical
  by_contra hfalse
  have inv1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 36), true)) (List.Mem.head _) h)
  have inv1038 : truth profile.values (Atom.pool 2 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 37), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (step7590 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 37) inv1038) inv1035) u1036) inv1037

theorem step7822 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 36), true), ((Atom.pool 2 38), false), ((Atom.cut 2 6 32), true)] := by
  classical
  by_contra hfalse
  have inv1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 36), true)) (List.Mem.head _) h)
  have inv1042 : truth profile.values (Atom.pool 2 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 38), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1040 : truth profile.values (Atom.cut 2 4 34) = false :=
    forceHead (step7591 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 38) inv1042) inv1039) u1040) inv1041

theorem step7823 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 3 36), true), ((Atom.pool 2 39), false), ((Atom.cut 2 6 33), true), ((Atom.cut 2 5 34), true), ((Atom.cut 2 7 32), true), ((Atom.cut 2 1 38), true), ((Atom.cut 2 2 37), true)] := by
  classical
  by_contra hfalse
  have inv1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 36), true)) (List.Mem.head _) h)
  have inv1050 : truth profile.values (Atom.pool 2 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 39), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (step7592 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 39) inv1050) inv1043) inv1044) inv1045) u1046) inv1047) inv1048) inv1049

theorem step7824 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 41), false), ((Atom.cut 2 1 40), true), ((Atom.cut 2 9 32), true)] := by
  classical
  by_contra hfalse
  have inv1056 : truth profile.values (Atom.pool 2 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 41), false)) (List.Mem.head _) h)
  have inv1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 40), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1054 : truth profile.values (Atom.cut 2 8 33) = false :=
    forceHead (step7620 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 41) inv1056) inv1053) u1054) inv1055

theorem step7825 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 2 40), true), ((Atom.pool 2 42), false), ((Atom.cut 2 10 32), true)] := by
  classical
  by_contra hfalse
  have inv1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 40), true)) (List.Mem.head _) h)
  have inv1060 : truth profile.values (Atom.pool 2 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 42), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1058 : truth profile.values (Atom.cut 2 8 34) = false :=
    forceHead (step7621 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 42) inv1060) inv1057) u1058) inv1059

theorem step7826 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 3 40), true), ((Atom.pool 2 43), false), ((Atom.cut 2 1 42), true), ((Atom.cut 2 9 34), true), ((Atom.cut 2 10 33), true), ((Atom.cut 2 2 41), true), ((Atom.cut 2 11 32), true)] := by
  classical
  by_contra hfalse
  have inv1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 40), true)) (List.Mem.head _) h)
  have inv1068 : truth profile.values (Atom.pool 2 43) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 43), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 11 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u1064 : truth profile.values (Atom.cut 2 8 35) = false :=
    forceHead (step7622 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 43) inv1068) inv1061) inv1062) inv1063) u1064) inv1065) inv1066) inv1067

theorem step7827 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 45), false), ((Atom.cut 2 9 36), true), ((Atom.cut 2 5 40), true), ((Atom.cut 2 1 44), true), ((Atom.cut 2 13 32), true)] := by
  classical
  by_contra hfalse
  have inv1080 : truth profile.values (Atom.pool 2 45) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 45), false)) (List.Mem.head _) h)
  have inv1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 36), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1074 : truth profile.values (Atom.cut 2 12 33) = false :=
    forceHead (step7567 profile) (fun tail => tail)
  have u1076 : truth profile.values (Atom.cut 2 8 37) = false :=
    forceHead (step7624 profile) (fun tail => tail)
  have u1078 : truth profile.values (Atom.cut 2 4 41) = false :=
    forceHead (step7594 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 45) inv1080) inv1073) u1074) inv1075) u1076) inv1077) u1078) inv1079

theorem step7828 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 10 36), true), ((Atom.cut 2 6 40), true), ((Atom.cut 2 2 44), true), ((Atom.pool 2 46), false), ((Atom.cut 2 14 32), true)] := by
  classical
  by_contra hfalse
  have inv1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 36), true)) (List.Mem.head _) h)
  have inv1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 40), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1088 : truth profile.values (Atom.pool 2 46) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 46), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 14 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (step7568 profile) (fun tail => tail)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (step7625 profile) (fun tail => tail)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (step7595 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 46) inv1088) inv1081) u1082) inv1083) u1084) inv1085) u1086) inv1087

theorem step7829 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 7 40), true), ((Atom.pool 2 47), false), ((Atom.cut 2 10 37), true), ((Atom.cut 2 15 32), true), ((Atom.cut 2 2 45), true), ((Atom.cut 2 1 46), true), ((Atom.cut 2 3 44), true), ((Atom.cut 2 14 33), true), ((Atom.cut 2 11 36), true), ((Atom.cut 2 9 38), true), ((Atom.cut 2 13 34), true), ((Atom.cut 2 5 42), true), ((Atom.cut 2 6 41), true)] := by
  classical
  by_contra hfalse
  have inv1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 40), true)) (List.Mem.head _) h)
  have inv1104 : truth profile.values (Atom.pool 2 47) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 47), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 15 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 45), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 14 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 11 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (step7569 profile) (fun tail => tail)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (step7626 profile) (fun tail => tail)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (step7596 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 47) inv1104) inv1089) inv1090) inv1091) u1092) inv1093) inv1094) inv1095) u1096) inv1097) inv1098) inv1099) u1100) inv1101) inv1102) inv1103

theorem step7830 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 52), false), ((Atom.cut 2 16 36), true), ((Atom.cut 2 20 32), true)] := by
  classical
  by_contra hfalse
  have inv1126 : truth profile.values (Atom.pool 2 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 52), false)) (List.Mem.head _) h)
  have inv1124 : truth profile.values (Atom.cut 2 16 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 36), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1123 : truth profile.values (Atom.cut 2 20 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1125 : truth profile.values (Atom.cut 2 4 48) = false :=
    forceHead (step7597 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 52) inv1126) inv1123) inv1124) u1125

theorem step7831 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 53), false), ((Atom.cut 2 17 36), true), ((Atom.cut 2 20 33), true), ((Atom.cut 2 16 37), true), ((Atom.cut 2 21 32), true), ((Atom.cut 2 1 52), true), ((Atom.cut 2 5 48), true)] := by
  classical
  by_contra hfalse
  have inv1134 : truth profile.values (Atom.pool 2 53) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 53), false)) (List.Mem.head _) h)
  have inv1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 17 36), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 21 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u1132 : truth profile.values (Atom.cut 2 4 49) = false :=
    forceHead (step7598 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 53) inv1134) inv1127) inv1128) inv1129) inv1130) inv1131) u1132) inv1133

theorem step7832 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 18 36), true), ((Atom.cut 2 6 48), true), ((Atom.cut 2 20 34), true), ((Atom.cut 2 16 38), true), ((Atom.cut 2 22 32), true), ((Atom.pool 2 54), false), ((Atom.cut 2 2 52), true)] := by
  classical
  by_contra hfalse
  have inv1137 : truth profile.values (Atom.cut 2 18 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 36), true)) (List.Mem.head _) h)
  have inv1139 : truth profile.values (Atom.cut 2 6 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 48), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1136 : truth profile.values (Atom.cut 2 20 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1138 : truth profile.values (Atom.cut 2 16 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1135 : truth profile.values (Atom.cut 2 22 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 22 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1142 : truth profile.values (Atom.pool 2 54) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 54), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1141 : truth profile.values (Atom.cut 2 2 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u1140 : truth profile.values (Atom.cut 2 4 50) = false :=
    forceHead (step7599 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 54) inv1142) inv1135) inv1136) inv1137) inv1138) inv1139) u1140) inv1141

theorem step7833 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 55), false), ((Atom.cut 2 18 37), true), ((Atom.cut 2 17 38), true), ((Atom.cut 2 23 32), true), ((Atom.cut 2 20 35), true), ((Atom.cut 2 5 50), true), ((Atom.cut 2 2 53), true), ((Atom.cut 2 21 34), true), ((Atom.cut 2 16 39), true), ((Atom.cut 2 7 48), true), ((Atom.cut 2 22 33), true), ((Atom.cut 2 19 36), true), ((Atom.cut 2 6 49), true), ((Atom.cut 2 3 52), true), ((Atom.cut 2 1 54), true)] := by
  classical
  by_contra hfalse
  have inv1158 : truth profile.values (Atom.pool 2 55) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 55), false)) (List.Mem.head _) h)
  have inv1148 : truth profile.values (Atom.cut 2 18 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 37), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1149 : truth profile.values (Atom.cut 2 17 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 17 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1143 : truth profile.values (Atom.cut 2 23 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 23 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1146 : truth profile.values (Atom.cut 2 20 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1153 : truth profile.values (Atom.cut 2 5 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1156 : truth profile.values (Atom.cut 2 2 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1145 : truth profile.values (Atom.cut 2 21 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 21 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1150 : truth profile.values (Atom.cut 2 16 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1151 : truth profile.values (Atom.cut 2 7 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 7 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1144 : truth profile.values (Atom.cut 2 22 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 22 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1147 : truth profile.values (Atom.cut 2 19 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 19 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1152 : truth profile.values (Atom.cut 2 6 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv1155 : truth profile.values (Atom.cut 2 3 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv1157 : truth profile.values (Atom.cut 2 1 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have u1154 : truth profile.values (Atom.cut 2 4 51) = false :=
    forceHead (step7600 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 55) inv1158) inv1143) inv1144) inv1145) inv1146) inv1147) inv1148) inv1149) inv1150) inv1151) inv1152) inv1153) u1154) inv1155) inv1156) inv1157

theorem step7834 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 56), false), ((Atom.cut 2 16 40), true), ((Atom.cut 2 24 32), true)] := by
  classical
  by_contra hfalse
  have inv1162 : truth profile.values (Atom.pool 2 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 56), false)) (List.Mem.head _) h)
  have inv1160 : truth profile.values (Atom.cut 2 16 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 40), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1159 : truth profile.values (Atom.cut 2 24 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1161 : truth profile.values (Atom.cut 2 8 48) = false :=
    forceHead (step7627 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 56) inv1162) inv1159) inv1160) u1161

theorem step7835 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 17 40), true), ((Atom.pool 2 57), false), ((Atom.cut 2 16 41), true), ((Atom.cut 2 25 32), true), ((Atom.cut 2 24 33), true), ((Atom.cut 2 1 56), true), ((Atom.cut 2 9 48), true)] := by
  classical
  by_contra hfalse
  have inv1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 17 40), true)) (List.Mem.head _) h)
  have inv1170 : truth profile.values (Atom.pool 2 57) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 57), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 25 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u1168 : truth profile.values (Atom.cut 2 8 49) = false :=
    forceHead (step7628 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 57) inv1170) inv1163) inv1164) inv1165) inv1166) inv1167) u1168) inv1169

theorem step7836 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 18 40), true), ((Atom.pool 2 58), false), ((Atom.cut 2 24 34), true), ((Atom.cut 2 16 42), true), ((Atom.cut 2 2 56), true), ((Atom.cut 2 10 48), true), ((Atom.cut 2 26 32), true)] := by
  classical
  by_contra hfalse
  have inv1173 : truth profile.values (Atom.cut 2 18 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 40), true)) (List.Mem.head _) h)
  have inv1178 : truth profile.values (Atom.pool 2 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 58), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 26 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u1176 : truth profile.values (Atom.cut 2 8 50) = false :=
    forceHead (step7629 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 58) inv1178) inv1171) inv1172) inv1173) inv1174) inv1175) u1176) inv1177

theorem step7837 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 19 40), true), ((Atom.cut 2 26 33), true), ((Atom.cut 2 27 32), true), ((Atom.cut 2 2 57), true), ((Atom.cut 2 16 43), true), ((Atom.cut 2 24 35), true), ((Atom.cut 2 17 42), true), ((Atom.cut 2 25 34), true), ((Atom.cut 2 18 41), true), ((Atom.cut 2 10 49), true), ((Atom.cut 2 9 50), true), ((Atom.cut 2 11 48), true), ((Atom.cut 2 3 56), true), ((Atom.cut 2 1 58), true), ((Atom.pool 2 59), false)] := by
  classical
  by_contra hfalse
  have inv1183 : truth profile.values (Atom.cut 2 19 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 19 40), true)) (List.Mem.head _) h)
  have inv1180 : truth profile.values (Atom.cut 2 26 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 26 33), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1179 : truth profile.values (Atom.cut 2 27 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 27 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1192 : truth profile.values (Atom.cut 2 2 57) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 57), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1186 : truth profile.values (Atom.cut 2 16 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1182 : truth profile.values (Atom.cut 2 24 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1185 : truth profile.values (Atom.cut 2 17 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 17 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1181 : truth profile.values (Atom.cut 2 25 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 25 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1184 : truth profile.values (Atom.cut 2 18 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1188 : truth profile.values (Atom.cut 2 10 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1189 : truth profile.values (Atom.cut 2 9 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1187 : truth profile.values (Atom.cut 2 11 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 11 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1191 : truth profile.values (Atom.cut 2 3 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 3 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv1193 : truth profile.values (Atom.cut 2 1 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv1194 : truth profile.values (Atom.pool 2 59) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 59), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have u1190 : truth profile.values (Atom.cut 2 8 51) = false :=
    forceHead (step7630 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 59) inv1194) inv1179) inv1180) inv1181) inv1182) inv1183) inv1184) inv1185) inv1186) inv1187) inv1188) inv1189) u1190) inv1191) inv1192) inv1193

theorem step7838 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 2 60), false), ((Atom.cut 2 20 40), true), ((Atom.cut 2 16 44), true), ((Atom.cut 2 24 36), true), ((Atom.cut 2 28 32), true)] := by
  classical
  by_contra hfalse
  have inv1202 : truth profile.values (Atom.pool 2 60) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 60), false)) (List.Mem.head _) h)
  have inv1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 40), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 28 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1199 : truth profile.values (Atom.cut 2 12 48) = false :=
    forceHead (step7570 profile) (fun tail => tail)
  have u1200 : truth profile.values (Atom.cut 2 8 52) = false :=
    forceHead (step7631 profile) (fun tail => tail)
  have u1201 : truth profile.values (Atom.cut 2 4 56) = false :=
    forceHead (step7601 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 60) inv1202) inv1195) inv1196) inv1197) inv1198) u1199) u1200) u1201

theorem step7839 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 25 36), true), ((Atom.cut 2 17 44), true), ((Atom.cut 2 28 33), true), ((Atom.cut 2 20 41), true), ((Atom.cut 2 24 37), true), ((Atom.cut 2 21 40), true), ((Atom.cut 2 29 32), true), ((Atom.pool 2 61), false), ((Atom.cut 2 16 45), true), ((Atom.cut 2 9 52), true), ((Atom.cut 2 13 48), true), ((Atom.cut 2 5 56), true), ((Atom.cut 2 1 60), true)] := by
  classical
  by_contra hfalse
  have inv1205 : truth profile.values (Atom.cut 2 25 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 25 36), true)) (List.Mem.head _) h)
  have inv1209 : truth profile.values (Atom.cut 2 17 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 17 44), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1204 : truth profile.values (Atom.cut 2 28 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 28 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1208 : truth profile.values (Atom.cut 2 20 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1206 : truth profile.values (Atom.cut 2 24 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1207 : truth profile.values (Atom.cut 2 21 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 21 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1203 : truth profile.values (Atom.cut 2 29 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 29 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1218 : truth profile.values (Atom.pool 2 61) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 61), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1210 : truth profile.values (Atom.cut 2 16 45) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 45), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1213 : truth profile.values (Atom.cut 2 9 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1211 : truth profile.values (Atom.cut 2 13 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 13 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1215 : truth profile.values (Atom.cut 2 5 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 5 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1217 : truth profile.values (Atom.cut 2 1 60) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 60), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u1214 : truth profile.values (Atom.cut 2 8 53) = false :=
    forceHead (step7632 profile) (fun tail => tail)
  have u1212 : truth profile.values (Atom.cut 2 12 49) = false :=
    forceHead (step7571 profile) (fun tail => tail)
  have u1216 : truth profile.values (Atom.cut 2 4 57) = false :=
    forceHead (step7602 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 61) inv1218) inv1203) inv1204) inv1205) inv1206) inv1207) inv1208) inv1209) inv1210) inv1211) u1212) inv1213) u1214) inv1215) u1216) inv1217

theorem step7840 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 26 36), true), ((Atom.pool 2 62), false), ((Atom.cut 2 28 34), true), ((Atom.cut 2 2 60), true), ((Atom.cut 2 22 40), true), ((Atom.cut 2 20 42), true), ((Atom.cut 2 24 38), true), ((Atom.cut 2 16 46), true), ((Atom.cut 2 10 52), true), ((Atom.cut 2 18 44), true), ((Atom.cut 2 14 48), true), ((Atom.cut 2 6 56), true), ((Atom.cut 2 30 32), true)] := by
  classical
  by_contra hfalse
  have inv1221 : truth profile.values (Atom.cut 2 26 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 26 36), true)) (List.Mem.head _) h)
  have inv1234 : truth profile.values (Atom.pool 2 62) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 62), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1220 : truth profile.values (Atom.cut 2 28 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 28 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1233 : truth profile.values (Atom.cut 2 2 60) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 60), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1223 : truth profile.values (Atom.cut 2 22 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 22 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1224 : truth profile.values (Atom.cut 2 20 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 20 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1222 : truth profile.values (Atom.cut 2 24 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1226 : truth profile.values (Atom.cut 2 16 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1229 : truth profile.values (Atom.cut 2 10 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 10 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1225 : truth profile.values (Atom.cut 2 18 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 18 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1227 : truth profile.values (Atom.cut 2 14 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 14 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1231 : truth profile.values (Atom.cut 2 6 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 6 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1219 : truth profile.values (Atom.cut 2 30 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 30 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u1230 : truth profile.values (Atom.cut 2 8 54) = false :=
    forceHead (step7633 profile) (fun tail => tail)
  have u1228 : truth profile.values (Atom.cut 2 12 50) = false :=
    forceHead (step7572 profile) (fun tail => tail)
  have u1232 : truth profile.values (Atom.cut 2 4 58) = false :=
    forceHead (step7603 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 62) inv1234) inv1219) inv1220) inv1221) inv1222) inv1223) inv1224) inv1225) inv1226) inv1227) u1228) inv1229) u1230) inv1231) u1232) inv1233

theorem step7844 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 39), true), ((Atom.bad 1 24 63), true), ((Atom.bad 0 39 63), true)] := by
  classical
  by_contra hfalse
  have inv1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 39), true)) (List.Mem.head _) h)
  have inv1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 24 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 39 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (step7697 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) inv1309) inv1310) inv1311) u1312

end BinaryPMMS
