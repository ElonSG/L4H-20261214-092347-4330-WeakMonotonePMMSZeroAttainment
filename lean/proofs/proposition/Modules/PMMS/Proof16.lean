import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof03
import PMMS.Proof04
import PMMS.Proof05
import PMMS.Proof06
import PMMS.Proof07
import PMMS.Proof08
import PMMS.Proof09
import PMMS.Proof10
import PMMS.Proof12
import PMMS.Proof13
import PMMS.Proof14
import PMMS.Proof15

namespace BinaryPMMS

theorem step7957 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 12 47), true), ((Atom.bad 0 16 28), true), ((Atom.bad 1 35 47), true), ((Atom.bad 0 16 51), true), ((Atom.bad 1 35 51), true)] := by
  classical
  by_contra hfalse
  have inv1596 : truth profile.values (Atom.bad 2 12 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 12 47), true)) (List.Mem.head _) h)
  have inv2858 : truth profile.values (Atom.bad 0 16 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2688 : truth profile.values (Atom.bad 1 35 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2857 : truth profile.values (Atom.bad 0 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2689 : truth profile.values (Atom.bad 1 35 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1597 : truth profile.values (Atom.bad 2 12 28) = false :=
    forceHead (step7654 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 319) inv2857) inv2858) inv2689) inv2688) u1597) inv1596

theorem step7970 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 30), true), ((Atom.bad 0 30 63), true), ((Atom.bad 2 33 63), true)] := by
  classical
  by_contra hfalse
  have inv2366 : truth profile.values (Atom.bad 1 0 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 30), true)) (List.Mem.head _) h)
  have inv2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 30 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2365 : truth profile.values (Atom.bad 1 0 33) = false :=
    forceHead (step7752 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 488) inv2376) inv2366) u2365) inv3036

theorem step7973 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 54 62), true), ((Atom.bad 1 8 62), true), ((Atom.bad 2 1 55), true), ((Atom.bad 0 54 55), true)] := by
  classical
  by_contra hfalse
  have inv2431 : truth profile.values (Atom.bad 0 54 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 54 62), true)) (List.Mem.head _) h)
  have inv2340 : truth profile.values (Atom.bad 1 8 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 62), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3047 : truth profile.values (Atom.bad 2 1 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2430 : truth profile.values (Atom.bad 0 54 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 54 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2339 : truth profile.values (Atom.bad 1 8 9) = false :=
    forceHead (step7747 profile) (fun tail => tail)
  have u3048 : truth profile.values (Atom.bad 2 1 9) = false :=
    forceHead (step7693 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 29) inv2431) inv2430) inv2340) u2339) inv3047) u3048

theorem step7974 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 38 62), true), ((Atom.bad 1 24 62), true), ((Atom.bad 0 38 39), true), ((Atom.bad 2 1 25), true), ((Atom.bad 2 1 39), true)] := by
  classical
  by_contra hfalse
  have inv2455 : truth profile.values (Atom.bad 0 38 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 62), true)) (List.Mem.head _) h)
  have inv2328 : truth profile.values (Atom.bad 1 24 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 24 62), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 110) inv2455) inv2454) inv2328) u2327) inv3053) inv3054

theorem step7975 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 54), true), ((Atom.bad 0 54 63), true), ((Atom.bad 2 9 63), true)] := by
  classical
  by_contra hfalse
  have inv2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 54), true)) (List.Mem.head _) h)
  have inv2402 : truth profile.values (Atom.bad 0 54 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 54 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 9 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2304 : truth profile.values (Atom.bad 1 0 9) = false :=
    forceHead (step7746 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 56) inv2402) inv2305) u2304) inv3065

theorem step7976 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 57), true), ((Atom.bad 0 6 63), true), ((Atom.bad 2 57 63), true)] := by
  classical
  by_contra hfalse
  have inv2275 : truth profile.values (Atom.bad 1 0 57) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 57), true)) (List.Mem.head _) h)
  have inv2412 : truth profile.values (Atom.bad 0 6 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 6 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3078 : truth profile.values (Atom.bad 2 57 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 57 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2276 : truth profile.values (Atom.bad 1 0 6) = false :=
    forceHead (step7426 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 704) inv2412) u2276) inv2275) inv3078

theorem step7977 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 58 62), true), ((Atom.bad 1 4 62), true), ((Atom.bad 2 1 59), true), ((Atom.bad 0 58 59), true)] := by
  classical
  by_contra hfalse
  have inv2559 : truth profile.values (Atom.bad 0 58 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 58 62), true)) (List.Mem.head _) h)
  have inv2272 : truth profile.values (Atom.bad 1 4 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 62), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3079 : truth profile.values (Atom.bad 2 1 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2558 : truth profile.values (Atom.bad 0 58 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 58 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2271 : truth profile.values (Atom.bad 1 4 5) = false :=
    forceHead (step7744 profile) (fun tail => tail)
  have u3080 : truth profile.values (Atom.bad 2 1 5) = false :=
    forceHead (step7657 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 11) inv2559) inv2558) inv2272) u2271) inv3079) u3080

theorem step7981 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 58), true), ((Atom.bad 0 58 63), true), ((Atom.bad 2 5 63), true)] := by
  classical
  by_contra hfalse
  have inv2165 : truth profile.values (Atom.bad 1 0 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 58), true)) (List.Mem.head _) h)
  have inv2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 58 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3133 : truth profile.values (Atom.bad 2 5 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2164 : truth profile.values (Atom.bad 1 0 5) = false :=
    forceHead (step7743 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 20) inv2466) inv2165) u2164) inv3133

theorem step7984 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 2 55), true), ((Atom.bad 1 8 61), true), ((Atom.bad 0 2 10), true), ((Atom.bad 2 53 55), true), ((Atom.bad 2 53 61), true)] := by
  classical
  by_contra hfalse
  have inv2538 : truth profile.values (Atom.bad 0 2 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 55), true)) (List.Mem.head _) h)
  have inv2099 : truth profile.values (Atom.bad 1 8 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 61), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2539 : truth profile.values (Atom.bad 0 2 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv3163 : truth profile.values (Atom.bad 2 53 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 53 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3164 : truth profile.values (Atom.bad 2 53 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 53 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2100 : truth profile.values (Atom.bad 1 8 10) = false :=
    forceHead (step7428 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 695) inv2539) inv2538) u2100) inv2099) inv3163) inv3164

theorem step7990 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 12 62), true), ((Atom.bad 0 12 13), true), ((Atom.bad 1 50 62), true), ((Atom.bad 1 50 51), true), ((Atom.bad 2 1 51), true)] := by
  classical
  by_contra hfalse
  have inv2890 : truth profile.values (Atom.bad 0 12 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 12 62), true)) (List.Mem.head _) h)
  have inv2889 : truth profile.values (Atom.bad 0 12 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 12 13), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2041 : truth profile.values (Atom.bad 1 50 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 62), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3097 : truth profile.values (Atom.bad 2 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u3098 : truth profile.values (Atom.bad 2 1 13) = false :=
    forceHead (step7668 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 329) inv2890) inv2889) inv2041) inv2040) u3098) inv3097

theorem step7995 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 8 58), true), ((Atom.bad 0 8 13), true), ((Atom.bad 1 50 58), true), ((Atom.bad 1 50 55), true), ((Atom.bad 2 5 55), true)] := by
  classical
  by_contra hfalse
  have inv2944 : truth profile.values (Atom.bad 0 8 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 58), true)) (List.Mem.head _) h)
  have inv2943 : truth profile.values (Atom.bad 0 8 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 13), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1734 : truth profile.values (Atom.bad 1 50 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1733 : truth profile.values (Atom.bad 1 50 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3147 : truth profile.values (Atom.bad 2 5 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u3148 : truth profile.values (Atom.bad 2 5 13) = false :=
    forceHead (step7670 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 347) inv2944) inv2943) inv1734) inv1733) u3148) inv3147

theorem step8000 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 48 63), true), ((Atom.bad 1 0 15), true), ((Atom.bad 1 0 48), true)] := by
  classical
  by_contra hfalse
  have inv2786 : truth profile.values (Atom.bad 0 48 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 48 63), true)) (List.Mem.head _) h)
  have inv1293 : truth profile.values (Atom.bad 1 0 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1294 : truth profile.values (Atom.bad 1 0 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u3239 : truth profile.values (Atom.bad 2 15 63) = false :=
    forceHead (step7311 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 80) inv2786) inv1294) inv1293) u3239

theorem step8001 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 16 31), true), ((Atom.bad 1 32 47), true), ((Atom.bad 1 32 48), true), ((Atom.bad 0 16 48), true)] := by
  classical
  by_contra hfalse
  have inv2790 : truth profile.values (Atom.bad 0 16 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 31), true)) (List.Mem.head _) h)
  have inv1289 : truth profile.values (Atom.bad 1 32 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 32 47), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1290 : truth profile.values (Atom.bad 1 32 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 32 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2791 : truth profile.values (Atom.bad 0 16 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    forceHead (step7336 profile) (fun tail => tail)
  have u3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    forceHead (step7337 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 323) inv2791) inv2790) inv1290) inv1289) u3240) u3241

theorem step8002 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 47), true), ((Atom.bad 0 16 63), true)] := by
  classical
  by_contra hfalse
  have inv1287 : truth profile.values (Atom.bad 1 0 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 47), true)) (List.Mem.head _) h)
  have inv2788 : truth profile.values (Atom.bad 0 16 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u3242 : truth profile.values (Atom.bad 2 47 63) = false :=
    forceHead (step7241 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 566) inv2788) inv1287) u3242

theorem step8003 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 16 31), true), ((Atom.bad 0 32 47), true), ((Atom.bad 1 16 48), true), ((Atom.bad 0 32 48), true)] := by
  classical
  by_contra hfalse
  have inv1283 : truth profile.values (Atom.bad 1 16 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 31), true)) (List.Mem.head _) h)
  have inv2798 : truth profile.values (Atom.bad 0 32 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 32 47), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1284 : truth profile.values (Atom.bad 1 16 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2799 : truth profile.values (Atom.bad 0 32 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 32 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    forceHead (step7336 profile) (fun tail => tail)
  have u3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    forceHead (step7337 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 161) inv2799) inv2798) inv1284) inv1283) u3241) u3240

theorem step8004 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 48 63), true), ((Atom.bad 0 0 15), true), ((Atom.bad 0 0 48), true)] := by
  classical
  by_contra hfalse
  have inv1278 : truth profile.values (Atom.bad 1 48 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 48 63), true)) (List.Mem.head _) h)
  have inv2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u3239 : truth profile.values (Atom.bad 2 15 63) = false :=
    forceHead (step7311 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 404) inv2802) inv2801) inv1278) u3239

theorem step8008 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 30), false), ((Atom.value 1 26), true)] := by
  classical
  by_contra hfalse
  have inv650 : truth profile.values (Atom.pool 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 30), false)) (List.Mem.head _) h)
  have inv91 : truth profile.values (Atom.value 1 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 26), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (step7398 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7274 profile) inv91) inv650) u649

theorem step8012 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 16), false), ((Atom.bad 0 39 63), true), ((Atom.bad 0 0 21), true), ((Atom.bad 0 0 42), true), ((Atom.bad 0 0 38), true), ((Atom.bad 0 0 25), true)] := by
  classical
  by_contra hfalse
  have inv81 : truth profile.values (Atom.value 1 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), false)) (List.Mem.head _) h)
  have inv1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 39 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (step7697 profile) (fun tail => tail)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (step7592 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7315 profile) inv81) inv3008) inv2972) u1312) u1046) inv2973) inv3009) inv1309

theorem step8014 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 38), true), ((Atom.pool 2 39), false)] := by
  classical
  by_contra hfalse
  have inv167 : truth profile.values (Atom.value 2 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 38), true)) (List.Mem.head _) h)
  have inv1050 : truth profile.values (Atom.pool 2 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 39), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (step7592 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7318 profile) inv167) inv1050) u1046

theorem step8016 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 51), true), ((Atom.pool 2 39), false)] := by
  classical
  by_contra hfalse
  have inv180 : truth profile.values (Atom.value 2 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 51), true)) (List.Mem.head _) h)
  have inv1050 : truth profile.values (Atom.pool 2 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 39), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (step7592 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (step7321 profile) inv180) inv1050) u1046

theorem step8026 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), false), ((Atom.bad 0 39 63), true), ((Atom.bad 0 0 28), true), ((Atom.bad 0 0 35), true)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), false)) (List.Mem.head _) h)
  have inv1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 39 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2870 : truth profile.values (Atom.bad 0 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (step7556 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7333 profile) inv89) inv2870) u141) inv1309) inv2869

theorem step8030 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 38 63), true), ((Atom.bad 0 0 49), true), ((Atom.bad 0 0 14), true), ((Atom.cut 1 4 34), true), ((Atom.bad 1 0 25), true), ((Atom.value 2 17), false)] := by
  classical
  by_contra hfalse
  have inv2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 38 63), true)) (List.Mem.head _) h)
  have inv3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 49), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3025 : truth profile.values (Atom.bad 0 0 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv682 : truth profile.values (Atom.cut 1 4 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv146 : truth profile.values (Atom.value 2 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 17), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7339 profile) inv146) inv3024) inv682) inv3025) inv2410) u683) inv2282

theorem step8042 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 5), false), ((Atom.cut 2 16 34), true), ((Atom.bad 0 8 56), true), ((Atom.bad 0 8 15), true), ((Atom.bad 0 50 63), true), ((Atom.bad 2 48 56), true)] := by
  classical
  by_contra hfalse
  have inv70 : truth profile.values (Atom.value 1 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 5), false)) (List.Mem.head _) h)
  have inv1112 : truth profile.values (Atom.cut 2 16 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 16 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2783 : truth profile.values (Atom.bad 0 8 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2782 : truth profile.values (Atom.bad 0 8 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 50 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1340 : truth profile.values (Atom.bad 2 48 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 48 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u1635 : truth profile.values (Atom.bad 2 0 13) = false :=
    forceHead (step7664 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7355 profile) inv70) inv2783) inv2782) inv2494) u1635) inv1340) inv1112

theorem step8049 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 4), false), ((Atom.value 0 35), false), ((Atom.bad 2 24 59), true)] := by
  classical
  by_contra hfalse
  have inv69 : truth profile.values (Atom.value 1 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), false)) (List.Mem.head _) h)
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (step7651 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (step7489 profile) inv69) inv36) inv1503) u1504

theorem step8052 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 8 62), true), ((Atom.value 1 36), false), ((Atom.bad 2 0 52), true), ((Atom.bad 0 11 63), true), ((Atom.bad 0 8 61), true), ((Atom.bad 0 8 10), true), ((Atom.bad 0 8 9), true)] := by
  classical
  by_contra hfalse
  have inv2997 : truth profile.values (Atom.bad 0 8 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 62), true)) (List.Mem.head _) h)
  have inv101 : truth profile.values (Atom.value 1 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 36), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 11 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2935 : truth profile.values (Atom.bad 0 8 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2936 : truth profile.values (Atom.bad 0 8 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2996 : truth profile.values (Atom.bad 0 8 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    forceHead (step7696 profile) (fun tail => tail)
  have u3048 : truth profile.values (Atom.bad 2 1 9) = false :=
    forceHead (step7693 profile) (fun tail => tail)
  have u923 : truth profile.values (Atom.cut 2 3 8) = false :=
    forceHead (step7607 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7501 profile) inv101) inv1392) inv1389) inv2997) inv2935) u2102) u3048) u923) inv2936) inv2996

theorem step8060 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 3), false), ((Atom.bad 1 0 11), true), ((Atom.cut 1 20 32), true), ((Atom.value 2 24), false), ((Atom.bad 2 52 63), true)] := by
  classical
  by_contra hfalse
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.head _) h)
  have inv1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 11), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv765 : truth profile.values (Atom.cut 1 20 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv153 : truth profile.values (Atom.value 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 52 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    forceHead (sat_bad_own profile.values 2 24 59) (fun tail => stripKnown (tail) inv153)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 11 (by decide)) inv4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) inv4) (fun tail => tail)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (step7490 profile) (fun tail => stripKnown (stripKnown (tail) inv4) inv153)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step8049 profile) (fun tail => stripKnown (stripKnown (tail) u36) u1503)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_right profile.values 1 16 36) (fun tail => stripKnown (tail) u101)
  have u1546 : truth profile.values (Atom.bad 1 0 52) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 666) u1389) inv1545) (fun tail => stripKnown (tail) inv1547)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_left profile.values 1 4 48) (fun tail => stripKnown (tail) u69)
  have u768 : truth profile.values (Atom.pool 1 52) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 52) u1546) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 52) u768) inv765) u766) u767

theorem step8061 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 5 8), false), ((Atom.value 1 34), true), ((Atom.value 2 5), false), ((Atom.bad 2 58 63), true)] := by
  classical
  by_contra hfalse
  have inv213 : truth profile.values (Atom.cut 0 5 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 8), false)) (List.Mem.head _) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv134 : truth profile.values (Atom.value 2 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 5), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 58 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 5 8) inv213) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 5 8) inv213) (fun tail => tail)
  have u1679 : truth profile.values (Atom.bad 0 5 63) = false :=
    forceHead (sat_bad_own profile.values 0 5 63) (fun tail => stripKnown (tail) u6)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (stripKnown (step7367 profile) inv134) u9) (fun tail => tail)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = true :=
    forceHead (step7897 profile) (fun tail => stripKnown (stripKnown (tail) u1679) inv2166)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7473 profile) u115) (fun tail => stripKnown (tail) inv99)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 58) u2165) u820

theorem step8062 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 8), true), ((Atom.value 0 34), true), ((Atom.value 0 2), true), ((Atom.value 2 24), false), ((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.bad 2 37 63), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv73 : truth profile.values (Atom.value 1 8) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), true)) (List.Mem.head _) h)
  have inv35 : truth profile.values (Atom.value 0 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3 : truth profile.values (Atom.value 0 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv153 : truth profile.values (Atom.value 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 37 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have u179 : truth profile.values (Atom.value 2 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 50 (by decide)) inv177) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 50 58 (by decide)) u179) (fun tail => tail)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) inv33)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_left profile.values 0 2 40) (fun tail => stripKnown (tail) inv3)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_right profile.values 0 8 34) (fun tail => stripKnown (tail) inv35)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (step7770 profile) (fun tail => stripKnown (stripKnown (tail) u2973) inv130)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8061 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u99) u134) u2166)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (sat_cut_right profile.values 1 20 32) (fun tail => stripKnown (tail) u97)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) inv3)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) inv33)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_right profile.values 0 16 34) (fun tail => stripKnown (tail) inv35)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) u396) u397)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (sat_bad_pool profile.values 0 0 50) (fun tail => stripKnown (tail) u398)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 48 52 (by decide)) inv177) (fun tail => tail)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    forceHead (sat_bad_own profile.values 2 52 63) (fun tail => stripKnown (tail) u181)
  have u2098 : truth profile.values (Atom.bad 2 50 63) = false :=
    forceHead (sat_bad_own profile.values 2 50 63) (fun tail => stripKnown (tail) u179)
  have u1416 : truth profile.values (Atom.bad 2 48 52) = false :=
    forceHead (sat_bad_own profile.values 2 48 52) (fun tail => stripKnown (tail) inv177)
  have u1415 : truth profile.values (Atom.bad 2 48 59) = false :=
    forceHead (sat_bad_own profile.values 2 48 59) (fun tail => stripKnown (tail) inv177)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_right profile.values 1 3 8) (fun tail => stripKnown (tail) inv73)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (step7773 profile) (fun tail => stripKnown (tail) u565)
  have u1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    forceHead (sat_bad_pool profile.values 1 0 11) (fun tail => stripKnown (tail) u568)
  have u74 : truth profile.values (Atom.value 1 9) = true :=
    forceHead (step7771 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv73) inv35) inv3) inv33) inv130) inv3136) u179)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 11 (by decide)) u74) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 13 (by decide)) u74) (fun tail => tail)
  have u2720 : truth profile.values (Atom.bad 1 11 15) = false :=
    forceHead (sat_bad_own profile.values 1 11 15) (fun tail => stripKnown (tail) u76)
  have u2721 : truth profile.values (Atom.bad 1 11 59) = false :=
    forceHead (sat_bad_own profile.values 1 11 59) (fun tail => stripKnown (tail) u76)
  have u2495 : truth profile.values (Atom.bad 1 13 63) = false :=
    forceHead (sat_bad_own profile.values 1 13 63) (fun tail => stripKnown (tail) u78)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 691) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2961) u2495) u2098)
  have u216 : truth profile.values (Atom.pool 0 13) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 13) u2960) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (step8060 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1545) u765) inv153) u1547)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u214 : truth profile.values (Atom.cut 0 4 9) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 13) u216) u213) (fun tail => stripKnown (tail) u215)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 4 9) u214) (fun tail => tail)
  have u2718 : truth profile.values (Atom.bad 0 4 15) = false :=
    forceHead (sat_bad_own profile.values 0 4 15) (fun tail => stripKnown (tail) u5)
  have u2719 : truth profile.values (Atom.bad 0 4 52) = false :=
    forceHead (sat_bad_own profile.values 0 4 52) (fun tail => stripKnown (tail) u5)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 679) u2718) u2719) u2720) u2721) u1416) u1415

theorem step8063 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 34), true), ((Atom.value 0 2), true), ((Atom.value 2 24), false), ((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.value 2 33), false), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv35 : truth profile.values (Atom.value 0 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), true)) (List.Mem.head _) h)
  have inv3 : truth profile.values (Atom.value 0 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv153 : truth profile.values (Atom.value 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (sat_cut_left profile.values 0 2 40) (fun tail => stripKnown (tail) inv3)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (sat_cut_right profile.values 0 10 32) (fun tail => stripKnown (tail) inv33)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 37 (by decide)) inv162) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    forceHead (sat_bad_own profile.values 2 37 63) (fun tail => stripKnown (tail) u166)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) inv162) (fun tail => tail)
  have u3198 : truth profile.values (Atom.bad 2 35 43) = false :=
    forceHead (sat_bad_own profile.values 2 35 43) (fun tail => stripKnown (tail) u164)
  have u3197 : truth profile.values (Atom.bad 2 35 55) = false :=
    forceHead (sat_bad_own profile.values 2 35 55) (fun tail => stripKnown (tail) u164)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (sat_cut_right profile.values 0 8 34) (fun tail => stripKnown (tail) inv35)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (sat_pool profile.values 0 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u341) u342) u343)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (sat_bad_pool profile.values 0 0 42) (fun tail => stripKnown (tail) u344)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (step8062 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv35) inv3) inv153) inv33) inv130) u3136) inv177)
  have u75 : truth profile.values (Atom.value 1 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 8 10 (by decide)) u73) (fun tail => tail)
  have u1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    forceHead (sat_bad_own profile.values 1 8 43) (fun tail => stripKnown (tail) u73)
  have u1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    forceHead (sat_bad_own profile.values 1 8 28) (fun tail => stripKnown (tail) u73)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 10 42 (by decide)) u75) (fun tail => tail)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = false :=
    forceHead (sat_bad_own profile.values 1 42 63) (fun tail => stripKnown (tail) u107)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) (fun tail => stripKnown (stripKnown (tail) u1666) u3143)
  have u242 : truth profile.values (Atom.pool 0 21) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 21) u2972) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (step7378 profile) (fun tail => stripKnown (tail) u242)
  have u2726 : truth profile.values (Atom.bad 0 20 55) = false :=
    forceHead (sat_bad_own profile.values 0 20 55) (fun tail => stripKnown (tail) u21)
  have u2727 : truth profile.values (Atom.bad 0 20 28) = false :=
    forceHead (sat_bad_own profile.values 0 20 28) (fun tail => stripKnown (tail) u21)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 521) u2727) u2726) u1573) u1572) u3197) u3198

theorem step8064 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 34), false), ((Atom.bad 2 28 63), true), ((Atom.bad 0 0 33), true), ((Atom.value 2 1), false), ((Atom.bad 2 33 63), true)] := by
  classical
  by_contra hfalse
  have inv35 : truth profile.values (Atom.value 0 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), false)) (List.Mem.head _) h)
  have inv1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 3 (by decide)) inv130) (fun tail => tail)
  have u3181 : truth profile.values (Atom.bad 2 3 35) = false :=
    forceHead (sat_bad_own profile.values 2 3 35) (fun tail => stripKnown (tail) u132)
  have u3180 : truth profile.values (Atom.bad 2 3 31) = false :=
    forceHead (sat_bad_own profile.values 2 3 31) (fun tail => stripKnown (tail) u132)
  have u3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    forceHead (sat_bad_own profile.values 2 1 25) (fun tail => stripKnown (tail) inv130)
  have u3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    forceHead (sat_bad_own profile.values 2 1 39) (fun tail => stripKnown (tail) inv130)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 35 (by decide)) inv35) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 38 (by decide)) inv35) (fun tail => tail)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_own profile.values 0 38 39) (fun tail => stripKnown (tail) u39)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = false :=
    forceHead (sat_bad_own profile.values 0 38 62) (fun tail => stripKnown (tail) u39)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = true :=
    forceHead (stripKnown (step7974 profile) u2455) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2454) u3054) u3053)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 62) u2328) (fun tail => tail)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 24 62) u2328) (fun tail => tail)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) (fun tail => stripKnown (stripKnown (tail) u1607) inv1608)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 608) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv3030) u1822) inv3036)
  have u674 : truth profile.values (Atom.pool 1 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 35) u1606) (fun tail => tail)
  have u292 : truth profile.values (Atom.pool 0 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 30) u3031) (fun tail => tail)
  have u671 : truth profile.values (Atom.cut 1 3 32) = true :=
    forceHead (stripKnown (step7787 profile) u674) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (step7286 profile) (fun tail => stripKnown (tail) u292)
  have u97 : truth profile.values (Atom.value 1 32) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 3 32) u671) (fun tail => tail)
  have u2670 : truth profile.values (Atom.bad 0 28 31) = false :=
    forceHead (sat_bad_own profile.values 0 28 31) (fun tail => stripKnown (tail) u29)
  have u2671 : truth profile.values (Atom.bad 0 28 60) = false :=
    forceHead (sat_bad_own profile.values 0 28 60) (fun tail => stripKnown (tail) u29)
  have u1609 : truth profile.values (Atom.bad 1 32 35) = false :=
    forceHead (sat_bad_own profile.values 1 32 35) (fun tail => stripKnown (tail) u97)
  have u1610 : truth profile.values (Atom.bad 1 32 60) = false :=
    forceHead (sat_bad_own profile.values 1 32 60) (fun tail => stripKnown (tail) u97)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 251) u2671) u2670) u1610) u1609) u3180) u3181

theorem step8065 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 32), true), ((Atom.value 2 1), false), ((Atom.value 2 33), false), ((Atom.value 2 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.head _) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) inv162)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_right profile.values 2 2 32) (fun tail => stripKnown (tail) inv161)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u2073 : truth profile.values (Atom.bad 2 2 34) = false :=
    forceHead (sat_bad_pool profile.values 2 2 34) (fun tail => stripKnown (tail) u1028)
  have u1111 : truth profile.values (Atom.cut 2 18 32) = false :=
    forceHead (sat_cut_right profile.values 2 18 32) (fun tail => stripKnown (tail) inv161)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (sat_cut_right profile.values 2 6 32) (fun tail => stripKnown (tail) inv161)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_right profile.values 0 1 32) (fun tail => stripKnown (tail) inv33)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    forceHead (sat_bad_pool profile.values 0 0 33) (fun tail => stripKnown (tail) u310)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (step7764 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv33) inv130) inv162) u2073) inv177)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) u131)
  have u1113 : truth profile.values (Atom.cut 2 2 48) = false :=
    forceHead (sat_cut_left profile.values 2 2 48) (fun tail => stripKnown (tail) u131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (step7768 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1768) u1113) inv33) inv130) inv162) u1111) inv177)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 28 (by decide)) u153) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (step8064 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1608) u3030) inv130) u3036)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 34 (by decide)) (fun tail => stripKnown (tail) u35)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step8063 profile) u35) u3) u153) inv33) inv130) inv162) inv177

theorem step8066 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 1), false), ((Atom.value 2 33), false), ((Atom.value 2 32), true), ((Atom.value 2 48), false)] := by
  classical
  by_contra hfalse
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.head _) h)
  have inv162 : truth profile.values (Atom.value 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 33), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv161 : truth profile.values (Atom.value 2 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv177 : truth profile.values (Atom.value 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 48), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_right profile.values 2 1 32) (fun tail => stripKnown (tail) inv161)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u3035 : truth profile.values (Atom.bad 2 1 33) = false :=
    forceHead (sat_bad_pool profile.values 2 1 33) (fun tail => stripKnown (tail) u1026)
  have u3034 : truth profile.values (Atom.bad 2 1 31) = false :=
    forceHead (sat_bad_own profile.values 2 1 31) (fun tail => stripKnown (tail) inv130)
  have u3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    forceHead (sat_bad_own profile.values 2 1 39) (fun tail => stripKnown (tail) inv130)
  have u3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    forceHead (sat_bad_own profile.values 2 1 25) (fun tail => stripKnown (tail) inv130)
  have u33 : truth profile.values (Atom.value 0 32) = true :=
    forceHead (step8065 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv130) inv162) inv161) inv177)
  have u35 : truth profile.values (Atom.value 0 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 34 (by decide)) u33) (fun tail => tail)
  have u3028 : truth profile.values (Atom.bad 0 32 33) = false :=
    forceHead (sat_bad_own profile.values 0 32 33) (fun tail => stripKnown (tail) u33)
  have u3029 : truth profile.values (Atom.bad 0 32 62) = false :=
    forceHead (sat_bad_own profile.values 0 32 62) (fun tail => stripKnown (tail) u33)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 38 (by decide)) u35) (fun tail => tail)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_own profile.values 0 38 39) (fun tail => stripKnown (tail) u39)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = false :=
    forceHead (sat_bad_own profile.values 0 38 62) (fun tail => stripKnown (tail) u39)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = true :=
    forceHead (stripKnown (step7974 profile) u2455) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2454) u3054) u3053)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 24 62) u2328) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u1830 : truth profile.values (Atom.bad 1 30 31) = false :=
    forceHead (sat_bad_own profile.values 1 30 31) (fun tail => stripKnown (tail) u95)
  have u1831 : truth profile.values (Atom.bad 1 30 62) = false :=
    forceHead (sat_bad_own profile.values 1 30 62) (fun tail => stripKnown (tail) u95)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 122) u3029) u3028) u1831) u1830) u3035) u3034

end BinaryPMMS
