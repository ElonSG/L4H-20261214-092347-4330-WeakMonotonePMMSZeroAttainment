import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof02
import PMMS.Proof03
import PMMS.Proof04

namespace BinaryPMMS

theorem step7449 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 20), false), ((Atom.cut 0 1 12), true), ((Atom.cut 0 18 32), true), ((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.head _) h)
  have inv215 : truth profile.values (Atom.cut 0 1 12) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 12), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv395 : truth profile.values (Atom.cut 0 18 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 9 (by decide)) u137) (fun tail => tail)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    forceHead (sat_bad_own profile.values 2 9 63) (fun tail => stripKnown (tail) u138)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 22 (by decide)) inv21) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (stripKnown (step7369 profile) u138) inv21) (fun tail => tail)
  have u55 : truth profile.values (Atom.value 0 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 22 54 (by decide)) u23) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u2402 : truth profile.values (Atom.bad 0 54 63) = false :=
    forceHead (sat_bad_own profile.values 0 54 63) (fun tail => stripKnown (tail) u55)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7436 profile) (fun tail => stripKnown (stripKnown (tail) u55) u137)
  have u561 : truth profile.values (Atom.cut 1 1 8) = false :=
    forceHead (sat_cut_left profile.values 1 1 8) (fun tail => stripKnown (tail) u66)
  have u562 : truth profile.values (Atom.pool 1 9) = false :=
    forceHead (sat_pool profile.values 1 9) (fun tail => stripKnown (tail) u561)
  have u2304 : truth profile.values (Atom.bad 1 0 9) = false :=
    forceHead (sat_bad_pool profile.values 1 0 9) (fun tail => stripKnown (tail) u562)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 56) u2402) (fun tail => stripKnown (stripKnown (tail) u2304) u3065)
  have u784 : truth profile.values (Atom.pool 1 54) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 54) u2305) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7437 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u784) u777) u778)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7444 profile) (fun tail => stripKnown (stripKnown (tail) u115) u137)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_left profile.values 0 5 8) (fun tail => stripKnown (tail) u6)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step7447 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv21) u137) u3165)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_left profile.values 0 16 34) (fun tail => stripKnown (tail) u17)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) inv215)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step7448 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv21) inv990) inv141)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 401) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2960) u1634) u3165)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) u3)
  have u398 : truth profile.values (Atom.pool 0 50) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 50) u2961) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 50) u398) inv395) u396) u397

theorem step7450 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 20), true), ((Atom.pool 0 28), false)] := by
  classical
  by_contra hfalse
  have inv21 : truth profile.values (Atom.value 0 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), true)) (List.Mem.head _) h)
  have inv276 : truth profile.values (Atom.pool 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 28), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) inv21)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) inv21)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_right profile.values 0 8 20) (fun tail => stripKnown (tail) inv21)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) u5)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 28) inv276) u273) u274) u275

theorem step7451 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 20), false), ((Atom.cut 0 18 32), true), ((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv21 : truth profile.values (Atom.value 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 20), false)) (List.Mem.head _) h)
  have inv395 : truth profile.values (Atom.cut 0 18 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 9 (by decide)) u137) (fun tail => tail)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    forceHead (sat_bad_own profile.values 2 9 63) (fun tail => stripKnown (tail) u138)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 20 22 (by decide)) inv21) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (stripKnown (step7369 profile) u138) inv21) (fun tail => tail)
  have u215 : truth profile.values (Atom.cut 0 1 12) = true :=
    forceHead (stripKnown (step7449 profile) inv21) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv395) inv990) inv141)
  have u55 : truth profile.values (Atom.value 0 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 22 54 (by decide)) u23) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 1 12) u215) (fun tail => tail)
  have u2402 : truth profile.values (Atom.bad 0 54 63) = false :=
    forceHead (sat_bad_own profile.values 0 54 63) (fun tail => stripKnown (tail) u55)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7436 profile) (fun tail => stripKnown (stripKnown (tail) u55) u137)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 5 (by decide)) u2) (fun tail => tail)
  have u561 : truth profile.values (Atom.cut 1 1 8) = false :=
    forceHead (sat_cut_left profile.values 1 1 8) (fun tail => stripKnown (tail) u66)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (step7444 profile) u6) (fun tail => stripKnown (tail) u137)
  have u562 : truth profile.values (Atom.pool 1 9) = false :=
    forceHead (sat_pool profile.values 1 9) (fun tail => stripKnown (tail) u561)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (step7437 profile) u115) (fun tail => stripKnown (stripKnown (tail) u777) u778)
  have u2304 : truth profile.values (Atom.bad 1 0 9) = false :=
    forceHead (sat_bad_pool profile.values 1 0 9) (fun tail => stripKnown (tail) u562)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    forceHead (sat_bad_pool profile.values 1 0 54) (fun tail => stripKnown (tail) u784)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 56) u2402) u2305) u2304) u3065

theorem step7452 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 1), false), ((Atom.cut 2 8 20), false), ((Atom.value 2 28), false)] := by
  classical
  by_contra hfalse
  have inv2 : truth profile.values (Atom.value 0 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), false)) (List.Mem.head _) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv157 : truth profile.values (Atom.value 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 28), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 8 20) inv990) (fun tail => tail)
  have u151 : truth profile.values (Atom.value 2 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 22 (by decide)) u149) (fun tail => tail)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 22 54 (by decide)) u151) (fun tail => tail)
  have u2306 : truth profile.values (Atom.bad 2 54 63) = false :=
    forceHead (sat_bad_own profile.values 2 54 63) (fun tail => stripKnown (tail) u183)
  have u1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    forceHead (sat_bad_own profile.values 2 20 28) (fun tail => stripKnown (tail) u149)
  have u1574 : truth profile.values (Atom.bad 2 20 55) = false :=
    forceHead (sat_bad_own profile.values 2 20 55) (fun tail => stripKnown (tail) u149)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 3 (by decide)) inv2) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 5 (by decide)) inv2) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 9 (by decide)) inv2) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (stripKnown (step7363 profile) inv2) inv157) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (step7444 profile) u6) (fun tail => stripKnown (tail) u137)
  have u1779 : truth profile.values (Atom.bad 0 9 63) = false :=
    forceHead (sat_bad_own profile.values 0 9 63) (fun tail => stripKnown (tail) u10)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) u99)
  have u1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    forceHead (sat_bad_own profile.values 0 35 55) (fun tail => stripKnown (tail) u36)
  have u1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    forceHead (sat_bad_own profile.values 0 35 43) (fun tail => stripKnown (tail) u36)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (step7437 profile) u115) (fun tail => stripKnown (stripKnown (tail) u777) u778)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    forceHead (sat_bad_pool profile.values 1 0 54) (fun tail => stripKnown (tail) u784)
  have u2304 : truth profile.values (Atom.bad 1 0 9) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 672) u1779) (fun tail => stripKnown (stripKnown (tail) u2305) u2306)
  have u562 : truth profile.values (Atom.pool 1 9) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 9) u2304) (fun tail => tail)
  have u561 : truth profile.values (Atom.cut 1 1 8) = true :=
    forceHead (stripKnown (sat_pool profile.values 1 9) u562) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 1 8) u561) (fun tail => tail)
  have u1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    forceHead (sat_bad_own profile.values 1 8 43) (fun tail => stripKnown (tail) u73)
  have u1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    forceHead (sat_bad_own profile.values 1 8 28) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 207) u1482) u1481) u1572) u1573) u1574) u1575

theorem step7453 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 1), false), ((Atom.value 0 32), true), ((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.head _) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2664 : truth profile.values (Atom.bad 1 1 3) = false :=
    forceHead (step7423 profile) (fun tail => tail)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) inv33)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) inv33)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step7451 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) inv990) inv141)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_left profile.values 0 4 33) (fun tail => stripKnown (tail) u5)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7452 profile) (fun tail => stripKnown (stripKnown (tail) inv990) u157)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2921 : truth profile.values (Atom.bad 0 36 37) = false :=
    forceHead (sat_bad_pool profile.values 0 36 37) (fun tail => stripKnown (tail) u322)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u229 : truth profile.values (Atom.cut 0 1 16) = false :=
    forceHead (sat_cut_right profile.values 0 1 16) (fun tail => stripKnown (tail) u17)
  have u230 : truth profile.values (Atom.pool 0 17) = false :=
    forceHead (sat_pool profile.values 0 17) (fun tail => stripKnown (tail) u229)
  have u3026 : truth profile.values (Atom.bad 0 0 17) = false :=
    forceHead (sat_bad_pool profile.values 0 0 17) (fun tail => stripKnown (tail) u230)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) inv33)
  have u193 : truth profile.values (Atom.cut 0 1 2) = false :=
    forceHead (sat_cut_left profile.values 0 1 2) (fun tail => stripKnown (tail) u2)
  have u194 : truth profile.values (Atom.pool 0 3) = false :=
    forceHead (sat_pool profile.values 0 3) (fun tail => stripKnown (tail) u193)
  have u2662 : truth profile.values (Atom.bad 0 2 3) = false :=
    forceHead (sat_bad_pool profile.values 0 2 3) (fun tail => stripKnown (tail) u194)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u139 : truth profile.values (Atom.value 2 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 10 (by decide)) u137) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 10 26 (by decide)) u139) (fun tail => tail)
  have u2270 : truth profile.values (Atom.bad 2 26 62) = false :=
    forceHead (sat_bad_own profile.values 2 26 62) (fun tail => stripKnown (tail) u155)
  have u2269 : truth profile.values (Atom.bad 2 26 27) = false :=
    forceHead (sat_bad_own profile.values 2 26 27) (fun tail => stripKnown (tail) u155)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 28 60 (by decide)) u157) (fun tail => tail)
  have u2067 : truth profile.values (Atom.bad 2 60 62) = false :=
    forceHead (sat_bad_own profile.values 2 60 62) (fun tail => stripKnown (tail) u189)
  have u2066 : truth profile.values (Atom.bad 2 60 61) = false :=
    forceHead (sat_bad_own profile.values 2 60 61) (fun tail => stripKnown (tail) u189)
  have u143 : truth profile.values (Atom.value 2 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 14 (by decide)) inv141) (fun tail => tail)
  have u175 : truth profile.values (Atom.value 2 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 46 (by decide)) u143) (fun tail => tail)
  have u2352 : truth profile.values (Atom.bad 2 46 63) = false :=
    forceHead (sat_bad_own profile.values 2 46 63) (fun tail => stripKnown (tail) u175)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 17 (by decide)) inv66) (fun tail => tail)
  have u2568 : truth profile.values (Atom.bad 1 1 27) = false :=
    forceHead (sat_bad_own profile.values 1 1 27) (fun tail => stripKnown (tail) inv66)
  have u2569 : truth profile.values (Atom.bad 1 1 37) = false :=
    forceHead (sat_bad_own profile.values 1 1 37) (fun tail => stripKnown (tail) inv66)
  have u2665 : truth profile.values (Atom.bad 1 1 61) = false :=
    forceHead (sat_bad_own profile.values 1 1 61) (fun tail => stripKnown (tail) inv66)
  have u55 : truth profile.values (Atom.value 0 54) = false :=
    forceHead (stripKnown (step7436 profile) inv66) (fun tail => stripKnown (tail) u137)
  have u2383 : truth profile.values (Atom.bad 1 17 63) = false :=
    forceHead (sat_bad_own profile.values 1 17 63) (fun tail => stripKnown (tail) u82)
  have u2922 : truth profile.values (Atom.bad 0 36 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 223) u2921) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2569) u2568) u2270) u2269)
  have u2663 : truth profile.values (Atom.bad 0 2 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 721) u2662) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2664) u2665) u2067) u2066)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 22 54 (by decide)) (fun tail => stripKnown (tail) u55)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 38 54 (by decide)) (fun tail => stripKnown (tail) u55)
  have u3027 : truth profile.values (Atom.bad 0 0 46) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 646) u3026) (fun tail => stripKnown (stripKnown (tail) u2383) u2352)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 62) u2922) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 62) u2663) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 22 (by decide)) (fun tail => stripKnown (tail) u23)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (sat_cut_right profile.values 0 8 38) (fun tail => stripKnown (tail) u39)
  have u372 : truth profile.values (Atom.pool 0 46) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 46) u3027) (fun tail => tail)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (sat_cut_right profile.values 0 10 36) (fun tail => stripKnown (tail) u37)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (sat_cut_left profile.values 0 2 44) (fun tail => stripKnown (tail) u3)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) u7)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_right profile.values 0 12 34) (fun tail => stripKnown (tail) u35)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 46) u372) u365) u366) u367) u368) u369) u370) u371

theorem step7454 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 22), true), ((Atom.value 1 34), true), ((Atom.value 0 32), true), ((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv23 : truth profile.values (Atom.value 0 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 22), true)) (List.Mem.head _) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) inv99)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u2660 : truth profile.values (Atom.bad 1 33 35) = false :=
    forceHead (sat_bad_pool profile.values 1 33 35) (fun tail => stripKnown (tail) u674)
  have u845 : truth profile.values (Atom.cut 1 29 32) = false :=
    forceHead (sat_cut_right profile.values 1 29 32) (fun tail => stripKnown (tail) u97)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7453 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv33) inv990) inv141)
  have u859 : truth profile.values (Atom.cut 1 1 60) = false :=
    forceHead (sat_cut_left profile.values 1 1 60) (fun tail => stripKnown (tail) u66)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) inv33)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) inv33)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step7451 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) inv990) inv141)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_left profile.values 0 16 33) (fun tail => stripKnown (tail) u17)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7452 profile) (fun tail => stripKnown (stripKnown (tail) inv990) u157)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3024 : truth profile.values (Atom.bad 0 0 49) = false :=
    forceHead (sat_bad_pool profile.values 0 0 49) (fun tail => stripKnown (tail) u394)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) inv33)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_left profile.values 0 4 33) (fun tail => stripKnown (tail) u5)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2976 : truth profile.values (Atom.bad 0 0 37) = false :=
    forceHead (sat_bad_pool profile.values 0 0 37) (fun tail => stripKnown (tail) u322)
  have u422 : truth profile.values (Atom.cut 0 16 38) = false :=
    forceHead (sat_cut_left profile.values 0 16 38) (fun tail => stripKnown (tail) u17)
  have u285 : truth profile.values (Atom.cut 0 14 16) = false :=
    forceHead (sat_cut_right profile.values 0 14 16) (fun tail => stripKnown (tail) u17)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (sat_cut_right profile.values 0 10 16) (fun tail => stripKnown (tail) u17)
  have u247 : truth profile.values (Atom.cut 0 7 16) = false :=
    forceHead (sat_cut_right profile.values 0 7 16) (fun tail => stripKnown (tail) u17)
  have u424 : truth profile.values (Atom.cut 0 4 50) = false :=
    forceHead (sat_cut_left profile.values 0 4 50) (fun tail => stripKnown (tail) u5)
  have u290 : truth profile.values (Atom.cut 0 4 26) = false :=
    forceHead (sat_cut_left profile.values 0 4 26) (fun tail => stripKnown (tail) u5)
  have u250 : truth profile.values (Atom.cut 0 4 19) = false :=
    forceHead (sat_cut_left profile.values 0 4 19) (fun tail => stripKnown (tail) u5)
  have u218 : truth profile.values (Atom.cut 0 4 10) = false :=
    forceHead (sat_cut_left profile.values 0 4 10) (fun tail => stripKnown (tail) u5)
  have u420 : truth profile.values (Atom.cut 0 20 34) = false :=
    forceHead (sat_cut_left profile.values 0 20 34) (fun tail => stripKnown (tail) u21)
  have u287 : truth profile.values (Atom.cut 0 10 20) = false :=
    forceHead (sat_cut_right profile.values 0 10 20) (fun tail => stripKnown (tail) u21)
  have u251 : truth profile.values (Atom.cut 0 3 20) = false :=
    forceHead (sat_cut_right profile.values 0 3 20) (fun tail => stripKnown (tail) u21)
  have u335 : truth profile.values (Atom.cut 0 8 32) = false :=
    forceHead (sat_cut_right profile.values 0 8 32) (fun tail => stripKnown (tail) inv33)
  have u336 : truth profile.values (Atom.pool 0 40) = false :=
    forceHead (sat_pool profile.values 0 40) (fun tail => stripKnown (tail) u335)
  have u2813 : truth profile.values (Atom.bad 0 0 40) = false :=
    forceHead (sat_bad_pool profile.values 0 0 40) (fun tail => stripKnown (tail) u336)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_right profile.values 0 1 32) (fun tail => stripKnown (tail) inv33)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    forceHead (sat_bad_pool profile.values 0 0 33) (fun tail => stripKnown (tail) u310)
  have u419 : truth profile.values (Atom.cut 0 22 32) = false :=
    forceHead (sat_cut_right profile.values 0 22 32) (fun tail => stripKnown (tail) inv33)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) inv33)
  have u203 : truth profile.values (Atom.cut 0 1 8) = false :=
    forceHead (sat_cut_left profile.values 0 1 8) (fun tail => stripKnown (tail) u2)
  have u204 : truth profile.values (Atom.pool 0 9) = false :=
    forceHead (sat_pool profile.values 0 9) (fun tail => stripKnown (tail) u203)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (sat_bad_pool profile.values 0 0 9) (fun tail => stripKnown (tail) u204)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u253 : truth profile.values (Atom.cut 0 1 22) = false :=
    forceHead (sat_cut_left profile.values 0 1 22) (fun tail => stripKnown (tail) u2)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 8 20) inv990) (fun tail => tail)
  have u151 : truth profile.values (Atom.value 2 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 22 (by decide)) u149) (fun tail => tail)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 22 54 (by decide)) u151) (fun tail => tail)
  have u2306 : truth profile.values (Atom.bad 2 54 63) = false :=
    forceHead (sat_bad_own profile.values 2 54 63) (fun tail => stripKnown (tail) u183)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 21 (by decide)) u149) (fun tail => tail)
  have u152 : truth profile.values (Atom.value 2 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 21 23 (by decide)) u150) (fun tail => tail)
  have u3235 : truth profile.values (Atom.bad 2 23 63) = false :=
    forceHead (sat_bad_own profile.values 2 23 63) (fun tail => stripKnown (tail) u152)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u139 : truth profile.values (Atom.value 2 10) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 10 (by decide)) u137) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 10 26 (by decide)) u139) (fun tail => tail)
  have u2159 : truth profile.values (Atom.bad 2 26 63) = false :=
    forceHead (sat_bad_own profile.values 2 26 63) (fun tail => stripKnown (tail) u155)
  have u169 : truth profile.values (Atom.value 2 40) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 40 (by decide)) u137) (fun tail => tail)
  have u1349 : truth profile.values (Atom.bad 2 40 63) = false :=
    forceHead (sat_bad_own profile.values 2 40 63) (fun tail => stripKnown (tail) u169)
  have u143 : truth profile.values (Atom.value 2 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 14 (by decide)) inv141) (fun tail => tail)
  have u159 : truth profile.values (Atom.value 2 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 30 (by decide)) u143) (fun tail => tail)
  have u2367 : truth profile.values (Atom.bad 2 30 63) = false :=
    forceHead (sat_bad_own profile.values 2 30 63) (fun tail => stripKnown (tail) u159)
  have u2055 : truth profile.values (Atom.bad 2 28 30) = false :=
    forceHead (sat_bad_own profile.values 2 28 30) (fun tail => stripKnown (tail) u157)
  have u2054 : truth profile.values (Atom.bad 2 28 61) = false :=
    forceHead (sat_bad_own profile.values 2 28 61) (fun tail => stripKnown (tail) u157)
  have u2345 : truth profile.values (Atom.bad 2 14 63) = false :=
    forceHead (sat_bad_own profile.values 2 14 63) (fun tail => stripKnown (tail) u143)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 22 (by decide)) (fun tail => stripKnown (tail) inv23)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 18 22 (by decide)) (fun tail => stripKnown (tail) inv23)
  have u288 : truth profile.values (Atom.cut 0 8 22) = false :=
    forceHead (sat_cut_right profile.values 0 8 22) (fun tail => stripKnown (tail) inv23)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u217 : truth profile.values (Atom.cut 0 6 8) = false :=
    forceHead (sat_cut_left profile.values 0 6 8) (fun tail => stripKnown (tail) u7)
  have u248 : truth profile.values (Atom.cut 0 6 17) = false :=
    forceHead (sat_cut_left profile.values 0 6 17) (fun tail => stripKnown (tail) u7)
  have u289 : truth profile.values (Atom.cut 0 6 24) = false :=
    forceHead (sat_cut_left profile.values 0 6 24) (fun tail => stripKnown (tail) u7)
  have u423 : truth profile.values (Atom.cut 0 6 48) = false :=
    forceHead (sat_cut_left profile.values 0 6 48) (fun tail => stripKnown (tail) u7)
  have u249 : truth profile.values (Atom.cut 0 5 18) = false :=
    forceHead (sat_cut_right profile.values 0 5 18) (fun tail => stripKnown (tail) u19)
  have u262 : truth profile.values (Atom.cut 0 8 18) = false :=
    forceHead (sat_cut_right profile.values 0 8 18) (fun tail => stripKnown (tail) u19)
  have u286 : truth profile.values (Atom.cut 0 12 18) = false :=
    forceHead (sat_cut_right profile.values 0 12 18) (fun tail => stripKnown (tail) u19)
  have u421 : truth profile.values (Atom.cut 0 18 36) = false :=
    forceHead (sat_cut_left profile.values 0 18 36) (fun tail => stripKnown (tail) u19)
  have u219 : truth profile.values (Atom.cut 0 2 12) = false :=
    forceHead (sat_cut_left profile.values 0 2 12) (fun tail => stripKnown (tail) u3)
  have u252 : truth profile.values (Atom.cut 0 2 21) = false :=
    forceHead (sat_cut_left profile.values 0 2 21) (fun tail => stripKnown (tail) u3)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) u3)
  have u291 : truth profile.values (Atom.cut 0 2 28) = false :=
    forceHead (sat_cut_left profile.values 0 2 28) (fun tail => stripKnown (tail) u3)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u425 : truth profile.values (Atom.cut 0 2 52) = false :=
    forceHead (sat_cut_left profile.values 0 2 52) (fun tail => stripKnown (tail) u3)
  have u220 : truth profile.values (Atom.pool 0 14) = false :=
    forceHead (sat_pool profile.values 0 14) (fun tail => stripKnown (stripKnown (stripKnown (tail) u217) u218) u219)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (sat_pool profile.values 0 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u285) u286) u287) u288) u289) u290) u291)
  have u264 : truth profile.values (Atom.pool 0 26) = false :=
    forceHead (sat_pool profile.values 0 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u261) u262) u263)
  have u254 : truth profile.values (Atom.pool 0 23) = false :=
    forceHead (sat_pool profile.values 0 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u247) u248) u249) u250) u251) u252) u253)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u426 : truth profile.values (Atom.pool 0 54) = false :=
    forceHead (sat_pool profile.values 0 54) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u419) u420) u421) u422) u423) u424) u425)
  have u3025 : truth profile.values (Atom.bad 0 0 14) = false :=
    forceHead (sat_bad_pool profile.values 0 0 14) (fun tail => stripKnown (tail) u220)
  have u2659 : truth profile.values (Atom.bad 0 2 30) = false :=
    forceHead (sat_bad_pool profile.values 0 2 30) (fun tail => stripKnown (tail) u292)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (sat_bad_pool profile.values 0 0 30) (fun tail => stripKnown (tail) u292)
  have u2977 : truth profile.values (Atom.bad 0 0 26) = false :=
    forceHead (sat_bad_pool profile.values 0 0 26) (fun tail => stripKnown (tail) u264)
  have u2812 : truth profile.values (Atom.bad 0 0 23) = false :=
    forceHead (sat_bad_pool profile.values 0 0 23) (fun tail => stripKnown (tail) u254)
  have u2658 : truth profile.values (Atom.bad 0 2 35) = false :=
    forceHead (sat_bad_pool profile.values 0 2 35) (fun tail => stripKnown (tail) u316)
  have u3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    forceHead (sat_bad_pool profile.values 0 0 54) (fun tail => stripKnown (tail) u426)
  have u2385 : truth profile.values (Atom.bad 1 49 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 403) u3024) u3025) (fun tail => stripKnown (tail) u2345)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 484) u3030) u3031) (fun tail => stripKnown (tail) u2367)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 475) u2976) u2977) (fun tail => stripKnown (tail) u2159)
  have u2767 : truth profile.values (Atom.bad 1 23 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 634) u2812) u2813) (fun tail => stripKnown (tail) u1349)
  have u1300 : truth profile.values (Atom.bad 1 40 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 458) u2813) u2812) (fun tail => stripKnown (tail) u3235)
  have u2661 : truth profile.values (Atom.bad 1 33 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 478) u2658) u2659) u2660) (fun tail => stripKnown (stripKnown (tail) u2055) u2054)
  have u2403 : truth profile.values (Atom.bad 1 9 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 700) u3014) u3015) (fun tail => stripKnown (tail) u2306)
  have u114 : truth profile.values (Atom.value 1 49) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 49 63) u2385) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u102 : truth profile.values (Atom.value 1 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 37 63) u2469) (fun tail => tail)
  have u88 : truth profile.values (Atom.value 1 23) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 23 63) u2767) (fun tail => tail)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 40 63) u1300) (fun tail => tail)
  have u860 : truth profile.values (Atom.pool 1 61) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 33 61) u2661) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 9 63) u2403) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 17 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 49 (by decide)) (fun tail => stripKnown (tail) u114)
  have u854 : truth profile.values (Atom.cut 1 12 49) = false :=
    forceHead (sat_cut_right profile.values 1 12 49) (fun tail => stripKnown (tail) u114)
  have u846 : truth profile.values (Atom.cut 1 28 33) = false :=
    forceHead (sat_cut_right profile.values 1 28 33) (fun tail => stripKnown (tail) u98)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 36 37 (by decide)) (fun tail => stripKnown (tail) u102)
  have u848 : truth profile.values (Atom.cut 1 24 37) = false :=
    forceHead (sat_cut_right profile.values 1 24 37) (fun tail => stripKnown (tail) u102)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 21 23 (by decide)) (fun tail => stripKnown (tail) u88)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 40 (by decide)) (fun tail => stripKnown (tail) u105)
  have u849 : truth profile.values (Atom.cut 1 21 40) = false :=
    forceHead (sat_cut_right profile.values 1 21 40) (fun tail => stripKnown (tail) u105)
  have u855 : truth profile.values (Atom.cut 1 9 52) = false :=
    forceHead (sat_cut_left profile.values 1 9 52) (fun tail => stripKnown (tail) u74)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 17 (by decide)) (fun tail => stripKnown (tail) u82)
  have u851 : truth profile.values (Atom.cut 1 17 44) = false :=
    forceHead (sat_cut_left profile.values 1 17 44) (fun tail => stripKnown (tail) u82)
  have u853 : truth profile.values (Atom.cut 1 13 48) = false :=
    forceHead (sat_cut_right profile.values 1 13 48) (fun tail => stripKnown (tail) u113)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u857 : truth profile.values (Atom.cut 1 5 56) = false :=
    forceHead (sat_cut_left profile.values 1 5 56) (fun tail => stripKnown (tail) u70)
  have u847 : truth profile.values (Atom.cut 1 25 36) = false :=
    forceHead (sat_cut_right profile.values 1 25 36) (fun tail => stripKnown (tail) u101)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 21 (by decide)) (fun tail => stripKnown (tail) u86)
  have u856 : truth profile.values (Atom.cut 1 8 53) = false :=
    forceHead (sat_cut_left profile.values 1 8 53) (fun tail => stripKnown (tail) u73)
  have u852 : truth profile.values (Atom.cut 1 16 45) = false :=
    forceHead (sat_cut_left profile.values 1 16 45) (fun tail => stripKnown (tail) u81)
  have u858 : truth profile.values (Atom.cut 1 4 57) = false :=
    forceHead (sat_cut_left profile.values 1 4 57) (fun tail => stripKnown (tail) u69)
  have u850 : truth profile.values (Atom.cut 1 20 41) = false :=
    forceHead (sat_cut_left profile.values 1 20 41) (fun tail => stripKnown (tail) u85)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 61) u860) u845) u846) u847) u848) u849) u850) u851) u852) u853) u854) u855) u856) u857) u858) u859

theorem step7455 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 34), true), ((Atom.value 0 32), true), ((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.head _) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7453 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv33) inv990) inv141)
  have u561 : truth profile.values (Atom.cut 1 1 8) = false :=
    forceHead (sat_cut_left profile.values 1 1 8) (fun tail => stripKnown (tail) u66)
  have u562 : truth profile.values (Atom.pool 1 9) = false :=
    forceHead (sat_pool profile.values 1 9) (fun tail => stripKnown (tail) u561)
  have u2304 : truth profile.values (Atom.bad 1 0 9) = false :=
    forceHead (sat_bad_pool profile.values 1 0 9) (fun tail => stripKnown (tail) u562)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) inv33)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step7451 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) inv990) inv141)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u197 : truth profile.values (Atom.cut 0 2 4) = false :=
    forceHead (sat_cut_right profile.values 0 2 4) (fun tail => stripKnown (tail) u5)
  have u198 : truth profile.values (Atom.pool 0 6) = false :=
    forceHead (sat_pool profile.values 0 6) (fun tail => stripKnown (tail) u197)
  have u2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    forceHead (sat_bad_pool profile.values 0 2 6) (fun tail => stripKnown (tail) u198)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_left profile.values 0 16 34) (fun tail => stripKnown (tail) u17)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7452 profile) (fun tail => stripKnown (stripKnown (tail) inv990) u157)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 9 (by decide)) u137) (fun tail => tail)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = false :=
    forceHead (sat_bad_own profile.values 2 9 63) (fun tail => stripKnown (tail) u138)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) inv99)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u23 : truth profile.values (Atom.value 0 22) = true :=
    forceHead (step7454 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv99) inv33) inv990) inv141)
  have u55 : truth profile.values (Atom.value 0 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 22 54 (by decide)) u23) (fun tail => tail)
  have u2402 : truth profile.values (Atom.bad 0 54 63) = false :=
    forceHead (sat_bad_own profile.values 0 54 63) (fun tail => stripKnown (tail) u55)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 56) u2402) (fun tail => stripKnown (stripKnown (tail) u2304) u3065)
  have u784 : truth profile.values (Atom.pool 1 54) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 54) u2305) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7437 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u784) u777) u778)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7444 profile) (fun tail => stripKnown (stripKnown (tail) u115) u137)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_left profile.values 0 5 8) (fun tail => stripKnown (tail) u6)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 401) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2960) u1634) u3165)
  have u398 : truth profile.values (Atom.pool 0 50) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 50) u2961) (fun tail => tail)
  have u397 : truth profile.values (Atom.cut 0 2 48) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 50) u398) u395) u396) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 2 48) u397) (fun tail => tail)
  have u2615 : truth profile.values (Atom.bad 0 2 38) = false :=
    forceHead (sat_bad_own profile.values 0 2 38) (fun tail => stripKnown (tail) u3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7442 profile) u3) u2615) u2611) inv99) inv990) inv141

theorem step7456 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 32), true), ((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.head _) h)
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7452 profile) (fun tail => stripKnown (stripKnown (tail) inv990) u157)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_left profile.values 0 1 24) (fun tail => stripKnown (tail) u2)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 8 20) inv990) (fun tail => tail)
  have u1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    forceHead (sat_bad_own profile.values 2 20 28) (fun tail => stripKnown (tail) u149)
  have u1574 : truth profile.values (Atom.bad 2 20 55) = false :=
    forceHead (sat_bad_own profile.values 2 20 55) (fun tail => stripKnown (tail) u149)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u1863 : truth profile.values (Atom.bad 2 8 46) = false :=
    forceHead (sat_bad_own profile.values 2 8 46) (fun tail => stripKnown (tail) u137)
  have u1862 : truth profile.values (Atom.bad 2 8 25) = false :=
    forceHead (sat_bad_own profile.values 2 8 25) (fun tail => stripKnown (tail) u137)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u158 : truth profile.values (Atom.value 2 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 29 (by decide)) u142) (fun tail => tail)
  have u3175 : truth profile.values (Atom.bad 2 29 63) = false :=
    forceHead (sat_bad_own profile.values 2 29 63) (fun tail => stripKnown (tail) u158)
  have u311 : truth profile.values (Atom.cut 0 2 32) = false :=
    forceHead (sat_cut_right profile.values 0 2 32) (fun tail => stripKnown (tail) inv33)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) inv33)
  have u312 : truth profile.values (Atom.pool 0 34) = false :=
    forceHead (sat_pool profile.values 0 34) (fun tail => stripKnown (tail) u311)
  have u2955 : truth profile.values (Atom.bad 0 0 34) = false :=
    forceHead (sat_bad_pool profile.values 0 0 34) (fun tail => stripKnown (tail) u312)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (step7451 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u395) inv990) inv141)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (stripKnown (step7450 profile) u21) (fun tail => tail)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (sat_cut_right profile.values 0 9 16) (fun tail => stripKnown (tail) u17)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u2835 : truth profile.values (Atom.bad 0 8 28) = false :=
    forceHead (sat_bad_pool profile.values 0 8 28) (fun tail => stripKnown (tail) u276)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (step7455 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv33) inv990) inv141)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 35 (by decide)) u99) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 38 (by decide)) u99) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 50 (by decide)) u99) (fun tail => tail)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = false :=
    forceHead (sat_bad_own profile.values 1 34 63) (fun tail => stripKnown (tail) u99)
  have u2728 : truth profile.values (Atom.bad 1 35 55) = false :=
    forceHead (sat_bad_own profile.values 1 35 55) (fun tail => stripKnown (tail) u100)
  have u2729 : truth profile.values (Atom.bad 1 35 43) = false :=
    forceHead (sat_bad_own profile.values 1 35 43) (fun tail => stripKnown (tail) u100)
  have u1860 : truth profile.values (Atom.bad 1 38 55) = false :=
    forceHead (sat_bad_own profile.values 1 38 55) (fun tail => stripKnown (tail) u103)
  have u1861 : truth profile.values (Atom.bad 1 38 46) = false :=
    forceHead (sat_bad_own profile.values 1 38 46) (fun tail => stripKnown (tail) u103)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7444 profile) (fun tail => stripKnown (stripKnown (tail) u115) u137)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 482) u2955) (fun tail => stripKnown (stripKnown (tail) u1620) u3175)
  have u2834 : truth profile.values (Atom.bad 0 8 43) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 427) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2835) u2729) u2728) u1575) u1574)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_left profile.values 0 5 24) (fun tail => stripKnown (tail) u6)
  have u284 : truth profile.values (Atom.pool 0 29) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 29) u2954) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 8 43) u2834) (fun tail => tail)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (sat_cut_left profile.values 0 8 17) (fun tail => stripKnown (tail) u9)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (sat_pool profile.values 0 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u257) u258) u259)
  have u278 : truth profile.values (Atom.cut 0 12 17) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 29) u284) u277) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u279) u280) u281) u282) u283)
  have u1859 : truth profile.values (Atom.bad 0 17 25) = false :=
    forceHead (sat_bad_pool profile.values 0 17 25) (fun tail => stripKnown (tail) u260)
  have u18 : truth profile.values (Atom.value 0 17) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 12 17) u278) (fun tail => tail)
  have u1858 : truth profile.values (Atom.bad 0 17 55) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 309) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1859) u1860) u1861) u1862) u1863)
  exact stripKnown (stripKnown (sat_bad_own profile.values 0 17 55) u1858) u18

theorem step7457 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 34), false), ((Atom.cut 1 1 44), true), ((Atom.cut 0 1 40), true), ((Atom.cut 0 1 28), true), ((Atom.cut 0 1 24), true), ((Atom.cut 0 1 22), true), ((Atom.cut 0 1 10), true), ((Atom.bad 2 53 61), true), ((Atom.bad 2 53 55), true), ((Atom.bad 2 23 63), true), ((Atom.bad 2 52 63), true), ((Atom.bad 2 22 63), true), ((Atom.bad 2 20 54), true), ((Atom.bad 2 20 29), true), ((Atom.bad 2 20 28), true), ((Atom.bad 2 20 55), true), ((Atom.value 2 8), false), ((Atom.value 2 13), false)] := by
  classical
  by_contra hfalse
  have inv99 : truth profile.values (Atom.value 1 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), false)) (List.Mem.head _) h)
  have inv721 : truth profile.values (Atom.cut 1 1 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 44), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv339 : truth profile.values (Atom.cut 0 1 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv283 : truth profile.values (Atom.cut 0 1 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv259 : truth profile.values (Atom.cut 0 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv253 : truth profile.values (Atom.cut 0 1 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv209 : truth profile.values (Atom.cut 0 1 10) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 10), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv3164 : truth profile.values (Atom.bad 2 53 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 53 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv3163 : truth profile.values (Atom.bad 2 53 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 53 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv3235 : truth profile.values (Atom.bad 2 23 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 23 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 52 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv2299 : truth profile.values (Atom.bad 2 22 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 22 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1953 : truth profile.values (Atom.bad 2 20 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv1952 : truth profile.values (Atom.bad 2 20 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv1574 : truth profile.values (Atom.bad 2 20 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv137 : truth profile.values (Atom.value 2 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 8), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv142 : truth profile.values (Atom.value 2 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 13), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have u2071 : truth profile.values (Atom.bad 1 32 34) = false :=
    forceHead (step7434 profile) (fun tail => tail)
  have u2100 : truth profile.values (Atom.bad 1 8 10) = false :=
    forceHead (step7428 profile) (fun tail => tail)
  have u2090 : truth profile.values (Atom.bad 1 0 18) = false :=
    forceHead (step7432 profile) (fun tail => tail)
  have u1863 : truth profile.values (Atom.bad 2 8 46) = false :=
    forceHead (sat_bad_own profile.values 2 8 46) (fun tail => stripKnown (tail) inv137)
  have u1862 : truth profile.values (Atom.bad 2 8 25) = false :=
    forceHead (sat_bad_own profile.values 2 8 25) (fun tail => stripKnown (tail) inv137)
  have u1718 : truth profile.values (Atom.bad 2 8 42) = false :=
    forceHead (sat_bad_own profile.values 2 8 42) (fun tail => stripKnown (tail) inv137)
  have u1717 : truth profile.values (Atom.bad 2 8 29) = false :=
    forceHead (sat_bad_own profile.values 2 8 29) (fun tail => stripKnown (tail) inv137)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 8 9 (by decide)) inv137) (fun tail => tail)
  have u174 : truth profile.values (Atom.value 2 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 45 (by decide)) inv142) (fun tail => tail)
  have u3168 : truth profile.values (Atom.bad 2 45 63) = false :=
    forceHead (sat_bad_own profile.values 2 45 63) (fun tail => stripKnown (tail) u174)
  have u158 : truth profile.values (Atom.value 2 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 29 (by decide)) inv142) (fun tail => tail)
  have u3177 : truth profile.values (Atom.bad 2 29 61) = false :=
    forceHead (sat_bad_own profile.values 2 29 61) (fun tail => stripKnown (tail) u158)
  have u3176 : truth profile.values (Atom.bad 2 29 31) = false :=
    forceHead (sat_bad_own profile.values 2 29 31) (fun tail => stripKnown (tail) u158)
  have u3175 : truth profile.values (Atom.bad 2 29 63) = false :=
    forceHead (sat_bad_own profile.values 2 29 63) (fun tail => stripKnown (tail) u158)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 35 (by decide)) inv99) (fun tail => tail)
  have u103 : truth profile.values (Atom.value 1 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 38 (by decide)) inv99) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 50 (by decide)) inv99) (fun tail => tail)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = false :=
    forceHead (sat_bad_own profile.values 1 34 63) (fun tail => stripKnown (tail) inv99)
  have u1715 : truth profile.values (Atom.bad 1 34 55) = false :=
    forceHead (sat_bad_own profile.values 1 34 55) (fun tail => stripKnown (tail) inv99)
  have u1716 : truth profile.values (Atom.bad 1 34 42) = false :=
    forceHead (sat_bad_own profile.values 1 34 42) (fun tail => stripKnown (tail) inv99)
  have u1950 : truth profile.values (Atom.bad 1 34 43) = false :=
    forceHead (sat_bad_own profile.values 1 34 43) (fun tail => stripKnown (tail) inv99)
  have u1951 : truth profile.values (Atom.bad 1 34 54) = false :=
    forceHead (sat_bad_own profile.values 1 34 54) (fun tail => stripKnown (tail) inv99)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (stripKnown (step7369 profile) u138) (fun tail => stripKnown (tail) inv99)
  have u2728 : truth profile.values (Atom.bad 1 35 55) = false :=
    forceHead (sat_bad_own profile.values 1 35 55) (fun tail => stripKnown (tail) u100)
  have u2729 : truth profile.values (Atom.bad 1 35 43) = false :=
    forceHead (sat_bad_own profile.values 1 35 43) (fun tail => stripKnown (tail) u100)
  have u1860 : truth profile.values (Atom.bad 1 38 55) = false :=
    forceHead (sat_bad_own profile.values 1 38 55) (fun tail => stripKnown (tail) u103)
  have u1861 : truth profile.values (Atom.bad 1 38 46) = false :=
    forceHead (sat_bad_own profile.values 1 38 46) (fun tail => stripKnown (tail) u103)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7444 profile) (fun tail => stripKnown (stripKnown (tail) u115) inv137)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_right profile.values 0 2 20) (fun tail => stripKnown (tail) u21)
  have u251 : truth profile.values (Atom.cut 0 3 20) = false :=
    forceHead (sat_cut_right profile.values 0 3 20) (fun tail => stripKnown (tail) u21)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_left profile.values 0 20 32) (fun tail => stripKnown (tail) u21)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (stripKnown (step7450 profile) u21) (fun tail => tail)
  have u249 : truth profile.values (Atom.cut 0 5 18) = false :=
    forceHead (sat_cut_left profile.values 0 5 18) (fun tail => stripKnown (tail) u6)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_left profile.values 0 5 24) (fun tail => stripKnown (tail) u6)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_left profile.values 0 4 18) (fun tail => stripKnown (tail) u5)
  have u250 : truth profile.values (Atom.cut 0 4 19) = false :=
    forceHead (sat_cut_left profile.values 0 4 19) (fun tail => stripKnown (tail) u5)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_right profile.values 0 6 16) (fun tail => stripKnown (tail) u17)
  have u247 : truth profile.values (Atom.cut 0 7 16) = false :=
    forceHead (sat_cut_right profile.values 0 7 16) (fun tail => stripKnown (tail) u17)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (sat_cut_right profile.values 0 9 16) (fun tail => stripKnown (tail) u17)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (sat_cut_left profile.values 0 16 36) (fun tail => stripKnown (tail) u17)
  have u2835 : truth profile.values (Atom.bad 0 8 28) = false :=
    forceHead (sat_bad_pool profile.values 0 8 28) (fun tail => stripKnown (tail) u276)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (sat_pool profile.values 0 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u243) u244) u245)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u2834 : truth profile.values (Atom.bad 0 8 43) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 427) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2835) u2729) u2728) inv1575) inv1574)
  have u3013 : truth profile.values (Atom.bad 0 0 22) = false :=
    forceHead (sat_bad_pool profile.values 0 0 22) (fun tail => stripKnown (tail) u246)
  have u2854 : truth profile.values (Atom.bad 0 0 52) = false :=
    forceHead (sat_bad_pool profile.values 0 0 52) (fun tail => stripKnown (tail) u410)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 8 43) u2834) (fun tail => tail)
  have u205 : truth profile.values (Atom.cut 0 2 8) = false :=
    forceHead (sat_cut_right profile.values 0 2 8) (fun tail => stripKnown (tail) u9)
  have u207 : truth profile.values (Atom.cut 0 3 8) = false :=
    forceHead (sat_cut_right profile.values 0 3 8) (fun tail => stripKnown (tail) u9)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (sat_cut_left profile.values 0 8 17) (fun tail => stripKnown (tail) u9)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u335 : truth profile.values (Atom.cut 0 8 32) = false :=
    forceHead (sat_cut_left profile.values 0 8 32) (fun tail => stripKnown (tail) u9)
  have u338 : truth profile.values (Atom.cut 0 8 33) = false :=
    forceHead (sat_cut_left profile.values 0 8 33) (fun tail => stripKnown (tail) u9)
  have u206 : truth profile.values (Atom.pool 0 10) = false :=
    forceHead (sat_pool profile.values 0 10) (fun tail => stripKnown (tail) u205)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (sat_pool profile.values 0 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u257) u258) inv259)
  have u336 : truth profile.values (Atom.pool 0 40) = false :=
    forceHead (sat_pool profile.values 0 40) (fun tail => stripKnown (tail) u335)
  have u2539 : truth profile.values (Atom.bad 0 2 10) = false :=
    forceHead (sat_bad_pool profile.values 0 2 10) (fun tail => stripKnown (tail) u206)
  have u1859 : truth profile.values (Atom.bad 0 17 25) = false :=
    forceHead (sat_bad_pool profile.values 0 17 25) (fun tail => stripKnown (tail) u260)
  have u2813 : truth profile.values (Atom.bad 0 0 40) = false :=
    forceHead (sat_bad_pool profile.values 0 0 40) (fun tail => stripKnown (tail) u336)
  have u1858 : truth profile.values (Atom.bad 0 17 55) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 309) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1859) u1860) u1861) u1862) u1863)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 17 55) u1858) (fun tail => tail)
  have u248 : truth profile.values (Atom.cut 0 6 17) = false :=
    forceHead (sat_cut_right profile.values 0 6 17) (fun tail => stripKnown (tail) u18)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_right profile.values 0 12 17) (fun tail => stripKnown (tail) u18)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) inv283)
  have u1714 : truth profile.values (Atom.bad 0 21 29) = false :=
    forceHead (sat_bad_pool profile.values 0 21 29) (fun tail => stripKnown (tail) u284)
  have u1949 : truth profile.values (Atom.bad 0 9 29) = false :=
    forceHead (sat_bad_pool profile.values 0 9 29) (fun tail => stripKnown (tail) u284)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = false :=
    forceHead (sat_bad_pool profile.values 0 0 29) (fun tail => stripKnown (tail) u284)
  have u1713 : truth profile.values (Atom.bad 0 21 55) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 300) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1714) u1715) u1716) u1717) u1718)
  have u1948 : truth profile.values (Atom.bad 0 9 43) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 426) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1949) u1950) u1951) inv1952) inv1953)
  have u2955 : truth profile.values (Atom.bad 0 0 34) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 482) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2954) u1620) u3175)
  have u22 : truth profile.values (Atom.value 0 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 21 55) u1713) (fun tail => tail)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 9 43) u1948) (fun tail => tail)
  have u312 : truth profile.values (Atom.pool 0 34) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 34) u2955) (fun tail => tail)
  have u252 : truth profile.values (Atom.cut 0 2 21) = false :=
    forceHead (sat_cut_right profile.values 0 2 21) (fun tail => stripKnown (tail) u22)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (sat_cut_right profile.values 0 2 9) (fun tail => stripKnown (tail) u10)
  have u337 : truth profile.values (Atom.cut 0 9 32) = false :=
    forceHead (sat_cut_left profile.values 0 9 32) (fun tail => stripKnown (tail) u10)
  have u311 : truth profile.values (Atom.cut 0 2 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 34) u312) (fun tail => tail)
  have u254 : truth profile.values (Atom.pool 0 23) = false :=
    forceHead (sat_pool profile.values 0 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u247) u248) u249) u250) u251) u252) inv253)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (sat_pool profile.values 0 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u207) u208) inv209)
  have u340 : truth profile.values (Atom.pool 0 41) = false :=
    forceHead (sat_pool profile.values 0 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u337) u338) inv339)
  have u3 : truth profile.values (Atom.value 0 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 2 32) u311) (fun tail => tail)
  have u2812 : truth profile.values (Atom.bad 0 0 23) = false :=
    forceHead (sat_bad_pool profile.values 0 0 23) (fun tail => stripKnown (tail) u254)
  have u2853 : truth profile.values (Atom.bad 0 0 11) = false :=
    forceHead (sat_bad_pool profile.values 0 0 11) (fun tail => stripKnown (tail) u210)
  have u3012 : truth profile.values (Atom.bad 0 0 41) = false :=
    forceHead (sat_bad_pool profile.values 0 0 41) (fun tail => stripKnown (tail) u340)
  have u19 : truth profile.values (Atom.value 0 18) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 18 (by decide)) u3) (fun tail => tail)
  have u2506 : truth profile.values (Atom.bad 0 2 31) = false :=
    forceHead (sat_bad_own profile.values 0 2 31) (fun tail => stripKnown (tail) u3)
  have u2507 : truth profile.values (Atom.bad 0 2 34) = false :=
    forceHead (sat_bad_own profile.values 0 2 34) (fun tail => stripKnown (tail) u3)
  have u2538 : truth profile.values (Atom.bad 0 2 55) = false :=
    forceHead (sat_bad_own profile.values 0 2 55) (fun tail => stripKnown (tail) u3)
  have u1300 : truth profile.values (Atom.bad 1 40 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 458) u2813) u2812) (fun tail => stripKnown (tail) inv3235)
  have u2695 : truth profile.values (Atom.bad 1 11 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 697) u2853) u2854) (fun tail => stripKnown (tail) inv1547)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 457) u3012) u3013) (fun tail => stripKnown (tail) inv2299)
  have u2496 : truth profile.values (Atom.bad 0 18 63) = false :=
    forceHead (sat_bad_own profile.values 0 18 63) (fun tail => stripKnown (tail) u19)
  have u2070 : truth profile.values (Atom.bad 1 32 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 479) u2507) u2506) u2071) (fun tail => stripKnown (stripKnown (tail) u3176) u3177)
  have u2099 : truth profile.values (Atom.bad 1 8 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 695) u2539) u2538) u2100) (fun tail => stripKnown (stripKnown (tail) inv3163) inv3164)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 40 63) u1300) (fun tail => tail)
  have u76 : truth profile.values (Atom.value 1 11) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 11 63) u2695) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 41 63) u2405) (fun tail => tail)
  have u2089 : truth profile.values (Atom.bad 1 0 45) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 560) u2496) u2090) (fun tail => stripKnown (tail) u3168)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 61) u2070) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 61) u2099) (fun tail => tail)
  have u719 : truth profile.values (Atom.cut 1 5 40) = false :=
    forceHead (sat_cut_right profile.values 1 5 40) (fun tail => stripKnown (tail) u105)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 11 (by decide)) (fun tail => stripKnown (tail) u76)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u720 : truth profile.values (Atom.cut 1 4 41) = false :=
    forceHead (sat_cut_right profile.values 1 4 41) (fun tail => stripKnown (tail) u106)
  have u722 : truth profile.values (Atom.pool 1 45) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 45) u2089) (fun tail => tail)
  have u715 : truth profile.values (Atom.cut 1 13 32) = false :=
    forceHead (sat_cut_right profile.values 1 13 32) (fun tail => stripKnown (tail) u97)
  have u718 : truth profile.values (Atom.cut 1 8 37) = false :=
    forceHead (sat_cut_left profile.values 1 8 37) (fun tail => stripKnown (tail) u73)
  have u717 : truth profile.values (Atom.cut 1 9 36) = false :=
    forceHead (sat_cut_left profile.values 1 9 36) (fun tail => stripKnown (tail) u74)
  have u716 : truth profile.values (Atom.cut 1 12 33) = false :=
    forceHead (sat_cut_right profile.values 1 12 33) (fun tail => stripKnown (tail) u98)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 45) u722) u715) u716) u717) u718) u719) u720) inv721

theorem step7458 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 8 20), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv990 : truth profile.values (Atom.cut 2 8 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 8 20), false)) (List.Mem.head _) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u137 : truth profile.values (Atom.value 2 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 8 20) inv990) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 8 20) inv990) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 21 (by decide)) u149) (fun tail => tail)
  have u151 : truth profile.values (Atom.value 2 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 22 (by decide)) u149) (fun tail => tail)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 52 (by decide)) u149) (fun tail => tail)
  have u1574 : truth profile.values (Atom.bad 2 20 55) = false :=
    forceHead (sat_bad_own profile.values 2 20 55) (fun tail => stripKnown (tail) u149)
  have u1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    forceHead (sat_bad_own profile.values 2 20 28) (fun tail => stripKnown (tail) u149)
  have u1952 : truth profile.values (Atom.bad 2 20 29) = false :=
    forceHead (sat_bad_own profile.values 2 20 29) (fun tail => stripKnown (tail) u149)
  have u1953 : truth profile.values (Atom.bad 2 20 54) = false :=
    forceHead (sat_bad_own profile.values 2 20 54) (fun tail => stripKnown (tail) u149)
  have u152 : truth profile.values (Atom.value 2 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 21 23 (by decide)) u150) (fun tail => tail)
  have u182 : truth profile.values (Atom.value 2 53) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 21 53 (by decide)) u150) (fun tail => tail)
  have u2299 : truth profile.values (Atom.bad 2 22 63) = false :=
    forceHead (sat_bad_own profile.values 2 22 63) (fun tail => stripKnown (tail) u151)
  have u1547 : truth profile.values (Atom.bad 2 52 63) = false :=
    forceHead (sat_bad_own profile.values 2 52 63) (fun tail => stripKnown (tail) u181)
  have u3235 : truth profile.values (Atom.bad 2 23 63) = false :=
    forceHead (sat_bad_own profile.values 2 23 63) (fun tail => stripKnown (tail) u152)
  have u3163 : truth profile.values (Atom.bad 2 53 55) = false :=
    forceHead (sat_bad_own profile.values 2 53 55) (fun tail => stripKnown (tail) u182)
  have u3164 : truth profile.values (Atom.bad 2 53 61) = false :=
    forceHead (sat_bad_own profile.values 2 53 61) (fun tail => stripKnown (tail) u182)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7452 profile) (fun tail => stripKnown (stripKnown (tail) inv990) u157)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (sat_cut_left profile.values 0 1 10) (fun tail => stripKnown (tail) u2)
  have u253 : truth profile.values (Atom.cut 0 1 22) = false :=
    forceHead (sat_cut_left profile.values 0 1 22) (fun tail => stripKnown (tail) u2)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_left profile.values 0 1 24) (fun tail => stripKnown (tail) u2)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_left profile.values 0 1 40) (fun tail => stripKnown (tail) u2)
  have u33 : truth profile.values (Atom.value 0 32) = true :=
    forceHead (step7456 profile) (fun tail => stripKnown (stripKnown (tail) inv990) inv141)
  have u34 : truth profile.values (Atom.value 0 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 33 (by decide)) u33) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 34 (by decide)) u33) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 33 35 (by decide)) u34) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 38 (by decide)) u35) (fun tail => tail)
  have u2607 : truth profile.values (Atom.bad 0 34 38) = false :=
    forceHead (sat_bad_own profile.values 0 34 38) (fun tail => stripKnown (tail) u35)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u55 : truth profile.values (Atom.value 0 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 38 54 (by decide)) u39) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7436 profile) (fun tail => stripKnown (stripKnown (tail) u55) u137)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_left profile.values 1 1 34) (fun tail => stripKnown (tail) u66)
  have u721 : truth profile.values (Atom.cut 1 1 44) = false :=
    forceHead (sat_cut_left profile.values 1 1 44) (fun tail => stripKnown (tail) u66)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (step7457 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u721) u339) u283) u259) u253) u209) u3164) u3163) u3235) u1547) u2299) u1953) u1952) u1575) u1574) u137) u142)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7443 profile) u35) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2607) u99) inv990) u142)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) (fun tail => stripKnown (stripKnown (tail) u1607) u1608)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 35) u1606) u674

theorem step7459 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 32), false), ((Atom.cut 1 1 26), true), ((Atom.value 1 34), true), ((Atom.cut 2 4 24), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv33 : truth profile.values (Atom.value 0 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), false)) (List.Mem.head _) h)
  have inv629 : truth profile.values (Atom.cut 1 1 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 26), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u701 : truth profile.values (Atom.cut 1 2 40) = false :=
    forceHead (step7404 profile) (fun tail => tail)
  have u3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    forceHead (step7337 profile) (fun tail => tail)
  have u3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    forceHead (step7336 profile) (fun tail => tail)
  have u628 : truth profile.values (Atom.cut 1 2 25) = false :=
    forceHead (step7397 profile) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u747 : truth profile.values (Atom.cut 1 16 32) = false :=
    forceHead (sat_cut_right profile.values 1 16 32) (fun tail => stripKnown (tail) u97)
  have u748 : truth profile.values (Atom.pool 1 48) = false :=
    forceHead (sat_pool profile.values 1 48) (fun tail => stripKnown (tail) u747)
  have u1284 : truth profile.values (Atom.bad 1 16 48) = false :=
    forceHead (sat_bad_pool profile.values 1 16 48) (fun tail => stripKnown (tail) u748)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_right profile.values 1 8 34) (fun tail => stripKnown (tail) inv99)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (sat_cut_right profile.values 1 10 32) (fun tail => stripKnown (tail) u97)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (sat_pool profile.values 1 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u699) u700) u701)
  have u1672 : truth profile.values (Atom.bad 1 10 42) = false :=
    forceHead (sat_bad_pool profile.values 1 10 42) (fun tail => stripKnown (tail) u702)
  have u693 : truth profile.values (Atom.cut 1 8 32) = false :=
    forceHead (sat_cut_right profile.values 1 8 32) (fun tail => stripKnown (tail) u97)
  have u694 : truth profile.values (Atom.pool 1 40) = false :=
    forceHead (sat_pool profile.values 1 40) (fun tail => stripKnown (tail) u693)
  have u1306 : truth profile.values (Atom.bad 1 8 40) = false :=
    forceHead (sat_bad_pool profile.values 1 8 40) (fun tail => stripKnown (tail) u694)
  have u675 : truth profile.values (Atom.cut 1 4 32) = false :=
    forceHead (sat_cut_right profile.values 1 4 32) (fun tail => stripKnown (tail) u97)
  have u676 : truth profile.values (Atom.pool 1 36) = false :=
    forceHead (sat_pool profile.values 1 36) (fun tail => stripKnown (tail) u675)
  have u1524 : truth profile.values (Atom.bad 1 0 36) = false :=
    forceHead (sat_bad_pool profile.values 1 0 36) (fun tail => stripKnown (tail) u676)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) inv99)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u2673 : truth profile.values (Atom.bad 1 3 35) = false :=
    forceHead (sat_bad_pool profile.values 1 3 35) (fun tail => stripKnown (tail) u674)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) inv99)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u1640 : truth profile.values (Atom.bad 1 18 50) = false :=
    forceHead (sat_bad_pool profile.values 1 18 50) (fun tail => stripKnown (tail) u756)
  have u133 : truth profile.values (Atom.value 2 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 4 24) inv991) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 5 (by decide)) u133) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 7 (by decide)) u134) (fun tail => tail)
  have u152 : truth profile.values (Atom.value 2 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 7 23 (by decide)) u136) (fun tail => tail)
  have u3237 : truth profile.values (Atom.bad 2 23 55) = false :=
    forceHead (sat_bad_own profile.values 2 23 55) (fun tail => stripKnown (tail) u152)
  have u3236 : truth profile.values (Atom.bad 2 23 31) = false :=
    forceHead (sat_bad_own profile.values 2 23 31) (fun tail => stripKnown (tail) u152)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 4 24) inv991) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 25 (by decide)) u153) (fun tail => tail)
  have u156 : truth profile.values (Atom.value 2 27) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 25 27 (by decide)) u154) (fun tail => tail)
  have u3221 : truth profile.values (Atom.bad 2 27 63) = false :=
    forceHead (sat_bad_own profile.values 2 27 63) (fun tail => stripKnown (tail) u156)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3145 : truth profile.values (Atom.bad 2 21 53) = false :=
    forceHead (sat_bad_own profile.values 2 21 53) (fun tail => stripKnown (tail) u150)
  have u3144 : truth profile.values (Atom.bad 2 21 31) = false :=
    forceHead (sat_bad_own profile.values 2 21 31) (fun tail => stripKnown (tail) u150)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1612 : truth profile.values (Atom.bad 2 28 60) = false :=
    forceHead (sat_bad_own profile.values 2 28 60) (fun tail => stripKnown (tail) u157)
  have u1611 : truth profile.values (Atom.bad 2 28 31) = false :=
    forceHead (sat_bad_own profile.values 2 28 31) (fun tail => stripKnown (tail) u157)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u3167 : truth profile.values (Atom.bad 2 13 45) = false :=
    forceHead (sat_bad_own profile.values 2 13 45) (fun tail => stripKnown (tail) u142)
  have u3166 : truth profile.values (Atom.bad 2 13 31) = false :=
    forceHead (sat_bad_own profile.values 2 13 31) (fun tail => stripKnown (tail) u142)
  have u37 : truth profile.values (Atom.value 0 36) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 36 (by decide)) inv33) (fun tail => tail)
  have u2798 : truth profile.values (Atom.bad 0 32 47) = false :=
    forceHead (sat_bad_own profile.values 0 32 47) (fun tail => stripKnown (tail) inv33)
  have u2799 : truth profile.values (Atom.bad 0 32 48) = false :=
    forceHead (sat_bad_own profile.values 0 32 48) (fun tail => stripKnown (tail) inv33)
  have u2809 : truth profile.values (Atom.bad 0 32 55) = false :=
    forceHead (sat_bad_own profile.values 0 32 55) (fun tail => stripKnown (tail) inv33)
  have u2810 : truth profile.values (Atom.bad 0 32 40) = false :=
    forceHead (sat_bad_own profile.values 0 32 40) (fun tail => stripKnown (tail) inv33)
  have u2867 : truth profile.values (Atom.bad 0 32 35) = false :=
    forceHead (sat_bad_own profile.values 0 32 35) (fun tail => stripKnown (tail) inv33)
  have u2868 : truth profile.values (Atom.bad 0 32 60) = false :=
    forceHead (sat_bad_own profile.values 0 32 60) (fun tail => stripKnown (tail) inv33)
  have u2956 : truth profile.values (Atom.bad 0 32 45) = false :=
    forceHead (sat_bad_own profile.values 0 32 45) (fun tail => stripKnown (tail) inv33)
  have u2957 : truth profile.values (Atom.bad 0 32 50) = false :=
    forceHead (sat_bad_own profile.values 0 32 50) (fun tail => stripKnown (tail) inv33)
  have u2968 : truth profile.values (Atom.bad 0 32 53) = false :=
    forceHead (sat_bad_own profile.values 0 32 53) (fun tail => stripKnown (tail) inv33)
  have u2969 : truth profile.values (Atom.bad 0 32 42) = false :=
    forceHead (sat_bad_own profile.values 0 32 42) (fun tail => stripKnown (tail) inv33)
  have u2702 : truth profile.values (Atom.bad 0 36 63) = false :=
    forceHead (sat_bad_own profile.values 0 36 63) (fun tail => stripKnown (tail) u37)
  have u1283 : truth profile.values (Atom.bad 1 16 31) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 161) u2799) u2798) u1284) (fun tail => stripKnown (stripKnown (tail) u3241) u3240)
  have u1305 : truth profile.values (Atom.bad 1 8 31) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 215) u2810) u2809) u1306) (fun tail => stripKnown (stripKnown (tail) u3237) u3236)
  have u2672 : truth profile.values (Atom.bad 1 3 31) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 238) u2867) u2868) u2673) (fun tail => stripKnown (stripKnown (tail) u1612) u1611)
  have u1639 : truth profile.values (Atom.bad 1 18 31) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 158) u2957) u2956) u1640) (fun tail => stripKnown (stripKnown (tail) u3167) u3166)
  have u1671 : truth profile.values (Atom.bad 1 10 31) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 212) u2969) u2968) u1672) (fun tail => stripKnown (stripKnown (tail) u3145) u3144)
  have u1523 : truth profile.values (Atom.bad 1 0 27) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 224) u2702) u1524) (fun tail => stripKnown (tail) u3221)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 31) u1283) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 31) u1305) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 3 31) u2672) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 18 31) u1639) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 10 31) u1671) (fun tail => tail)
  have u630 : truth profile.values (Atom.pool 1 27) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 27) u1523) (fun tail => tail)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) u81)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_left profile.values 1 3 24) (fun tail => stripKnown (tail) u68)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_right profile.values 1 9 18) (fun tail => stripKnown (tail) u83)
  have u624 : truth profile.values (Atom.cut 1 10 17) = false :=
    forceHead (sat_cut_left profile.values 1 10 17) (fun tail => stripKnown (tail) u75)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 27) u630) u623) u624) u625) u626) u627) u628) inv629

theorem step7473 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 50), true), ((Atom.pool 1 58), false), ((Atom.value 1 34), true)] := by
  classical
  by_contra hfalse
  have inv115 : truth profile.values (Atom.value 1 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 50), true)) (List.Mem.head _) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u819 : truth profile.values (Atom.cut 1 2 56) = false :=
    forceHead (step7412 profile) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (sat_cut_right profile.values 1 26 32) (fun tail => stripKnown (tail) u97)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_right profile.values 1 24 34) (fun tail => stripKnown (tail) inv99)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 50 (by decide)) (fun tail => stripKnown (tail) inv115)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_right profile.values 1 8 50) (fun tail => stripKnown (tail) inv115)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_left profile.values 1 18 40) (fun tail => stripKnown (tail) u83)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_right profile.values 1 10 48) (fun tail => stripKnown (tail) u113)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 58) inv820) u813) u814) u815) u816) u817) u818) u819

theorem step7474 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 8), false), ((Atom.pool 0 51), false), ((Atom.bad 0 33 41), true), ((Atom.value 2 6), false)] := by
  classical
  by_contra hfalse
  have inv73 : truth profile.values (Atom.value 1 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 8), false)) (List.Mem.head _) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1871 : truth profile.values (Atom.bad 0 33 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 33 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv135 : truth profile.values (Atom.value 2 6) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 6), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u151 : truth profile.values (Atom.value 2 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 6 22 (by decide)) inv135) (fun tail => tail)
  have u2334 : truth profile.values (Atom.bad 2 22 30) = false :=
    forceHead (sat_bad_own profile.values 2 22 30) (fun tail => stripKnown (tail) u151)
  have u2333 : truth profile.values (Atom.bad 2 22 55) = false :=
    forceHead (sat_bad_own profile.values 2 22 55) (fun tail => stripKnown (tail) u151)
  have u2310 : truth profile.values (Atom.bad 2 6 14) = false :=
    forceHead (sat_bad_own profile.values 2 6 14) (fun tail => stripKnown (tail) inv135)
  have u2309 : truth profile.values (Atom.bad 2 6 55) = false :=
    forceHead (sat_bad_own profile.values 2 6 55) (fun tail => stripKnown (tail) inv135)
  have u2307 : truth profile.values (Atom.bad 1 8 57) = false :=
    forceHead (sat_bad_own profile.values 1 8 57) (fun tail => stripKnown (tail) inv73)
  have u2308 : truth profile.values (Atom.bad 1 8 14) = false :=
    forceHead (sat_bad_own profile.values 1 8 14) (fun tail => stripKnown (tail) inv73)
  have u2331 : truth profile.values (Atom.bad 1 8 41) = false :=
    forceHead (sat_bad_own profile.values 1 8 41) (fun tail => stripKnown (tail) inv73)
  have u2332 : truth profile.values (Atom.bad 1 8 30) = false :=
    forceHead (sat_bad_own profile.values 1 8 30) (fun tail => stripKnown (tail) inv73)
  have u1870 : truth profile.values (Atom.bad 0 33 55) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 213) inv1871) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2331) u2332) u2333) u2334)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 55) u1870) (fun tail => tail)
  have u50 : truth profile.values (Atom.value 0 49) = true :=
    forceHead (step7328 profile) (fun tail => stripKnown (stripKnown (tail) inv406) u34)
  have u1852 : truth profile.values (Atom.bad 0 49 55) = false :=
    forceHead (sat_bad_own profile.values 0 49 55) (fun tail => stripKnown (tail) u50)
  have u1853 : truth profile.values (Atom.bad 0 49 57) = false :=
    forceHead (sat_bad_own profile.values 0 49 57) (fun tail => stripKnown (tail) u50)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 51) u1853) u1852) u2307) u2308) u2309) u2310

theorem step7475 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 16), true), ((Atom.cut 1 8 48), true), ((Atom.cut 1 8 17), true), ((Atom.cut 0 8 20), true), ((Atom.bad 0 7 63), true), ((Atom.cut 0 7 32), true), ((Atom.cut 1 1 24), true), ((Atom.cut 1 1 6), true), ((Atom.cut 0 1 38), true), ((Atom.value 1 34), true), ((Atom.cut 2 4 24), false)] := by
  classical
  by_contra hfalse
  have inv81 : truth profile.values (Atom.value 1 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), true)) (List.Mem.head _) h)
  have inv803 : truth profile.values (Atom.cut 1 8 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 48), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv616 : truth profile.values (Atom.cut 1 8 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv274 : truth profile.values (Atom.cut 0 8 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 7 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv327 : truth profile.values (Atom.cut 0 7 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 7 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv617 : truth profile.values (Atom.cut 1 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv559 : truth profile.values (Atom.cut 1 1 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 6), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv333 : truth profile.values (Atom.cut 0 1 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  have u558 : truth profile.values (Atom.cut 1 2 5) = false :=
    forceHead (step7387 profile) (fun tail => tail)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_right profile.values 1 6 32) (fun tail => stripKnown (tail) u97)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) inv99)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (sat_cut_right profile.values 1 24 32) (fun tail => stripKnown (tail) u97)
  have u133 : truth profile.values (Atom.value 2 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 4 24) inv991) (fun tail => tail)
  have u135 : truth profile.values (Atom.value 2 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 6 (by decide)) u133) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 6 38 (by decide)) u135) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 4 24) inv991) (fun tail => tail)
  have u185 : truth profile.values (Atom.value 2 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 56 (by decide)) u153) (fun tail => tail)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = false :=
    forceHead (sat_bad_own profile.values 2 56 63) (fun tail => stripKnown (tail) u185)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 25 (by decide)) u153) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) u154)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_own profile.values 2 24 28) (fun tail => stripKnown (tail) u153)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    forceHead (sat_bad_own profile.values 2 24 59) (fun tail => stripKnown (tail) u153)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) inv81)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) inv81)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (sat_pool profile.values 1 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u615) inv616) inv617)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) inv803)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = false :=
    forceHead (sat_bad_pool profile.values 1 0 25) (fun tail => stripKnown (tail) u618)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = false :=
    forceHead (sat_bad_pool profile.values 1 0 56) (fun tail => stripKnown (tail) u804)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 218) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2283) u2282) u3075)
  have u1765 : truth profile.values (Atom.bad 0 25 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 510) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2282) u2283) u2284)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 702) inv1313) (fun tail => stripKnown (stripKnown (tail) u1370) u1371)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u26 : truth profile.values (Atom.value 0 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 25 63) u1765) (fun tail => tail)
  have u560 : truth profile.values (Atom.pool 1 7) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 7) u1369) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 25 (by decide)) (fun tail => stripKnown (tail) u26)
  have u557 : truth profile.values (Atom.cut 1 3 4) = true :=
    forceHead (stripKnown (sat_pool profile.values 1 7) u560) (fun tail => stripKnown (stripKnown (tail) u558) inv559)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) u7)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_right profile.values 0 3 36) (fun tail => stripKnown (tail) u37)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 17 (by decide)) (fun tail => stripKnown (tail) u18)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_right profile.values 0 4 24) (fun tail => stripKnown (tail) u25)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 3 4) u557) (fun tail => tail)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (sat_cut_left profile.values 0 2 37) (fun tail => stripKnown (tail) u3)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) u5)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv327) u328) u329) u330) u331) u332) inv333)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) inv274) u275)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 35 (by decide)) u68) (fun tail => tail)
  have u2750 : truth profile.values (Atom.bad 0 4 39) = false :=
    forceHead (sat_bad_pool profile.values 0 4 39) (fun tail => stripKnown (tail) u334)
  have u2751 : truth profile.values (Atom.bad 0 4 28) = false :=
    forceHead (sat_bad_pool profile.values 0 4 28) (fun tail => stripKnown (tail) u276)
  have u2752 : truth profile.values (Atom.bad 1 35 39) = false :=
    forceHead (sat_bad_own profile.values 1 35 39) (fun tail => stripKnown (tail) u100)
  have u2753 : truth profile.values (Atom.bad 1 35 59) = false :=
    forceHead (sat_bad_own profile.values 1 35 59) (fun tail => stripKnown (tail) u100)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 463) u2750) u2751) u2752) u2753) u1504) u1503

theorem step7476 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 4), true), ((Atom.bad 1 57 61), true), ((Atom.bad 1 57 59), true), ((Atom.bad 1 56 63), true), ((Atom.bad 1 19 59), true), ((Atom.bad 1 19 23), true), ((Atom.cut 0 8 48), true), ((Atom.cut 0 8 36), true), ((Atom.value 0 32), true), ((Atom.cut 0 1 6), true), ((Atom.value 2 4), false)] := by
  classical
  by_contra hfalse
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.head _) h)
  have inv2613 : truth profile.values (Atom.bad 1 57 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 57 61), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2612 : truth profile.values (Atom.bad 1 57 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 57 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 56 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2745 : truth profile.values (Atom.bad 1 19 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 19 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2744 : truth profile.values (Atom.bad 1 19 23) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 19 23), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv445 : truth profile.values (Atom.cut 0 8 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv354 : truth profile.values (Atom.cut 0 8 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv201 : truth profile.values (Atom.cut 0 1 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 6), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv133 : truth profile.values (Atom.value 2 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have u443 : truth profile.values (Atom.cut 0 24 32) = false :=
    forceHead (sat_cut_right profile.values 0 24 32) (fun tail => stripKnown (tail) inv33)
  have u353 : truth profile.values (Atom.cut 0 12 32) = false :=
    forceHead (sat_cut_right profile.values 0 12 32) (fun tail => stripKnown (tail) inv33)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 5 (by decide)) inv133) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 7 (by decide)) u134) (fun tail => tail)
  have u3225 : truth profile.values (Atom.bad 2 7 63) = false :=
    forceHead (sat_bad_own profile.values 2 7 63) (fun tail => stripKnown (tail) u136)
  have u1911 : truth profile.values (Atom.bad 2 4 6) = false :=
    forceHead (sat_bad_own profile.values 2 4 6) (fun tail => stripKnown (tail) inv133)
  have u1910 : truth profile.values (Atom.bad 2 4 61) = false :=
    forceHead (sat_bad_own profile.values 2 4 61) (fun tail => stripKnown (tail) inv133)
  have u1555 : truth profile.values (Atom.bad 2 4 44) = false :=
    forceHead (sat_bad_own profile.values 2 4 44) (fun tail => stripKnown (tail) inv133)
  have u1554 : truth profile.values (Atom.bad 2 4 23) = false :=
    forceHead (sat_bad_own profile.values 2 4 23) (fun tail => stripKnown (tail) inv133)
  have u197 : truth profile.values (Atom.cut 0 2 4) = false :=
    forceHead (sat_cut_right profile.values 0 2 4) (fun tail => stripKnown (tail) inv5)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) inv5)
  have u355 : truth profile.values (Atom.cut 0 4 40) = false :=
    forceHead (sat_cut_left profile.values 0 4 40) (fun tail => stripKnown (tail) inv5)
  have u198 : truth profile.values (Atom.pool 0 6) = false :=
    forceHead (sat_pool profile.values 0 6) (fun tail => stripKnown (tail) u197)
  have u356 : truth profile.values (Atom.pool 0 44) = false :=
    forceHead (sat_pool profile.values 0 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u353) inv354) u355)
  have u2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    forceHead (sat_bad_pool profile.values 0 2 6) (fun tail => stripKnown (tail) u198)
  have u2827 : truth profile.values (Atom.bad 0 40 44) = false :=
    forceHead (sat_bad_pool profile.values 0 40 44) (fun tail => stripKnown (tail) u356)
  have u2610 : truth profile.values (Atom.bad 0 2 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 370) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2611) inv2612) inv2613) u1911) u1910)
  have u2826 : truth profile.values (Atom.bad 0 40 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 103) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2827) inv2745) inv2744) u1555) u1554)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 59) u2610) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 40 59) u2826) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (sat_cut_left profile.values 0 2 5) (fun tail => stripKnown (tail) u3)
  have u444 : truth profile.values (Atom.cut 0 16 40) = false :=
    forceHead (sat_cut_right profile.values 0 16 40) (fun tail => stripKnown (tail) u41)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) inv201)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (sat_pool profile.values 0 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u443) u444) inv445)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    forceHead (sat_bad_pool profile.values 0 0 7) (fun tail => stripKnown (tail) u202)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (sat_bad_pool profile.values 0 0 56) (fun tail => stripKnown (tail) u446)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 377) u2819) u2818) inv1314) u3225

theorem step7477 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 16), false), ((Atom.value 1 43), false), ((Atom.value 2 4), false)] := by
  classical
  by_contra hfalse
  have inv17 : truth profile.values (Atom.value 0 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 16), false)) (List.Mem.head _) h)
  have inv108 : truth profile.values (Atom.value 1 43) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 43), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv133 : truth profile.values (Atom.value 2 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2717 : truth profile.values (Atom.bad 1 43 59) = false :=
    forceHead (sat_bad_own profile.values 1 43 59) (fun tail => stripKnown (tail) inv108)
  have u2716 : truth profile.values (Atom.bad 1 43 47) = false :=
    forceHead (sat_bad_own profile.values 1 43 47) (fun tail => stripKnown (tail) inv108)
  have u1529 : truth profile.values (Atom.bad 2 4 20) = false :=
    forceHead (sat_bad_own profile.values 2 4 20) (fun tail => stripKnown (tail) inv133)
  have u1528 : truth profile.values (Atom.bad 2 4 47) = false :=
    forceHead (sat_bad_own profile.values 2 4 47) (fun tail => stripKnown (tail) inv133)
  have u2840 : truth profile.values (Atom.bad 0 16 59) = false :=
    forceHead (sat_bad_own profile.values 0 16 59) (fun tail => stripKnown (tail) inv17)
  have u2841 : truth profile.values (Atom.bad 0 16 20) = false :=
    forceHead (sat_bad_own profile.values 0 16 20) (fun tail => stripKnown (tail) inv17)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 292) u2840) u2841) u2717) u2716) u1529) u1528

theorem step7478 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 18), false), ((Atom.value 1 41), false), ((Atom.value 2 4), false)] := by
  classical
  by_contra hfalse
  have inv19 : truth profile.values (Atom.value 0 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 18), false)) (List.Mem.head _) h)
  have inv106 : truth profile.values (Atom.value 1 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 41), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv133 : truth profile.values (Atom.value 2 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2601 : truth profile.values (Atom.bad 1 41 45) = false :=
    forceHead (sat_bad_own profile.values 1 41 45) (fun tail => stripKnown (tail) inv106)
  have u2600 : truth profile.values (Atom.bad 1 41 59) = false :=
    forceHead (sat_bad_own profile.values 1 41 59) (fun tail => stripKnown (tail) inv106)
  have u1929 : truth profile.values (Atom.bad 2 4 22) = false :=
    forceHead (sat_bad_own profile.values 2 4 22) (fun tail => stripKnown (tail) inv133)
  have u1928 : truth profile.values (Atom.bad 2 4 45) = false :=
    forceHead (sat_bad_own profile.values 2 4 45) (fun tail => stripKnown (tail) inv133)
  have u2598 : truth profile.values (Atom.bad 0 18 59) = false :=
    forceHead (sat_bad_own profile.values 0 18 59) (fun tail => stripKnown (tail) inv19)
  have u2599 : truth profile.values (Atom.bad 0 18 22) = false :=
    forceHead (sat_bad_own profile.values 0 18 22) (fun tail => stripKnown (tail) inv19)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 289) u2598) u2599) u2600) u2601) u1929) u1928

theorem step7479 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 5), false), ((Atom.bad 1 0 5), true), ((Atom.value 0 32), true), ((Atom.cut 1 1 24), true), ((Atom.cut 1 1 6), true), ((Atom.value 0 1), true), ((Atom.value 1 34), true), ((Atom.cut 2 4 24), false), ((Atom.bad 2 12 63), true)] := by
  classical
  by_contra hfalse
  have inv6 : truth profile.values (Atom.value 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 5), false)) (List.Mem.head _) h)
  have inv2164 : truth profile.values (Atom.bad 1 0 5) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 5), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv33 : truth profile.values (Atom.value 0 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv617 : truth profile.values (Atom.cut 1 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv559 : truth profile.values (Atom.cut 1 1 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 6), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 12 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  have u337 : truth profile.values (Atom.cut 0 9 32) = false :=
    forceHead (sat_cut_right profile.values 0 9 32) (fun tail => stripKnown (tail) inv33)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) inv33)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_left profile.values 0 1 40) (fun tail => stripKnown (tail) inv2)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_left profile.values 0 1 38) (fun tail => stripKnown (tail) inv2)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_left profile.values 0 1 6) (fun tail => stripKnown (tail) inv2)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_right profile.values 1 6 32) (fun tail => stripKnown (tail) u97)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_right profile.values 1 4 34) (fun tail => stripKnown (tail) inv99)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u2283 : truth profile.values (Atom.bad 1 0 38) = false :=
    forceHead (sat_bad_pool profile.values 1 0 38) (fun tail => stripKnown (tail) u684)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 4 24) inv991) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 26 (by decide)) u153) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 26 58 (by decide)) u155) (fun tail => tail)
  have u2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    forceHead (sat_bad_own profile.values 2 58 63) (fun tail => stripKnown (tail) u187)
  have u133 : truth profile.values (Atom.value 2 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 4 24) inv991) (fun tail => tail)
  have u135 : truth profile.values (Atom.value 2 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 6 (by decide)) u133) (fun tail => tail)
  have u151 : truth profile.values (Atom.value 2 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 6 22 (by decide)) u135) (fun tail => tail)
  have u2299 : truth profile.values (Atom.bad 2 22 63) = false :=
    forceHead (sat_bad_own profile.values 2 22 63) (fun tail => stripKnown (tail) u151)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 25 (by decide)) u153) (fun tail => tail)
  have u3075 : truth profile.values (Atom.bad 2 25 63) = false :=
    forceHead (sat_bad_own profile.values 2 25 63) (fun tail => stripKnown (tail) u154)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 5 (by decide)) u133) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) inv6) (fun tail => tail)
  have u1679 : truth profile.values (Atom.bad 0 5 63) = false :=
    forceHead (sat_bad_own profile.values 0 5 63) (fun tail => stripKnown (tail) inv6)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u2165 : truth profile.values (Atom.bad 1 0 58) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 708) u1679) inv2164) (fun tail => stripKnown (tail) u2166)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 58) u2165) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7473 profile) (fun tail => stripKnown (stripKnown (tail) u820) inv99)
  have u116 : truth profile.values (Atom.value 1 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 50 51 (by decide)) u115) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (step7367 profile) u134) (fun tail => stripKnown (tail) u115)
  have u2677 : truth profile.values (Atom.bad 1 51 63) = false :=
    forceHead (sat_bad_own profile.values 1 51 63) (fun tail => stripKnown (tail) u116)
  have u211 : truth profile.values (Atom.cut 0 4 8) = false :=
    forceHead (sat_cut_right profile.values 0 4 8) (fun tail => stripKnown (tail) u9)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u338 : truth profile.values (Atom.cut 0 8 33) = false :=
    forceHead (sat_cut_left profile.values 0 8 33) (fun tail => stripKnown (tail) u9)
  have u354 : truth profile.values (Atom.cut 0 8 36) = false :=
    forceHead (sat_cut_left profile.values 0 8 36) (fun tail => stripKnown (tail) u9)
  have u445 : truth profile.values (Atom.cut 0 8 48) = false :=
    forceHead (sat_cut_left profile.values 0 8 48) (fun tail => stripKnown (tail) u9)
  have u212 : truth profile.values (Atom.pool 0 12) = false :=
    forceHead (sat_pool profile.values 0 12) (fun tail => stripKnown (tail) u211)
  have u340 : truth profile.values (Atom.pool 0 41) = false :=
    forceHead (sat_pool profile.values 0 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u337) u338) u339)
  have u2864 : truth profile.values (Atom.bad 0 0 12) = false :=
    forceHead (sat_bad_pool profile.values 0 0 12) (fun tail => stripKnown (tail) u212)
  have u1871 : truth profile.values (Atom.bad 0 33 41) = false :=
    forceHead (sat_bad_pool profile.values 0 33 41) (fun tail => stripKnown (tail) u340)
  have u3012 : truth profile.values (Atom.bad 0 0 41) = false :=
    forceHead (sat_bad_pool profile.values 0 0 41) (fun tail => stripKnown (tail) u340)
  have u2863 : truth profile.values (Atom.bad 0 0 51) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 400) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2864) u2677) inv1586)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 51) u2863) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (step7474 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u406) u1871) u135)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_left profile.values 1 8 48) (fun tail => stripKnown (tail) u73)
  have u81 : truth profile.values (Atom.value 1 16) = true :=
    forceHead (step7475 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u803) u616) u274) u1313) u327) inv617) inv559) u333) inv99) inv991)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 17 (by decide)) u81) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 16 24 (by decide)) u81) (fun tail => tail)
  have u84 : truth profile.values (Atom.value 1 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 19 (by decide)) u82) (fun tail => tail)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 25 (by decide)) u82) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 56 (by decide)) u89) (fun tail => tail)
  have u2744 : truth profile.values (Atom.bad 1 19 23) = false :=
    forceHead (sat_bad_own profile.values 1 19 23) (fun tail => stripKnown (tail) u84)
  have u2745 : truth profile.values (Atom.bad 1 19 59) = false :=
    forceHead (sat_bad_own profile.values 1 19 59) (fun tail => stripKnown (tail) u84)
  have u122 : truth profile.values (Atom.value 1 57) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 25 57 (by decide)) u90) (fun tail => tail)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    forceHead (sat_bad_own profile.values 1 56 63) (fun tail => stripKnown (tail) u121)
  have u2612 : truth profile.values (Atom.bad 1 57 59) = false :=
    forceHead (sat_bad_own profile.values 1 57 59) (fun tail => stripKnown (tail) u122)
  have u2613 : truth profile.values (Atom.bad 1 57 61) = false :=
    forceHead (sat_bad_own profile.values 1 57 61) (fun tail => stripKnown (tail) u122)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (step7476 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2613) u2612) u1314) u2745) u2744) u445) u354) inv33) u201) u133)
  have u7 : truth profile.values (Atom.value 0 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 6 (by decide)) u5) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 6 38 (by decide)) u7) (fun tail => tail)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = false :=
    forceHead (sat_bad_own profile.values 0 38 63) (fun tail => stripKnown (tail) u39)
  have u2282 : truth profile.values (Atom.bad 1 0 25) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 218) u2410) u2283) (fun tail => stripKnown (tail) u3075)
  have u618 : truth profile.values (Atom.pool 1 25) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 25) u2282) (fun tail => tail)
  have u615 : truth profile.values (Atom.cut 1 9 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 1 25) u618) (fun tail => stripKnown (stripKnown (tail) u616) inv617)
  have u74 : truth profile.values (Atom.value 1 9) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 9 16) u615) (fun tail => tail)
  have u76 : truth profile.values (Atom.value 1 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 11 (by decide)) u74) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 41 (by decide)) u74) (fun tail => tail)
  have u108 : truth profile.values (Atom.value 1 43) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 11 43 (by decide)) u76) (fun tail => tail)
  have u2405 : truth profile.values (Atom.bad 1 41 63) = false :=
    forceHead (sat_bad_own profile.values 1 41 63) (fun tail => stripKnown (tail) u106)
  have u3013 : truth profile.values (Atom.bad 0 0 22) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 457) u3012) (fun tail => stripKnown (stripKnown (tail) u2405) u2299)
  have u246 : truth profile.values (Atom.pool 0 22) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 22) u3013) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step7477 profile) (fun tail => stripKnown (stripKnown (tail) u108) u133)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (sat_cut_right profile.values 0 6 16) (fun tail => stripKnown (tail) u17)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step7478 profile) (fun tail => stripKnown (stripKnown (tail) u106) u133)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 18 (by decide)) (fun tail => stripKnown (tail) u19)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (sat_cut_right profile.values 0 4 18) (fun tail => stripKnown (tail) u19)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (sat_cut_left profile.values 0 2 20) (fun tail => stripKnown (tail) u3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 22) u246) u243) u244) u245

theorem step7480 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 18), true), ((Atom.bad 0 0 37), true), ((Atom.bad 0 0 13), true), ((Atom.cut 0 4 41), true), ((Atom.cut 0 5 40), true), ((Atom.cut 0 18 32), true), ((Atom.cut 0 13 32), true), ((Atom.cut 0 3 32), true), ((Atom.cut 1 1 50), true), ((Atom.bad 1 0 9), true), ((Atom.value 0 1), true), ((Atom.value 1 34), true), ((Atom.value 2 4), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv19 : truth profile.values (Atom.value 0 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 18), true)) (List.Mem.head _) h)
  have inv2976 : truth profile.values (Atom.bad 0 0 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 37), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv362 : truth profile.values (Atom.cut 0 4 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv361 : truth profile.values (Atom.cut 0 5 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv395 : truth profile.values (Atom.cut 0 18 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv357 : truth profile.values (Atom.cut 0 13 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv313 : truth profile.values (Atom.cut 0 3 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv763 : truth profile.values (Atom.cut 1 1 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 1 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv2304 : truth profile.values (Atom.bad 1 0 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv133 : truth profile.values (Atom.value 2 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 4), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (step7398 profile) (fun tail => tail)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (step7409 profile) (fun tail => tail)
  have u3241 : truth profile.values (Atom.bad 2 15 47) = false :=
    forceHead (step7337 profile) (fun tail => tail)
  have u3240 : truth profile.values (Atom.bad 2 15 31) = false :=
    forceHead (step7336 profile) (fun tail => tail)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (step7384 profile) (fun tail => tail)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) inv2)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) inv2)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) inv99)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u2052 : truth profile.values (Atom.bad 1 2 35) = false :=
    forceHead (sat_bad_pool profile.values 1 2 35) (fun tail => stripKnown (tail) u674)
  have u777 : truth profile.values (Atom.cut 1 22 32) = false :=
    forceHead (sat_cut_right profile.values 1 22 32) (fun tail => stripKnown (tail) u97)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u778 : truth profile.values (Atom.cut 1 20 34) = false :=
    forceHead (sat_cut_right profile.values 1 20 34) (fun tail => stripKnown (tail) inv99)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) inv99)
  have u135 : truth profile.values (Atom.value 2 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 6 (by decide)) inv133) (fun tail => tail)
  have u151 : truth profile.values (Atom.value 2 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 6 22 (by decide)) u135) (fun tail => tail)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 22 54 (by decide)) u151) (fun tail => tail)
  have u2306 : truth profile.values (Atom.bad 2 54 63) = false :=
    forceHead (sat_bad_own profile.values 2 54 63) (fun tail => stripKnown (tail) u183)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 5 (by decide)) inv133) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 37 (by decide)) u134) (fun tail => tail)
  have u3136 : truth profile.values (Atom.bad 2 37 63) = false :=
    forceHead (sat_bad_own profile.values 2 37 63) (fun tail => stripKnown (tail) u166)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u2055 : truth profile.values (Atom.bad 2 28 30) = false :=
    forceHead (sat_bad_own profile.values 2 28 30) (fun tail => stripKnown (tail) u157)
  have u2054 : truth profile.values (Atom.bad 2 28 61) = false :=
    forceHead (sat_bad_own profile.values 2 28 61) (fun tail => stripKnown (tail) u157)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u2037 : truth profile.values (Atom.bad 2 12 30) = false :=
    forceHead (sat_bad_own profile.values 2 12 30) (fun tail => stripKnown (tail) inv141)
  have u2036 : truth profile.values (Atom.bad 2 12 45) = false :=
    forceHead (sat_bad_own profile.values 2 12 45) (fun tail => stripKnown (tail) inv141)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 18 (by decide)) (fun tail => stripKnown (tail) inv19)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 18 (by decide)) (fun tail => stripKnown (tail) inv19)
  have u262 : truth profile.values (Atom.cut 0 8 18) = false :=
    forceHead (sat_cut_right profile.values 0 8 18) (fun tail => stripKnown (tail) inv19)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) u3)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_left profile.values 0 2 33) (fun tail => stripKnown (tail) u3)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (sat_cut_left profile.values 0 2 48) (fun tail => stripKnown (tail) u3)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (sat_cut_right profile.values 0 10 16) (fun tail => stripKnown (tail) u17)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (sat_cut_left profile.values 0 16 34) (fun tail => stripKnown (tail) u17)
  have u264 : truth profile.values (Atom.pool 0 26) = false :=
    forceHead (sat_pool profile.values 0 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u261) u262) u263)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv313) u314) u315)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (sat_pool profile.values 0 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv395) u396) u397)
  have u2977 : truth profile.values (Atom.bad 0 0 26) = false :=
    forceHead (sat_bad_pool profile.values 0 0 26) (fun tail => stripKnown (tail) u264)
  have u2050 : truth profile.values (Atom.bad 0 33 35) = false :=
    forceHead (sat_bad_pool profile.values 0 33 35) (fun tail => stripKnown (tail) u316)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (sat_bad_pool profile.values 0 0 50) (fun tail => stripKnown (tail) u398)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 617) u2977) inv2976) (fun tail => stripKnown (tail) u3136)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 401) u2961) inv2960) (fun tail => stripKnown (tail) u3165)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 26 63) u1676) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u650 : truth profile.values (Atom.pool 1 30) = false :=
    forceHead (stripKnown (step7274 profile) u91) (fun tail => stripKnown (tail) u649)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 50 (by decide)) (fun tail => stripKnown (tail) u115)
  have u784 : truth profile.values (Atom.pool 1 54) = false :=
    forceHead (stripKnown (step7437 profile) u115) (fun tail => stripKnown (stripKnown (tail) u777) u778)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_left profile.values 1 18 33) (fun tail => stripKnown (tail) u83)
  have u2035 : truth profile.values (Atom.bad 1 18 30) = false :=
    forceHead (sat_bad_pool profile.values 1 18 30) (fun tail => stripKnown (tail) u650)
  have u2053 : truth profile.values (Atom.bad 1 2 30) = false :=
    forceHead (sat_bad_pool profile.values 1 2 30) (fun tail => stripKnown (tail) u650)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_right profile.values 1 3 48) (fun tail => stripKnown (tail) u113)
  have u2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    forceHead (sat_bad_pool profile.values 1 0 54) (fun tail => stripKnown (tail) u784)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_left profile.values 1 16 35) (fun tail => stripKnown (tail) u81)
  have u2051 : truth profile.values (Atom.bad 0 33 61) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 237) u2050) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2052) u2053) u2054) u2055)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) inv763)
  have u1779 : truth profile.values (Atom.bad 0 9 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 672) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2304) u2305) u2306)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 61) u2051) (fun tail => tail)
  have u2034 : truth profile.values (Atom.bad 1 18 51) = false :=
    forceHead (sat_bad_pool profile.values 1 18 51) (fun tail => stripKnown (tail) u764)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 9 63) u1779) (fun tail => tail)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_right profile.values 0 12 33) (fun tail => stripKnown (tail) u34)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (step7332 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u34) u75) u73) u67) u764) u3240) u3241)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 9 (by decide)) (fun tail => stripKnown (tail) u10)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_left profile.values 0 9 36) (fun tail => stripKnown (tail) u10)
  have u2032 : truth profile.values (Atom.bad 0 33 51) = false :=
    forceHead (sat_bad_pool profile.values 0 33 51) (fun tail => stripKnown (tail) u406)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (sat_cut_left profile.values 0 8 37) (fun tail => stripKnown (tail) u9)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv357) u358) u359) u360) inv361) inv362) u363)
  have u2033 : truth profile.values (Atom.bad 0 33 45) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 156) u2032) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2034) u2035) u2036) u2037)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 33 45) u2033) u364

theorem step7481 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 1), true), ((Atom.bad 1 0 9), true), ((Atom.value 0 1), true), ((Atom.value 1 34), true), ((Atom.cut 2 4 24), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv66 : truth profile.values (Atom.value 1 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), true)) (List.Mem.head _) h)
  have inv2304 : truth profile.values (Atom.bad 1 0 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 9), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) inv2)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) inv2)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_right profile.values 1 16 34) (fun tail => stripKnown (tail) inv99)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    forceHead (sat_bad_pool profile.values 1 0 50) (fun tail => stripKnown (tail) u756)
  have u133 : truth profile.values (Atom.value 2 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 4 24) inv991) (fun tail => tail)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u1586 : truth profile.values (Atom.bad 2 12 63) = false :=
    forceHead (sat_bad_own profile.values 2 12 63) (fun tail => stripKnown (tail) inv141)
  have u553 : truth profile.values (Atom.cut 1 1 4) = false :=
    forceHead (sat_cut_left profile.values 1 1 4) (fun tail => stripKnown (tail) inv66)
  have u559 : truth profile.values (Atom.cut 1 1 6) = false :=
    forceHead (sat_cut_left profile.values 1 1 6) (fun tail => stripKnown (tail) inv66)
  have u573 : truth profile.values (Atom.cut 1 1 12) = false :=
    forceHead (sat_cut_left profile.values 1 1 12) (fun tail => stripKnown (tail) inv66)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (sat_cut_left profile.values 1 1 24) (fun tail => stripKnown (tail) inv66)
  have u629 : truth profile.values (Atom.cut 1 1 26) = false :=
    forceHead (sat_cut_left profile.values 1 1 26) (fun tail => stripKnown (tail) inv66)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) inv66)
  have u554 : truth profile.values (Atom.pool 1 5) = false :=
    forceHead (sat_pool profile.values 1 5) (fun tail => stripKnown (tail) u553)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7459 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u629) inv99) inv991) inv141)
  have u2164 : truth profile.values (Atom.bad 1 0 5) = false :=
    forceHead (sat_bad_pool profile.values 1 0 5) (fun tail => stripKnown (tail) u554)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) u33)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) u33)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (sat_cut_right profile.values 0 18 32) (fun tail => stripKnown (tail) u33)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7479 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2164) u33) u617) u559) inv2) inv99) inv991) u1586)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_left profile.values 0 5 8) (fun tail => stripKnown (tail) u6)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_left profile.values 0 4 33) (fun tail => stripKnown (tail) u5)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u2976 : truth profile.values (Atom.bad 0 0 37) = false :=
    forceHead (sat_bad_pool profile.values 0 0 37) (fun tail => stripKnown (tail) u322)
  have u19 : truth profile.values (Atom.value 0 18) = true :=
    forceHead (step7480 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2976) u2960) u362) u361) u395) u357) u313) u763) inv2304) inv2) inv99) u133) inv141)
  have u51 : truth profile.values (Atom.value 0 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 18 50 (by decide)) u19) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = false :=
    forceHead (stripKnown (step7478 profile) u19) (fun tail => stripKnown (tail) u133)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    forceHead (sat_bad_own profile.values 0 50 63) (fun tail => stripKnown (tail) u51)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 41 (by decide)) (fun tail => stripKnown (tail) u106)
  have u2096 : truth profile.values (Atom.bad 1 0 13) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 74) u2494) u2097) (fun tail => stripKnown (tail) u3165)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 9 (by decide)) (fun tail => stripKnown (tail) u74)
  have u572 : truth profile.values (Atom.cut 1 4 9) = false :=
    forceHead (sat_cut_right profile.values 1 4 9) (fun tail => stripKnown (tail) u74)
  have u574 : truth profile.values (Atom.pool 1 13) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 13) u2096) (fun tail => tail)
  have u571 : truth profile.values (Atom.cut 1 5 8) = false :=
    forceHead (sat_cut_right profile.values 1 5 8) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 13) u574) u571) u572) u573

theorem step7482 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 1), false), ((Atom.value 0 1), true), ((Atom.bad 1 1 33), true), ((Atom.cut 2 4 24), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv66 : truth profile.values (Atom.value 1 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 1), false)) (List.Mem.head _) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2381 : truth profile.values (Atom.bad 1 1 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 1 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2664 : truth profile.values (Atom.bad 1 1 3) = false :=
    forceHead (step7423 profile) (fun tail => tail)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) inv2)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3028 : truth profile.values (Atom.bad 0 32 33) = false :=
    forceHead (sat_bad_pool profile.values 0 32 33) (fun tail => stripKnown (tail) u310)
  have u229 : truth profile.values (Atom.cut 0 1 16) = false :=
    forceHead (sat_cut_left profile.values 0 1 16) (fun tail => stripKnown (tail) inv2)
  have u230 : truth profile.values (Atom.pool 0 17) = false :=
    forceHead (sat_pool profile.values 0 17) (fun tail => stripKnown (tail) u229)
  have u3020 : truth profile.values (Atom.bad 0 16 17) = false :=
    forceHead (sat_bad_pool profile.values 0 16 17) (fun tail => stripKnown (tail) u230)
  have u195 : truth profile.values (Atom.cut 0 1 4) = false :=
    forceHead (sat_cut_left profile.values 0 1 4) (fun tail => stripKnown (tail) inv2)
  have u196 : truth profile.values (Atom.pool 0 5) = false :=
    forceHead (sat_pool profile.values 0 5) (fun tail => stripKnown (tail) u195)
  have u2925 : truth profile.values (Atom.bad 0 4 5) = false :=
    forceHead (sat_bad_pool profile.values 0 4 5) (fun tail => stripKnown (tail) u196)
  have u193 : truth profile.values (Atom.cut 0 1 2) = false :=
    forceHead (sat_cut_left profile.values 0 1 2) (fun tail => stripKnown (tail) inv2)
  have u194 : truth profile.values (Atom.pool 0 3) = false :=
    forceHead (sat_pool profile.values 0 3) (fun tail => stripKnown (tail) u193)
  have u2662 : truth profile.values (Atom.bad 0 2 3) = false :=
    forceHead (sat_bad_pool profile.values 0 2 3) (fun tail => stripKnown (tail) u194)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) inv2)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 4 24) inv991) (fun tail => tail)
  have u155 : truth profile.values (Atom.value 2 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 26 (by decide)) u153) (fun tail => tail)
  have u187 : truth profile.values (Atom.value 2 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 26 58 (by decide)) u155) (fun tail => tail)
  have u2274 : truth profile.values (Atom.bad 2 58 62) = false :=
    forceHead (sat_bad_own profile.values 2 58 62) (fun tail => stripKnown (tail) u187)
  have u2273 : truth profile.values (Atom.bad 2 58 59) = false :=
    forceHead (sat_bad_own profile.values 2 58 59) (fun tail => stripKnown (tail) u187)
  have u2159 : truth profile.values (Atom.bad 2 26 63) = false :=
    forceHead (sat_bad_own profile.values 2 26 63) (fun tail => stripKnown (tail) u155)
  have u133 : truth profile.values (Atom.value 2 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 4 24) inv991) (fun tail => tail)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 28 60 (by decide)) u157) (fun tail => tail)
  have u2067 : truth profile.values (Atom.bad 2 60 62) = false :=
    forceHead (sat_bad_own profile.values 2 60 62) (fun tail => stripKnown (tail) u189)
  have u2066 : truth profile.values (Atom.bad 2 60 61) = false :=
    forceHead (sat_bad_own profile.values 2 60 61) (fun tail => stripKnown (tail) u189)
  have u143 : truth profile.values (Atom.value 2 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 14 (by decide)) inv141) (fun tail => tail)
  have u175 : truth profile.values (Atom.value 2 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 46 (by decide)) u143) (fun tail => tail)
  have u2364 : truth profile.values (Atom.bad 2 46 62) = false :=
    forceHead (sat_bad_own profile.values 2 46 62) (fun tail => stripKnown (tail) u175)
  have u2363 : truth profile.values (Atom.bad 2 46 47) = false :=
    forceHead (sat_bad_own profile.values 2 46 47) (fun tail => stripKnown (tail) u175)
  have u159 : truth profile.values (Atom.value 2 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 30 (by decide)) u143) (fun tail => tail)
  have u2371 : truth profile.values (Atom.bad 2 30 62) = false :=
    forceHead (sat_bad_own profile.values 2 30 62) (fun tail => stripKnown (tail) u159)
  have u2370 : truth profile.values (Atom.bad 2 30 31) = false :=
    forceHead (sat_bad_own profile.values 2 30 31) (fun tail => stripKnown (tail) u159)
  have u70 : truth profile.values (Atom.value 1 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 5 (by decide)) inv66) (fun tail => tail)
  have u74 : truth profile.values (Atom.value 1 9) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 9 (by decide)) inv66) (fun tail => tail)
  have u2380 : truth profile.values (Atom.bad 1 1 31) = false :=
    forceHead (sat_bad_own profile.values 1 1 31) (fun tail => stripKnown (tail) inv66)
  have u2392 : truth profile.values (Atom.bad 1 1 47) = false :=
    forceHead (sat_bad_own profile.values 1 1 47) (fun tail => stripKnown (tail) inv66)
  have u2393 : truth profile.values (Atom.bad 1 1 17) = false :=
    forceHead (sat_bad_own profile.values 1 1 17) (fun tail => stripKnown (tail) inv66)
  have u2560 : truth profile.values (Atom.bad 1 1 59) = false :=
    forceHead (sat_bad_own profile.values 1 1 59) (fun tail => stripKnown (tail) inv66)
  have u2561 : truth profile.values (Atom.bad 1 1 5) = false :=
    forceHead (sat_bad_own profile.values 1 1 5) (fun tail => stripKnown (tail) inv66)
  have u2665 : truth profile.values (Atom.bad 1 1 61) = false :=
    forceHead (sat_bad_own profile.values 1 1 61) (fun tail => stripKnown (tail) inv66)
  have u102 : truth profile.values (Atom.value 1 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 5 37 (by decide)) u70) (fun tail => tail)
  have u106 : truth profile.values (Atom.value 1 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 9 41 (by decide)) u74) (fun tail => tail)
  have u3029 : truth profile.values (Atom.bad 0 32 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 241) u3028) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2381) u2380) u2371) u2370)
  have u3021 : truth profile.values (Atom.bad 0 16 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 565) u3020) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2393) u2392) u2364) u2363)
  have u2926 : truth profile.values (Atom.bad 0 4 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 709) u2925) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2561) u2560) u2274) u2273)
  have u2663 : truth profile.values (Atom.bad 0 2 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 721) u2662) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2664) u2665) u2067) u2066)
  have u2469 : truth profile.values (Atom.bad 1 37 63) = false :=
    forceHead (sat_bad_own profile.values 1 37 63) (fun tail => stripKnown (tail) u102)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step7478 profile) (fun tail => stripKnown (stripKnown (tail) u106) u133)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 62) u3029) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 16 62) u3021) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 4 62) u2926) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 62) u2663) (fun tail => tail)
  have u262 : truth profile.values (Atom.cut 0 8 18) = false :=
    forceHead (sat_cut_right profile.values 0 8 18) (fun tail => stripKnown (tail) u19)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) u33)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (sat_cut_right profile.values 0 10 16) (fun tail => stripKnown (tail) u17)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_left profile.values 0 4 33) (fun tail => stripKnown (tail) u5)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (sat_cut_left profile.values 0 2 24) (fun tail => stripKnown (tail) u3)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u264 : truth profile.values (Atom.pool 0 26) = false :=
    forceHead (sat_pool profile.values 0 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u261) u262) u263)
  have u2976 : truth profile.values (Atom.bad 0 0 37) = false :=
    forceHead (sat_bad_pool profile.values 0 0 37) (fun tail => stripKnown (tail) u322)
  have u2977 : truth profile.values (Atom.bad 0 0 26) = false :=
    forceHead (sat_bad_pool profile.values 0 0 26) (fun tail => stripKnown (tail) u264)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 475) u2976) u2977) u2469) u2159

theorem step7483 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 1), true), ((Atom.value 1 34), true), ((Atom.cut 2 4 24), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.head _) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u667 : truth profile.values (Atom.cut 1 1 32) = false :=
    forceHead (sat_cut_right profile.values 1 1 32) (fun tail => stripKnown (tail) u97)
  have u668 : truth profile.values (Atom.pool 1 33) = false :=
    forceHead (sat_pool profile.values 1 33) (fun tail => stripKnown (tail) u667)
  have u2381 : truth profile.values (Atom.bad 1 1 33) = false :=
    forceHead (sat_bad_pool profile.values 1 1 33) (fun tail => stripKnown (tail) u668)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (step7482 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2) u2381) inv991) inv141)
  have u561 : truth profile.values (Atom.cut 1 1 8) = false :=
    forceHead (sat_cut_left profile.values 1 1 8) (fun tail => stripKnown (tail) u66)
  have u2304 : truth profile.values (Atom.bad 1 0 9) = true :=
    forceHead (stripKnown (step7481 profile) u66) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2) inv99) inv991) inv141)
  have u562 : truth profile.values (Atom.pool 1 9) = false :=
    forceHead (sat_pool profile.values 1 9) (fun tail => stripKnown (tail) u561)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 9) u2304) u562

theorem step7484 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 34), true), ((Atom.cut 2 4 24), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.head _) h)
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 4 24) inv991) (fun tail => tail)
  have u135 : truth profile.values (Atom.value 2 6) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 6 (by decide)) u133) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 6 38 (by decide)) u135) (fun tail => tail)
  have u2330 : truth profile.values (Atom.bad 2 38 62) = false :=
    forceHead (sat_bad_own profile.values 2 38 62) (fun tail => stripKnown (tail) u167)
  have u2329 : truth profile.values (Atom.bad 2 38 39) = false :=
    forceHead (sat_bad_own profile.values 2 38 39) (fun tail => stripKnown (tail) u167)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 34 (by decide)) (fun tail => stripKnown (tail) inv99)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) inv99)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (step7483 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv99) inv991) inv141)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 1 3 (by decide)) u2) (fun tail => tail)
  have u1894 : truth profile.values (Atom.bad 0 1 39) = false :=
    forceHead (sat_bad_own profile.values 0 1 39) (fun tail => stripKnown (tail) u2)
  have u1895 : truth profile.values (Atom.bad 0 1 25) = false :=
    forceHead (sat_bad_own profile.values 0 1 25) (fun tail => stripKnown (tail) u2)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 618) u1895) u1894) u2327) (fun tail => stripKnown (stripKnown (tail) u2329) u2330)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 62) u2328) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) u1606) (fun tail => stripKnown (tail) u1608)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) u634

theorem step7485 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 3), false), ((Atom.value 1 24), true), ((Atom.cut 2 4 24), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.head _) h)
  have inv89 : truth profile.values (Atom.value 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_left profile.values 1 8 48) (fun tail => stripKnown (tail) u73)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (sat_cut_left profile.values 1 24 32) (fun tail => stripKnown (tail) inv89)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) u81)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u1366 : truth profile.values (Atom.bad 1 32 56) = false :=
    forceHead (sat_bad_pool profile.values 1 32 56) (fun tail => stripKnown (tail) u804)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) inv89) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (step7484 profile) (fun tail => stripKnown (stripKnown (tail) inv991) inv141)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7363 profile) (fun tail => stripKnown (stripKnown (tail) u157) u99)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 4 24) inv991) (fun tail => tail)
  have u1368 : truth profile.values (Atom.bad 2 24 56) = false :=
    forceHead (sat_bad_own profile.values 2 24 56) (fun tail => stripKnown (tail) u153)
  have u1367 : truth profile.values (Atom.bad 2 24 31) = false :=
    forceHead (sat_bad_own profile.values 2 24 31) (fun tail => stripKnown (tail) u153)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) inv4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) inv4) (fun tail => tail)
  have u1317 : truth profile.values (Atom.bad 0 7 31) = false :=
    forceHead (sat_bad_own profile.values 0 7 31) (fun tail => stripKnown (tail) u8)
  have u1318 : truth profile.values (Atom.bad 0 7 39) = false :=
    forceHead (sat_bad_own profile.values 0 7 39) (fun tail => stripKnown (tail) u8)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    forceHead (sat_bad_own profile.values 0 35 63) (fun tail => stripKnown (tail) u36)
  have u1365 : truth profile.values (Atom.bad 1 32 39) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 459) u1318) u1317) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1366) u1367) u1368)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 234) u1431) (fun tail => stripKnown (stripKnown (tail) u1607) u1608)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 39) u1365) (fun tail => tail)
  have u674 : truth profile.values (Atom.pool 1 35) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 35) u1606) (fun tail => tail)
  have u667 : truth profile.values (Atom.cut 1 1 32) = false :=
    forceHead (sat_cut_right profile.values 1 1 32) (fun tail => stripKnown (tail) u97)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_right profile.values 1 3 32) (fun tail => stripKnown (tail) u97)
  have u668 : truth profile.values (Atom.pool 1 33) = false :=
    forceHead (sat_pool profile.values 1 33) (fun tail => stripKnown (tail) u667)
  have u673 : truth profile.values (Atom.cut 1 1 34) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 35) u674) u671) u672) (fun tail => tail)
  have u2381 : truth profile.values (Atom.bad 1 1 33) = false :=
    forceHead (sat_bad_pool profile.values 1 1 33) (fun tail => stripKnown (tail) u668)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 1 34) u673) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7482 profile) u66) u2) u2381) inv991) inv141

theorem step7486 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 4), false), ((Atom.bad 1 35 59), true), ((Atom.bad 1 35 39), true), ((Atom.bad 2 24 28), true), ((Atom.bad 2 24 59), true)] := by
  classical
  by_contra hfalse
  have inv5 : truth profile.values (Atom.value 0 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), false)) (List.Mem.head _) h)
  have inv2753 : truth profile.values (Atom.bad 1 35 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 59), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2752 : truth profile.values (Atom.bad 1 35 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2750 : truth profile.values (Atom.bad 0 4 39) = false :=
    forceHead (sat_bad_own profile.values 0 4 39) (fun tail => stripKnown (tail) inv5)
  have u2751 : truth profile.values (Atom.bad 0 4 28) = false :=
    forceHead (sat_bad_own profile.values 0 4 28) (fun tail => stripKnown (tail) inv5)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 463) u2750) u2751) inv2752) inv2753) inv1504) inv1503

theorem step7487 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 4 24), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv991 : truth profile.values (Atom.cut 2 4 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 4 24), false)) (List.Mem.head _) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u158 : truth profile.values (Atom.value 2 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 29 (by decide)) u142) (fun tail => tail)
  have u3175 : truth profile.values (Atom.bad 2 29 63) = false :=
    forceHead (sat_bad_own profile.values 2 29 63) (fun tail => stripKnown (tail) u158)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u133 : truth profile.values (Atom.value 2 4) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 4 24) inv991) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 4 24) inv991) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 4 5 (by decide)) u133) (fun tail => tail)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = false :=
    forceHead (sat_bad_own profile.values 2 4 39) (fun tail => stripKnown (tail) u133)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_own profile.values 2 4 28) (fun tail => stripKnown (tail) u133)
  have u1934 : truth profile.values (Atom.bad 2 4 13) = false :=
    forceHead (sat_bad_own profile.values 2 4 13) (fun tail => stripKnown (tail) u133)
  have u1935 : truth profile.values (Atom.bad 2 4 54) = false :=
    forceHead (sat_bad_own profile.values 2 4 54) (fun tail => stripKnown (tail) u133)
  have u1970 : truth profile.values (Atom.bad 2 4 21) = false :=
    forceHead (sat_bad_own profile.values 2 4 21) (fun tail => stripKnown (tail) u133)
  have u1971 : truth profile.values (Atom.bad 2 4 46) = false :=
    forceHead (sat_bad_own profile.values 2 4 46) (fun tail => stripKnown (tail) u133)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    forceHead (sat_bad_own profile.values 2 24 59) (fun tail => stripKnown (tail) u153)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_own profile.values 2 24 28) (fun tail => stripKnown (tail) u153)
  have u1753 : truth profile.values (Atom.bad 2 24 29) = false :=
    forceHead (sat_bad_own profile.values 2 24 29) (fun tail => stripKnown (tail) u153)
  have u1754 : truth profile.values (Atom.bad 2 24 58) = false :=
    forceHead (sat_bad_own profile.values 2 24 58) (fun tail => stripKnown (tail) u153)
  have u136 : truth profile.values (Atom.value 2 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 7 (by decide)) u134) (fun tail => tail)
  have u3225 : truth profile.values (Atom.bad 2 7 63) = false :=
    forceHead (sat_bad_own profile.values 2 7 63) (fun tail => stripKnown (tail) u136)
  have u99 : truth profile.values (Atom.value 1 34) = true :=
    forceHead (step7484 profile) (fun tail => stripKnown (stripKnown (tail) inv991) inv141)
  have u100 : truth profile.values (Atom.value 1 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 35 (by decide)) u99) (fun tail => tail)
  have u107 : truth profile.values (Atom.value 1 42) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 42 (by decide)) u99) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 34 50 (by decide)) u99) (fun tail => tail)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = false :=
    forceHead (sat_bad_own profile.values 1 34 63) (fun tail => stripKnown (tail) u99)
  have u1751 : truth profile.values (Atom.bad 1 34 39) = false :=
    forceHead (sat_bad_own profile.values 1 34 39) (fun tail => stripKnown (tail) u99)
  have u1752 : truth profile.values (Atom.bad 1 34 58) = false :=
    forceHead (sat_bad_own profile.values 1 34 58) (fun tail => stripKnown (tail) u99)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (step7363 profile) (fun tail => stripKnown (stripKnown (tail) u157) u99)
  have u108 : truth profile.values (Atom.value 1 43) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 35 43 (by decide)) u100) (fun tail => tail)
  have u2752 : truth profile.values (Atom.bad 1 35 39) = false :=
    forceHead (sat_bad_own profile.values 1 35 39) (fun tail => stripKnown (tail) u100)
  have u2753 : truth profile.values (Atom.bad 1 35 59) = false :=
    forceHead (sat_bad_own profile.values 1 35 59) (fun tail => stripKnown (tail) u100)
  have u1968 : truth profile.values (Atom.bad 1 42 59) = false :=
    forceHead (sat_bad_own profile.values 1 42 59) (fun tail => stripKnown (tail) u107)
  have u1969 : truth profile.values (Atom.bad 1 42 46) = false :=
    forceHead (sat_bad_own profile.values 1 42 46) (fun tail => stripKnown (tail) u107)
  have u1932 : truth profile.values (Atom.bad 1 50 59) = false :=
    forceHead (sat_bad_own profile.values 1 50 59) (fun tail => stripKnown (tail) u115)
  have u1933 : truth profile.values (Atom.bad 1 50 54) = false :=
    forceHead (sat_bad_own profile.values 1 50 54) (fun tail => stripKnown (tail) u115)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (step7367 profile) u134) (fun tail => stripKnown (tail) u115)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_left profile.values 0 1 6) (fun tail => stripKnown (tail) u2)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) u2)
  have u241 : truth profile.values (Atom.cut 0 1 20) = false :=
    forceHead (sat_cut_left profile.values 0 1 20) (fun tail => stripKnown (tail) u2)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_left profile.values 0 1 28) (fun tail => stripKnown (tail) u2)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step7477 profile) (fun tail => stripKnown (stripKnown (tail) u108) u133)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (sat_cut_right profile.values 0 5 8) (fun tail => stripKnown (tail) u9)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u445 : truth profile.values (Atom.cut 0 8 48) = false :=
    forceHead (sat_cut_left profile.values 0 8 48) (fun tail => stripKnown (tail) u9)
  have u239 : truth profile.values (Atom.cut 0 5 16) = false :=
    forceHead (sat_cut_right profile.values 0 5 16) (fun tail => stripKnown (tail) u17)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_right profile.values 0 12 16) (fun tail => stripKnown (tail) u17)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u444 : truth profile.values (Atom.cut 0 16 40) = false :=
    forceHead (sat_cut_left profile.values 0 16 40) (fun tail => stripKnown (tail) u17)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (step7486 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2753) u2752) u1504) u1503)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) u5)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u240 : truth profile.values (Atom.cut 0 4 17) = false :=
    forceHead (sat_cut_left profile.values 0 4 17) (fun tail => stripKnown (tail) u5)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) u5)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (sat_pool profile.values 0 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u239) u240) u241)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) u274) u275)
  have u1931 : truth profile.values (Atom.bad 0 9 13) = false :=
    forceHead (sat_bad_pool profile.values 0 9 13) (fun tail => stripKnown (tail) u216)
  have u1967 : truth profile.values (Atom.bad 0 17 21) = false :=
    forceHead (sat_bad_pool profile.values 0 17 21) (fun tail => stripKnown (tail) u242)
  have u2823 : truth profile.values (Atom.bad 0 24 28) = false :=
    forceHead (sat_bad_pool profile.values 0 24 28) (fun tail => stripKnown (tail) u276)
  have u1930 : truth profile.values (Atom.bad 0 9 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 345) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1931) u1932) u1933) u1934) u1935)
  have u1966 : truth profile.values (Atom.bad 0 17 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 291) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1967) u1968) u1969) u1970) u1971)
  have u2822 : truth profile.values (Atom.bad 0 24 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 265) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2823) u2753) u2752) u1563) u1562)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 9 59) u1930) (fun tail => tail)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 17 59) u1966) (fun tail => tail)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 24 59) u2822) (fun tail => tail)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_left profile.values 0 9 20) (fun tail => stripKnown (tail) u10)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_right profile.values 0 12 17) (fun tail => stripKnown (tail) u18)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u443 : truth profile.values (Atom.cut 0 24 32) = false :=
    forceHead (sat_cut_left profile.values 0 24 32) (fun tail => stripKnown (tail) u25)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (sat_pool profile.values 0 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u443) u444) u445)
  have u1750 : truth profile.values (Atom.bad 0 5 29) = false :=
    forceHead (sat_bad_pool profile.values 0 5 29) (fun tail => stripKnown (tail) u284)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = false :=
    forceHead (sat_bad_pool profile.values 0 0 29) (fun tail => stripKnown (tail) u284)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (sat_bad_pool profile.values 0 0 56) (fun tail => stripKnown (tail) u446)
  have u1749 : truth profile.values (Atom.bad 0 5 39) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 462) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1750) u1751) u1752) u1753) u1754)
  have u2955 : truth profile.values (Atom.bad 0 0 34) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 482) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2954) u1620) u3175)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 5 39) u1749) (fun tail => tail)
  have u312 : truth profile.values (Atom.pool 0 34) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 34) u2955) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (sat_cut_right profile.values 0 2 5) (fun tail => stripKnown (tail) u6)
  have u311 : truth profile.values (Atom.cut 0 2 32) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 34) u312) (fun tail => tail)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u3 : truth profile.values (Atom.value 0 2) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 2 32) u311) (fun tail => tail)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    forceHead (sat_bad_pool profile.values 0 0 7) (fun tail => stripKnown (tail) u202)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 2 3 (by decide)) u3) (fun tail => tail)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 377) u2819) u2818) (fun tail => stripKnown (tail) u3225)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (step7485 profile) u4) (fun tail => stripKnown (stripKnown (tail) inv991) inv141)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 1 24 56 (by decide)) u89) u121

theorem step7488 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 2), false), ((Atom.bad 0 2 18), true), ((Atom.bad 0 7 63), true), ((Atom.bad 0 2 3), true), ((Atom.value 2 24), false), ((Atom.bad 0 2 6), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv3 : truth profile.values (Atom.value 0 2) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 2), false)) (List.Mem.head _) h)
  have inv2515 : truth profile.values (Atom.bad 0 2 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 18), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 7 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2662 : truth profile.values (Atom.bad 0 2 3) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 3), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv153 : truth profile.values (Atom.value 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2611 : truth profile.values (Atom.bad 0 2 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 6), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u2071 : truth profile.values (Atom.bad 1 32 34) = false :=
    forceHead (step7434 profile) (fun tail => tail)
  have u2078 : truth profile.values (Atom.bad 1 16 18) = false :=
    forceHead (step7431 profile) (fun tail => tail)
  have u2168 : truth profile.values (Atom.bad 1 4 6) = false :=
    forceHead (step7425 profile) (fun tail => tail)
  have u2664 : truth profile.values (Atom.bad 1 1 3) = false :=
    forceHead (step7423 profile) (fun tail => tail)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  have u558 : truth profile.values (Atom.cut 1 2 5) = false :=
    forceHead (step7387 profile) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 25 (by decide)) inv153) (fun tail => tail)
  have u186 : truth profile.values (Atom.value 2 57) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 25 57 (by decide)) u154) (fun tail => tail)
  have u3132 : truth profile.values (Atom.bad 2 57 61) = false :=
    forceHead (sat_bad_own profile.values 2 57 61) (fun tail => stripKnown (tail) u186)
  have u3131 : truth profile.values (Atom.bad 2 57 59) = false :=
    forceHead (sat_bad_own profile.values 2 57 59) (fun tail => stripKnown (tail) u186)
  have u185 : truth profile.values (Atom.value 2 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 24 56 (by decide)) inv153) (fun tail => tail)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = false :=
    forceHead (sat_bad_own profile.values 2 56 63) (fun tail => stripKnown (tail) u185)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 28 60 (by decide)) u157) (fun tail => tail)
  have u2067 : truth profile.values (Atom.bad 2 60 62) = false :=
    forceHead (sat_bad_own profile.values 2 60 62) (fun tail => stripKnown (tail) u189)
  have u2066 : truth profile.values (Atom.bad 2 60 61) = false :=
    forceHead (sat_bad_own profile.values 2 60 61) (fun tail => stripKnown (tail) u189)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 13 (by decide)) inv141) (fun tail => tail)
  have u174 : truth profile.values (Atom.value 2 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 45 (by decide)) u142) (fun tail => tail)
  have u3174 : truth profile.values (Atom.bad 2 45 61) = false :=
    forceHead (sat_bad_own profile.values 2 45 61) (fun tail => stripKnown (tail) u174)
  have u3173 : truth profile.values (Atom.bad 2 45 47) = false :=
    forceHead (sat_bad_own profile.values 2 45 47) (fun tail => stripKnown (tail) u174)
  have u158 : truth profile.values (Atom.value 2 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 13 29 (by decide)) u142) (fun tail => tail)
  have u3177 : truth profile.values (Atom.bad 2 29 61) = false :=
    forceHead (sat_bad_own profile.values 2 29 61) (fun tail => stripKnown (tail) u158)
  have u3176 : truth profile.values (Atom.bad 2 29 31) = false :=
    forceHead (sat_bad_own profile.values 2 29 31) (fun tail => stripKnown (tail) u158)
  have u3172 : truth profile.values (Atom.bad 2 13 61) = false :=
    forceHead (sat_bad_own profile.values 2 13 61) (fun tail => stripKnown (tail) u142)
  have u3171 : truth profile.values (Atom.bad 2 13 15) = false :=
    forceHead (sat_bad_own profile.values 2 13 15) (fun tail => stripKnown (tail) u142)
  have u2506 : truth profile.values (Atom.bad 0 2 31) = false :=
    forceHead (sat_bad_own profile.values 0 2 31) (fun tail => stripKnown (tail) inv3)
  have u2507 : truth profile.values (Atom.bad 0 2 34) = false :=
    forceHead (sat_bad_own profile.values 0 2 34) (fun tail => stripKnown (tail) inv3)
  have u2514 : truth profile.values (Atom.bad 0 2 47) = false :=
    forceHead (sat_bad_own profile.values 0 2 47) (fun tail => stripKnown (tail) inv3)
  have u2518 : truth profile.values (Atom.bad 0 2 15) = false :=
    forceHead (sat_bad_own profile.values 0 2 15) (fun tail => stripKnown (tail) inv3)
  have u2519 : truth profile.values (Atom.bad 0 2 50) = false :=
    forceHead (sat_bad_own profile.values 0 2 50) (fun tail => stripKnown (tail) inv3)
  have u2610 : truth profile.values (Atom.bad 0 2 59) = false :=
    forceHead (sat_bad_own profile.values 0 2 59) (fun tail => stripKnown (tail) inv3)
  have u2663 : truth profile.values (Atom.bad 0 2 62) = false :=
    forceHead (sat_bad_own profile.values 0 2 62) (fun tail => stripKnown (tail) inv3)
  have u2070 : truth profile.values (Atom.bad 1 32 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 479) u2507) u2506) u2071) (fun tail => stripKnown (stripKnown (tail) u3176) u3177)
  have u2077 : truth profile.values (Atom.bad 1 16 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 641) inv2515) u2514) u2078) (fun tail => stripKnown (stripKnown (tail) u3173) u3174)
  have u2167 : truth profile.values (Atom.bad 1 4 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 713) inv2611) u2610) u2168) (fun tail => stripKnown (stripKnown (tail) u3131) u3132)
  have u2665 : truth profile.values (Atom.bad 1 1 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 721) inv2662) u2663) u2664) (fun tail => stripKnown (stripKnown (tail) u2067) u2066)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 61) u2070) (fun tail => tail)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 61) u2077) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 4 61) u2167) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 1 61) u2665) (fun tail => tail)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_right profile.values 1 18 32) (fun tail => stripKnown (tail) u97)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (sat_cut_right profile.values 1 24 32) (fun tail => stripKnown (tail) u97)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) u81)
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_right profile.values 1 3 4) (fun tail => stripKnown (tail) u69)
  have u559 : truth profile.values (Atom.cut 1 1 6) = false :=
    forceHead (sat_cut_left profile.values 1 1 6) (fun tail => stripKnown (tail) u66)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (sat_pool profile.values 1 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u557) u558) u559)
  have u2082 : truth profile.values (Atom.bad 1 48 50) = false :=
    forceHead (sat_bad_pool profile.values 1 48 50) (fun tail => stripKnown (tail) u756)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    forceHead (sat_bad_pool profile.values 1 0 7) (fun tail => stripKnown (tail) u560)
  have u2081 : truth profile.values (Atom.bad 1 48 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 398) u2519) u2518) u2082) (fun tail => stripKnown (stripKnown (tail) u3171) u3172)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 702) inv1313) u1369) (fun tail => stripKnown (tail) u1371)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 61) u2081) (fun tail => tail)
  have u804 : truth profile.values (Atom.pool 1 56) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 56) u1370) (fun tail => tail)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_right profile.values 1 8 48) (fun tail => stripKnown (tail) u113)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 56) u804) u801) u802) u803

theorem step7489 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 4), false), ((Atom.value 0 35), false), ((Atom.bad 2 24 59), true), ((Atom.bad 2 24 28), true)] := by
  classical
  by_contra hfalse
  have inv69 : truth profile.values (Atom.value 1 4) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 4), false)) (List.Mem.head _) h)
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) inv36)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_own profile.values 0 35 39) (fun tail => stripKnown (tail) inv36)
  have u1501 : truth profile.values (Atom.bad 1 4 39) = false :=
    forceHead (sat_bad_own profile.values 1 4 39) (fun tail => stripKnown (tail) inv69)
  have u1502 : truth profile.values (Atom.bad 1 4 28) = false :=
    forceHead (sat_bad_own profile.values 1 4 28) (fun tail => stripKnown (tail) inv69)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 225) u1499) u1500) u1501) u1502) inv1503) inv1504

theorem step7490 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 36), false), ((Atom.value 0 3), false), ((Atom.value 2 24), false)] := by
  classical
  by_contra hfalse
  have inv101 : truth profile.values (Atom.value 1 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 36), false)) (List.Mem.head _) h)
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv153 : truth profile.values (Atom.value 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1506 : truth profile.values (Atom.bad 0 3 27) = false :=
    forceHead (sat_bad_own profile.values 0 3 27) (fun tail => stripKnown (tail) inv4)
  have u1505 : truth profile.values (Atom.bad 0 3 39) = false :=
    forceHead (sat_bad_own profile.values 0 3 39) (fun tail => stripKnown (tail) inv4)
  have u1510 : truth profile.values (Atom.bad 2 24 60) = false :=
    forceHead (sat_bad_own profile.values 2 24 60) (fun tail => stripKnown (tail) inv153)
  have u1509 : truth profile.values (Atom.bad 2 24 27) = false :=
    forceHead (sat_bad_own profile.values 2 24 27) (fun tail => stripKnown (tail) inv153)
  have u1507 : truth profile.values (Atom.bad 1 36 39) = false :=
    forceHead (sat_bad_own profile.values 1 36 39) (fun tail => stripKnown (tail) inv101)
  have u1508 : truth profile.values (Atom.bad 1 36 60) = false :=
    forceHead (sat_bad_own profile.values 1 36 60) (fun tail => stripKnown (tail) inv101)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 468) u1505) u1506) u1507) u1508) u1509) u1510

theorem step7491 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 16), false), ((Atom.value 0 35), false), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv81 : truth profile.values (Atom.value 1 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 16), false)) (List.Mem.head _) h)
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    forceHead (sat_bad_own profile.values 0 35 51) (fun tail => stripKnown (tail) inv36)
  have u1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    forceHead (sat_bad_own profile.values 0 35 47) (fun tail => stripKnown (tail) inv36)
  have u1597 : truth profile.values (Atom.bad 2 12 28) = false :=
    forceHead (sat_bad_own profile.values 2 12 28) (fun tail => stripKnown (tail) inv141)
  have u1596 : truth profile.values (Atom.bad 2 12 47) = false :=
    forceHead (sat_bad_own profile.values 2 12 47) (fun tail => stripKnown (tail) inv141)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_own profile.values 1 16 51) (fun tail => stripKnown (tail) inv81)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_own profile.values 1 16 28) (fun tail => stripKnown (tail) inv81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 153) u1446) u1445) u1594) u1595) u1596) u1597

theorem step7492 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 32), true), ((Atom.bad 0 0 19), true), ((Atom.cut 1 3 16), true), ((Atom.cut 1 8 36), true), ((Atom.cut 1 4 40), true), ((Atom.bad 2 54 62), true), ((Atom.bad 2 54 55), true), ((Atom.bad 0 19 63), true), ((Atom.value 0 1), true), ((Atom.cut 0 4 40), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv97 : truth profile.values (Atom.value 1 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 32), true)) (List.Mem.head _) h)
  have inv2865 : truth profile.values (Atom.bad 0 0 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 19), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv591 : truth profile.values (Atom.cut 1 3 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv712 : truth profile.values (Atom.cut 1 8 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv713 : truth profile.values (Atom.cut 1 4 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2342 : truth profile.values (Atom.bad 2 54 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 54 62), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv2341 : truth profile.values (Atom.bad 2 54 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 54 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv355 : truth profile.values (Atom.cut 0 4 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have u592 : truth profile.values (Atom.cut 1 2 17) = false :=
    forceHead (step7393 profile) (fun tail => tail)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_left profile.values 0 1 32) (fun tail => stripKnown (tail) inv2)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u3028 : truth profile.values (Atom.bad 0 32 33) = false :=
    forceHead (sat_bad_pool profile.values 0 32 33) (fun tail => stripKnown (tail) u310)
  have u203 : truth profile.values (Atom.cut 0 1 8) = false :=
    forceHead (sat_cut_left profile.values 0 1 8) (fun tail => stripKnown (tail) inv2)
  have u204 : truth profile.values (Atom.pool 0 9) = false :=
    forceHead (sat_pool profile.values 0 9) (fun tail => stripKnown (tail) u203)
  have u2996 : truth profile.values (Atom.bad 0 8 9) = false :=
    forceHead (sat_bad_pool profile.values 0 8 9) (fun tail => stripKnown (tail) u204)
  have u143 : truth profile.values (Atom.value 2 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 14 (by decide)) inv141) (fun tail => tail)
  have u159 : truth profile.values (Atom.value 2 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 30 (by decide)) u143) (fun tail => tail)
  have u2371 : truth profile.values (Atom.bad 2 30 62) = false :=
    forceHead (sat_bad_own profile.values 2 30 62) (fun tail => stripKnown (tail) u159)
  have u2370 : truth profile.values (Atom.bad 2 30 31) = false :=
    forceHead (sat_bad_own profile.values 2 30 31) (fun tail => stripKnown (tail) u159)
  have u173 : truth profile.values (Atom.value 2 44) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 44 (by decide)) inv141) (fun tail => tail)
  have u1593 : truth profile.values (Atom.bad 2 44 63) = false :=
    forceHead (sat_bad_own profile.values 2 44 63) (fun tail => stripKnown (tail) u173)
  have u667 : truth profile.values (Atom.cut 1 1 32) = false :=
    forceHead (sat_cut_right profile.values 1 1 32) (fun tail => stripKnown (tail) inv97)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (sat_cut_right profile.values 1 12 32) (fun tail => stripKnown (tail) inv97)
  have u668 : truth profile.values (Atom.pool 1 33) = false :=
    forceHead (sat_pool profile.values 1 33) (fun tail => stripKnown (tail) u667)
  have u2381 : truth profile.values (Atom.bad 1 1 33) = false :=
    forceHead (sat_bad_pool profile.values 1 1 33) (fun tail => stripKnown (tail) u668)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) inv712) inv713)
  have u1592 : truth profile.values (Atom.bad 1 0 44) = false :=
    forceHead (sat_bad_pool profile.values 1 0 44) (fun tail => stripKnown (tail) u714)
  have u1591 : truth profile.values (Atom.bad 1 0 19) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 558) inv1421) (fun tail => stripKnown (stripKnown (tail) u1592) u1593)
  have u594 : truth profile.values (Atom.pool 1 19) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 19) u1591) (fun tail => tail)
  have u593 : truth profile.values (Atom.cut 1 1 18) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 19) u594) inv591) u592) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 1 18) u593) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 1 18) u593) (fun tail => tail)
  have u2380 : truth profile.values (Atom.bad 1 1 31) = false :=
    forceHead (sat_bad_own profile.values 1 1 31) (fun tail => stripKnown (tail) u66)
  have u2432 : truth profile.values (Atom.bad 1 1 55) = false :=
    forceHead (sat_bad_own profile.values 1 1 55) (fun tail => stripKnown (tail) u66)
  have u2433 : truth profile.values (Atom.bad 1 1 9) = false :=
    forceHead (sat_bad_own profile.values 1 1 9) (fun tail => stripKnown (tail) u66)
  have u84 : truth profile.values (Atom.value 1 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 18 19 (by decide)) u83) (fun tail => tail)
  have u3029 : truth profile.values (Atom.bad 0 32 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 241) u3028) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2381) u2380) u2371) u2370)
  have u2997 : truth profile.values (Atom.bad 0 8 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 673) u2996) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2433) u2432) inv2342) inv2341)
  have u2675 : truth profile.values (Atom.bad 1 19 63) = false :=
    forceHead (sat_bad_own profile.values 1 19 63) (fun tail => stripKnown (tail) u84)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 62) u3029) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 8 62) u2997) (fun tail => tail)
  have u2866 : truth profile.values (Atom.bad 0 0 44) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 643) inv2865) (fun tail => stripKnown (stripKnown (tail) u2675) u1593)
  have u353 : truth profile.values (Atom.cut 0 12 32) = false :=
    forceHead (sat_cut_right profile.values 0 12 32) (fun tail => stripKnown (tail) u33)
  have u354 : truth profile.values (Atom.cut 0 8 36) = false :=
    forceHead (sat_cut_left profile.values 0 8 36) (fun tail => stripKnown (tail) u9)
  have u356 : truth profile.values (Atom.pool 0 44) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 44) u2866) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 44) u356) u353) u354) inv355

theorem step7493 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 3), false), ((Atom.value 1 24), false), ((Atom.value 0 1), true), ((Atom.value 2 24), false), ((Atom.bad 2 24 59), true), ((Atom.cut 0 4 40), true), ((Atom.pool 2 28), true), ((Atom.value 2 12), false)] := by
  classical
  by_contra hfalse
  have inv4 : truth profile.values (Atom.value 0 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 3), false)) (List.Mem.head _) h)
  have inv89 : truth profile.values (Atom.value 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv153 : truth profile.values (Atom.value 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 24), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv355 : truth profile.values (Atom.cut 0 4 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv992 : truth profile.values (Atom.pool 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv141 : truth profile.values (Atom.value 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 12), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have u592 : truth profile.values (Atom.cut 1 2 17) = false :=
    forceHead (step7393 profile) (fun tail => tail)
  have u2664 : truth profile.values (Atom.bad 1 1 3) = false :=
    forceHead (step7423 profile) (fun tail => tail)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) inv89)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) inv89)
  have u229 : truth profile.values (Atom.cut 0 1 16) = false :=
    forceHead (sat_cut_left profile.values 0 1 16) (fun tail => stripKnown (tail) inv2)
  have u230 : truth profile.values (Atom.pool 0 17) = false :=
    forceHead (sat_pool profile.values 0 17) (fun tail => stripKnown (tail) u229)
  have u3020 : truth profile.values (Atom.bad 0 16 17) = false :=
    forceHead (sat_bad_pool profile.values 0 16 17) (fun tail => stripKnown (tail) u230)
  have u193 : truth profile.values (Atom.cut 0 1 2) = false :=
    forceHead (sat_cut_left profile.values 0 1 2) (fun tail => stripKnown (tail) inv2)
  have u194 : truth profile.values (Atom.pool 0 3) = false :=
    forceHead (sat_pool profile.values 0 3) (fun tail => stripKnown (tail) u193)
  have u2662 : truth profile.values (Atom.bad 0 2 3) = false :=
    forceHead (sat_bad_pool profile.values 0 2 3) (fun tail => stripKnown (tail) u194)
  have u235 : truth profile.values (Atom.cut 0 1 18) = false :=
    forceHead (sat_cut_left profile.values 0 1 18) (fun tail => stripKnown (tail) inv2)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_pool profile.values 2 4 28) (fun tail => stripKnown (tail) inv992)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (sat_bad_pool profile.values 2 24 28) (fun tail => stripKnown (tail) inv992)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 28 (by decide)) inv141) (fun tail => tail)
  have u189 : truth profile.values (Atom.value 2 60) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 28 60 (by decide)) u157) (fun tail => tail)
  have u2067 : truth profile.values (Atom.bad 2 60 62) = false :=
    forceHead (sat_bad_own profile.values 2 60 62) (fun tail => stripKnown (tail) u189)
  have u2066 : truth profile.values (Atom.bad 2 60 61) = false :=
    forceHead (sat_bad_own profile.values 2 60 61) (fun tail => stripKnown (tail) u189)
  have u143 : truth profile.values (Atom.value 2 14) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 14 (by decide)) inv141) (fun tail => tail)
  have u175 : truth profile.values (Atom.value 2 46) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 14 46 (by decide)) u143) (fun tail => tail)
  have u2364 : truth profile.values (Atom.bad 2 46 62) = false :=
    forceHead (sat_bad_own profile.values 2 46 62) (fun tail => stripKnown (tail) u175)
  have u2363 : truth profile.values (Atom.bad 2 46 47) = false :=
    forceHead (sat_bad_own profile.values 2 46 47) (fun tail => stripKnown (tail) u175)
  have u173 : truth profile.values (Atom.value 2 44) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 12 44 (by decide)) inv141) (fun tail => tail)
  have u1593 : truth profile.values (Atom.bad 2 44 63) = false :=
    forceHead (sat_bad_own profile.values 2 44 63) (fun tail => stripKnown (tail) u173)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) inv4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) inv4) (fun tail => tail)
  have u1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    forceHead (sat_bad_own profile.values 0 19 63) (fun tail => stripKnown (tail) u20)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_own profile.values 0 35 39) (fun tail => stripKnown (tail) u36)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) u36)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 126) u1500) u1499) u1560) u1561) (fun tail => stripKnown (tail) u1563)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 4 39) u1562) (fun tail => tail)
  have u1050 : truth profile.values (Atom.pool 2 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 4 39) u1562) (fun tail => tail)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (step7318 profile) (fun tail => stripKnown (stripKnown (tail) u1050) u1046)
  have u183 : truth profile.values (Atom.value 2 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 38 54 (by decide)) u167) (fun tail => tail)
  have u2341 : truth profile.values (Atom.bad 2 54 55) = false :=
    forceHead (sat_bad_own profile.values 2 54 55) (fun tail => stripKnown (tail) u183)
  have u2342 : truth profile.values (Atom.bad 2 54 62) = false :=
    forceHead (sat_bad_own profile.values 2 54 62) (fun tail => stripKnown (tail) u183)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (step7489 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u36) inv1503) u1504)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_left profile.values 1 4 40) (fun tail => stripKnown (tail) u69)
  have u101 : truth profile.values (Atom.value 1 36) = false :=
    forceHead (step7490 profile) (fun tail => stripKnown (stripKnown (tail) inv4) inv153)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_right profile.values 1 8 36) (fun tail => stripKnown (tail) u101)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step7491 profile) (fun tail => stripKnown (stripKnown (tail) u36) inv141)
  have u587 : truth profile.values (Atom.cut 1 1 16) = false :=
    forceHead (sat_cut_right profile.values 1 1 16) (fun tail => stripKnown (tail) u81)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_right profile.values 1 3 16) (fun tail => stripKnown (tail) u81)
  have u588 : truth profile.values (Atom.pool 1 17) = false :=
    forceHead (sat_pool profile.values 1 17) (fun tail => stripKnown (tail) u587)
  have u2393 : truth profile.values (Atom.bad 1 1 17) = false :=
    forceHead (sat_bad_pool profile.values 1 1 17) (fun tail => stripKnown (tail) u588)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 36 (by decide)) (fun tail => stripKnown (tail) u101)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (sat_cut_right profile.values 1 12 32) (fun tail => stripKnown (tail) u97)
  have u2865 : truth profile.values (Atom.bad 0 0 19) = true :=
    forceHead (stripKnown (step7492 profile) u97) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u591) u712) u713) u2342) u2341) u1421) inv2) inv355) inv141)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u236 : truth profile.values (Atom.pool 0 19) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 19) u2865) (fun tail => tail)
  have u1592 : truth profile.values (Atom.bad 1 0 44) = false :=
    forceHead (sat_bad_pool profile.values 1 0 44) (fun tail => stripKnown (tail) u714)
  have u1591 : truth profile.values (Atom.bad 1 0 19) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 558) u1421) (fun tail => stripKnown (stripKnown (tail) u1592) u1593)
  have u594 : truth profile.values (Atom.pool 1 19) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 19) u1591) (fun tail => tail)
  have u593 : truth profile.values (Atom.cut 1 1 18) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 19) u594) u591) u592) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 1 18) u593) (fun tail => tail)
  have u2392 : truth profile.values (Atom.bad 1 1 47) = false :=
    forceHead (sat_bad_own profile.values 1 1 47) (fun tail => stripKnown (tail) u66)
  have u2665 : truth profile.values (Atom.bad 1 1 61) = false :=
    forceHead (sat_bad_own profile.values 1 1 61) (fun tail => stripKnown (tail) u66)
  have u3021 : truth profile.values (Atom.bad 0 16 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 565) u3020) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2393) u2392) u2364) u2363)
  have u2663 : truth profile.values (Atom.bad 0 2 62) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 721) u2662) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2664) u2665) u2067) u2066)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 16 62) u3021) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 62) u2663) (fun tail => tail)
  have u233 : truth profile.values (Atom.cut 0 3 16) = false :=
    forceHead (sat_cut_right profile.values 0 3 16) (fun tail => stripKnown (tail) u17)
  have u234 : truth profile.values (Atom.cut 0 2 17) = false :=
    forceHead (sat_cut_left profile.values 0 2 17) (fun tail => stripKnown (tail) u3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 19) u236) u233) u234) u235

end BinaryPMMS
