import PMMS.Allocation
import PMMS.Proof01
import PMMS.Proof03
import PMMS.Proof05
import PMMS.Proof06
import PMMS.Proof07
import PMMS.Proof12
import PMMS.Proof13
import PMMS.Proof14
import PMMS.Proof15
import PMMS.Proof16
import PMMS.Proof17
import PMMS.Proof18
import PMMS.Proof19
import PMMS.Proof20
import PMMS.Proof21
import PMMS.Proof22
import PMMS.Proof23
import PMMS.Proof24
import PMMS.Proof25
import PMMS.Proof26
import PMMS.Proof27

namespace BinaryPMMS

theorem step8581 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 8 56), false)] := by
  classical
  by_contra hfalse
  have inv2783 : truth profile.values (Atom.bad 0 8 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 56), false)) (List.Mem.head _) h)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (step8473 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 8 56) inv2783) u446

theorem step8584 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 32 56), false)] := by
  classical
  by_contra hfalse
  have inv2815 : truth profile.values (Atom.bad 0 32 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 32 56), false)) (List.Mem.head _) h)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (step8473 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 32 56) inv2815) u446

theorem step8585 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 56), false)] := by
  classical
  by_contra hfalse
  have inv2819 : truth profile.values (Atom.bad 0 0 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 56), false)) (List.Mem.head _) h)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (step8473 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 56) inv2819) u446

theorem step8588 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 17), false)] := by
  classical
  by_contra hfalse
  have inv3026 : truth profile.values (Atom.bad 0 0 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 17), false)) (List.Mem.head _) h)
  have u230 : truth profile.values (Atom.pool 0 17) = false :=
    forceHead (step8488 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 17) inv3026) u230

theorem step8594 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 16 19), false)] := by
  classical
  by_contra hfalse
  have inv2859 : truth profile.values (Atom.bad 0 16 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 19), false)) (List.Mem.head _) h)
  have u236 : truth profile.values (Atom.pool 0 19) = false :=
    forceHead (step8489 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 16 19) inv2859) u236

theorem step8595 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 19), false)] := by
  classical
  by_contra hfalse
  have inv2865 : truth profile.values (Atom.bad 0 0 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 19), false)) (List.Mem.head _) h)
  have u236 : truth profile.values (Atom.pool 0 19) = false :=
    forceHead (step8489 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 19) inv2865) u236

theorem step8598 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 20), false)] := by
  classical
  by_contra hfalse
  have inv2852 : truth profile.values (Atom.bad 0 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 20), false)) (List.Mem.head _) h)
  have u238 : truth profile.values (Atom.pool 0 20) = false :=
    forceHead (step8490 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 20) inv2852) u238

theorem step8603 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 4 22), false)] := by
  classical
  by_contra hfalse
  have inv2906 : truth profile.values (Atom.bad 0 4 22) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 4 22), false)) (List.Mem.head _) h)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (step8491 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 4 22) inv2906) u246

theorem step8605 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 22), false)] := by
  classical
  by_contra hfalse
  have inv3013 : truth profile.values (Atom.bad 0 0 22) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 22), false)) (List.Mem.head _) h)
  have u246 : truth profile.values (Atom.pool 0 22) = false :=
    forceHead (step8491 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 22) inv3013) u246

theorem step8613 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 26 27), false)] := by
  classical
  by_contra hfalse
  have inv2566 : truth profile.values (Atom.bad 0 26 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 26 27), false)) (List.Mem.head _) h)
  have u272 : truth profile.values (Atom.pool 0 27) = false :=
    forceHead (step8492 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 26 27) inv2566) u272

theorem step8615 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 18 27), false)] := by
  classical
  by_contra hfalse
  have inv2602 : truth profile.values (Atom.bad 0 18 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 18 27), false)) (List.Mem.head _) h)
  have u272 : truth profile.values (Atom.pool 0 27) = false :=
    forceHead (step8492 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 18 27) inv2602) u272

theorem step8616 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 2 27), false)] := by
  classical
  by_contra hfalse
  have inv2614 : truth profile.values (Atom.bad 0 2 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 27), false)) (List.Mem.head _) h)
  have u272 : truth profile.values (Atom.pool 0 27) = false :=
    forceHead (step8492 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 2 27) inv2614) u272

theorem step8619 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 16 27), false)] := by
  classical
  by_contra hfalse
  have inv2842 : truth profile.values (Atom.bad 0 16 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 27), false)) (List.Mem.head _) h)
  have u272 : truth profile.values (Atom.pool 0 27) = false :=
    forceHead (step8492 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 16 27) inv2842) u272

theorem step8620 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 27), false)] := by
  classical
  by_contra hfalse
  have inv2847 : truth profile.values (Atom.bad 0 0 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 27), false)) (List.Mem.head _) h)
  have u272 : truth profile.values (Atom.pool 0 27) = false :=
    forceHead (step8492 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 27) inv2847) u272

theorem step8623 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 48), false)] := by
  classical
  by_contra hfalse
  have inv2802 : truth profile.values (Atom.bad 0 0 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 48), false)) (List.Mem.head _) h)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (step8493 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 48) inv2802) u390

theorem step8624 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 28), true), ((Atom.value 2 1), false), ((Atom.bad 1 0 49), true)] := by
  classical
  by_contra hfalse
  have inv29 : truth profile.values (Atom.value 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), true)) (List.Mem.head _) h)
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2343 : truth profile.values (Atom.bad 1 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (step8402 profile) (fun tail => tail)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (step8432 profile) (fun tail => tail)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (step8350 profile) (fun tail => tail)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8395 profile) (fun tail => tail)
  have u2973 : truth profile.values (Atom.bad 0 0 42) = false :=
    forceHead (step8487 profile) (fun tail => tail)
  have u2961 : truth profile.values (Atom.bad 0 0 50) = false :=
    forceHead (step8507 profile) (fun tail => tail)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (step8232 profile) (fun tail => tail)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (step8411 profile) (fun tail => tail)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (step8382 profile) (fun tail => tail)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (step8324 profile) (fun tail => tail)
  have u146 : truth profile.values (Atom.value 2 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 17 (by decide)) inv130) (fun tail => tail)
  have u178 : truth profile.values (Atom.value 2 49) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 17 49 (by decide)) u146) (fun tail => tail)
  have u3046 : truth profile.values (Atom.bad 2 49 63) = false :=
    forceHead (sat_bad_own profile.values 2 49 63) (fun tail => stripKnown (tail) u178)
  have u134 : truth profile.values (Atom.value 2 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 5 (by decide)) inv130) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 21 (by decide)) u134) (fun tail => tail)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 5 13 (by decide)) u134) (fun tail => tail)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (step7770 profile) (fun tail => stripKnown (stripKnown (tail) u2973) inv130)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_right profile.values 1 12 34) (fun tail => stripKnown (tail) u99)
  have u3110 : truth profile.values (Atom.bad 2 17 29) = false :=
    forceHead (sat_bad_own profile.values 2 17 29) (fun tail => stripKnown (tail) u146)
  have u3109 : truth profile.values (Atom.bad 2 17 51) = false :=
    forceHead (sat_bad_own profile.values 2 17 51) (fun tail => stripKnown (tail) u146)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) inv29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) inv29)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) inv29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_right profile.values 0 1 12) (fun tail => stripKnown (tail) u13)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u242 : truth profile.values (Atom.pool 0 21) = false :=
    forceHead (stripKnown (step7378 profile) u21) (fun tail => tail)
  have u214 : truth profile.values (Atom.cut 0 4 9) = false :=
    forceHead (sat_cut_left profile.values 0 4 9) (fun tail => stripKnown (tail) u5)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2972 : truth profile.values (Atom.bad 0 0 21) = false :=
    forceHead (sat_bad_pool profile.values 0 0 21) (fun tail => stripKnown (tail) u242)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) u214) u215)
  have u2883 : truth profile.values (Atom.bad 0 12 29) = false :=
    forceHead (sat_bad_pool profile.values 0 12 29) (fun tail => stripKnown (tail) u284)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 455) u2973) u2972) (fun tail => stripKnown (tail) u3143)
  have u2960 : truth profile.values (Atom.bad 0 0 13) = false :=
    forceHead (sat_bad_pool profile.values 0 0 13) (fun tail => stripKnown (tail) u216)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 401) u2961) u2960) (fun tail => stripKnown (tail) u3165)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_right profile.values 1 4 42) (fun tail => stripKnown (tail) u107)
  have u115 : truth profile.values (Atom.value 1 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 50 63) u1634) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_left profile.values 1 10 36) (fun tail => stripKnown (tail) u75)
  have u578 : truth profile.values (Atom.pool 1 14) = false :=
    forceHead (stripKnown (step7549 profile) u75) (fun tail => tail)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_right profile.values 1 6 40) (fun tail => stripKnown (tail) u105)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (stripKnown (step7526 profile) u115) (fun tail => tail)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_left profile.values 1 8 38) (fun tail => stripKnown (tail) u73)
  have u2344 : truth profile.values (Atom.bad 1 0 14) = false :=
    forceHead (sat_bad_pool profile.values 1 0 14) (fun tail => stripKnown (tail) u578)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (stripKnown (step7795 profile) u727) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u728) u724) u723) u726) u725)
  have u2022 : truth profile.values (Atom.bad 1 34 51) = false :=
    forceHead (sat_bad_pool profile.values 1 34 51) (fun tail => stripKnown (tail) u764)
  have u2384 : truth profile.values (Atom.bad 0 14 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 650) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2344) inv2343) u3046)
  have u2023 : truth profile.values (Atom.bad 1 34 46) = false :=
    forceHead (sat_bad_pool profile.values 1 34 46) (fun tail => stripKnown (tail) u730)
  have u2884 : truth profile.values (Atom.bad 0 12 46) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 410) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2883) u2023) u2022) u3110) u3109)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 14 63) u2384) (fun tail => tail)
  have u372 : truth profile.values (Atom.pool 0 46) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 12 46) u2884) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 14 (by decide)) (fun tail => stripKnown (tail) u15)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_left profile.values 0 14 32) (fun tail => stripKnown (tail) u15)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_left profile.values 0 6 40) (fun tail => stripKnown (tail) u7)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 46) u372) u365) u366) u367) u368) u369) u370) u371

theorem step8625 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 1), false), ((Atom.bad 1 0 49), true)] := by
  classical
  by_contra hfalse
  have inv130 : truth profile.values (Atom.value 2 1) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), false)) (List.Mem.head _) h)
  have inv2343 : truth profile.values (Atom.bad 1 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 49), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (step8257 profile) (fun tail => tail)
  have u2815 : truth profile.values (Atom.bad 0 32 56) = false :=
    forceHead (step8584 profile) (fun tail => tail)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (step8537 profile) (fun tail => tail)
  have u132 : truth profile.values (Atom.value 2 3) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 3 (by decide)) inv130) (fun tail => tail)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 1 33 (by decide)) inv130) (fun tail => tail)
  have u3103 : truth profile.values (Atom.bad 2 1 35) = false :=
    forceHead (sat_bad_own profile.values 2 1 35) (fun tail => stripKnown (tail) inv130)
  have u3104 : truth profile.values (Atom.bad 2 1 29) = false :=
    forceHead (sat_bad_own profile.values 2 1 29) (fun tail => stripKnown (tail) inv130)
  have u136 : truth profile.values (Atom.value 2 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 7 (by decide)) u132) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 35 (by decide)) u132) (fun tail => tail)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) u162)
  have u3226 : truth profile.values (Atom.bad 2 7 31) = false :=
    forceHead (sat_bad_own profile.values 2 7 31) (fun tail => stripKnown (tail) u136)
  have u3227 : truth profile.values (Atom.bad 2 7 39) = false :=
    forceHead (sat_bad_own profile.values 2 7 39) (fun tail => stripKnown (tail) u136)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u29 : truth profile.values (Atom.value 0 28) = true :=
    forceHead (step8624 profile) (fun tail => stripKnown (stripKnown (tail) inv130) inv2343)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) u29)
  have u2877 : truth profile.values (Atom.bad 0 28 29) = false :=
    forceHead (sat_bad_own profile.values 0 28 29) (fun tail => stripKnown (tail) u29)
  have u2878 : truth profile.values (Atom.bad 0 28 62) = false :=
    forceHead (sat_bad_own profile.values 0 28 62) (fun tail => stripKnown (tail) u29)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) u2668) (fun tail => stripKnown (stripKnown (tail) u1606) u3182)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 248) u2878) u2877) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2058) u3104) u3103)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 34 62) u2059) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u1319 : truth profile.values (Atom.bad 1 24 31) = false :=
    forceHead (sat_bad_own profile.values 1 24 31) (fun tail => stripKnown (tail) u89)
  have u1320 : truth profile.values (Atom.bad 1 24 56) = false :=
    forceHead (sat_bad_own profile.values 1 24 56) (fun tail => stripKnown (tail) u89)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u2814 : truth profile.values (Atom.bad 0 32 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 134) u2815) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1320) u1319) u3227) u3226)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 608) u3031) (fun tail => stripKnown (stripKnown (tail) u1822) u3036)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 39) u2814) (fun tail => tail)
  have u310 : truth profile.values (Atom.pool 0 33) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 33) u3030) (fun tail => tail)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_right profile.values 0 1 32) (fun tail => stripKnown (tail) u33)
  exact stripKnown (stripKnown (sat_pool profile.values 0 33) u310) u309

theorem step8626 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 3), false), ((Atom.bad 0 28 63), true), ((Atom.bad 2 0 38), true), ((Atom.bad 2 0 25), true)] := by
  classical
  by_contra hfalse
  have inv132 : truth profile.values (Atom.value 2 3) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 3), false)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u2751 : truth profile.values (Atom.bad 0 4 28) = false :=
    forceHead (step8457 profile) (fun tail => tail)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (step8585 profile) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (step8364 profile) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 7 (by decide)) inv132) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 3 35 (by decide)) inv132) (fun tail => tail)
  have u3225 : truth profile.values (Atom.bad 2 7 63) = false :=
    forceHead (sat_bad_own profile.values 2 7 63) (fun tail => stripKnown (tail) u136)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u3203 : truth profile.values (Atom.bad 2 35 39) = false :=
    forceHead (sat_bad_own profile.values 2 35 39) (fun tail => stripKnown (tail) u164)
  have u3204 : truth profile.values (Atom.bad 2 35 59) = false :=
    forceHead (sat_bad_own profile.values 2 35 59) (fun tail => stripKnown (tail) u164)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) inv2668) (fun tail => stripKnown (stripKnown (tail) u1606) u3182)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 25 (by decide)) u89) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 56 (by decide)) u89) (fun tail => tail)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    forceHead (sat_bad_own profile.values 1 56 63) (fun tail => stripKnown (tail) u121)
  have u2750 : truth profile.values (Atom.bad 0 4 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 602) u2751) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1561) u1560) u3203) u3204)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) inv1768) inv1767)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 377) u2819) (fun tail => stripKnown (stripKnown (tail) u1314) u3225)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 4 39) u2750) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u202 : truth profile.values (Atom.pool 0 7) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 7) u2818) (fun tail => tail)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) u5)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u201 : truth profile.values (Atom.cut 0 1 6) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 7) u202) u199) u200) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 1 6) u201) u7

theorem step8627 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 35), false), ((Atom.bad 0 28 63), true), ((Atom.bad 2 0 7), true), ((Atom.bad 2 0 38), true), ((Atom.bad 2 0 25), true)] := by
  classical
  by_contra hfalse
  have inv164 : truth profile.values (Atom.value 2 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 35), false)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 7), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u2817 : truth profile.values (Atom.bad 0 0 24) = false :=
    forceHead (step8568 profile) (fun tail => tail)
  have u2751 : truth profile.values (Atom.bad 0 4 28) = false :=
    forceHead (step8457 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (step8379 profile) (fun tail => tail)
  have u168 : truth profile.values (Atom.value 2 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 35 39 (by decide)) inv164) (fun tail => tail)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) inv164)
  have u3203 : truth profile.values (Atom.bad 2 35 39) = false :=
    forceHead (sat_bad_own profile.values 2 35 39) (fun tail => stripKnown (tail) inv164)
  have u3204 : truth profile.values (Atom.bad 2 35 59) = false :=
    forceHead (sat_bad_own profile.values 2 35 59) (fun tail => stripKnown (tail) inv164)
  have u3228 : truth profile.values (Atom.bad 2 39 63) = false :=
    forceHead (sat_bad_own profile.values 2 39 63) (fun tail => stripKnown (tail) u168)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) inv2668) (fun tail => stripKnown (stripKnown (tail) u1606) u3182)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 25 (by decide)) u89) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 56 (by decide)) u89) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    forceHead (sat_bad_own profile.values 1 56 63) (fun tail => stripKnown (tail) u121)
  have u2816 : truth profile.values (Atom.bad 0 0 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 620) u2817) (fun tail => stripKnown (stripKnown (tail) u1310) u3228)
  have u2750 : truth profile.values (Atom.bad 0 4 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 602) u2751) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1561) u1560) u3203) u3204)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) inv1768) inv1767)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 351) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1314) inv1315) u1316)
  have u334 : truth profile.values (Atom.pool 0 39) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 39) u2816) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 4 39) u2750) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 7 63) u1313) (fun tail => tail)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) u5)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_right profile.values 0 1 38) (fun tail => stripKnown (tail) u39)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_left profile.values 0 7 32) (fun tail => stripKnown (tail) u8)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) u7)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_right profile.values 0 3 36) (fun tail => stripKnown (tail) u37)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 39) u334) u327) u328) u329) u330) u331) u332) u333

theorem step8628 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 28), false), ((Atom.bad 0 28 63), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv634 : truth profile.values (Atom.pool 1 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 28), false)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (step8364 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (step8379 profile) (fun tail => tail)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (step8377 profile) (fun tail => tail)
  have u2555 : truth profile.values (Atom.bad 0 2 58) = false :=
    forceHead (step8514 profile) (fun tail => tail)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (step8585 profile) (fun tail => tail)
  have u2614 : truth profile.values (Atom.bad 0 2 27) = false :=
    forceHead (step8616 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u2551 : truth profile.values (Atom.bad 0 2 26) = false :=
    forceHead (step8496 profile) (fun tail => tail)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (step8152 profile) (fun tail => tail)
  have u2858 : truth profile.values (Atom.bad 0 16 28) = false :=
    forceHead (step8460 profile) (fun tail => tail)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (step8627 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2668) u1315) u1768) u1767)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    forceHead (sat_bad_pool profile.values 2 35 51) (fun tail => stripKnown (tail) u1122)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (step8626 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) u1768) u1767)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u3157 : truth profile.values (Atom.bad 2 37 39) = false :=
    forceHead (sat_bad_pool profile.values 2 37 39) (fun tail => stripKnown (tail) u1050)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_right profile.values 2 13 34) (fun tail => stripKnown (tail) u163)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_right profile.values 2 14 33) (fun tail => stripKnown (tail) u162)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u3155 : truth profile.values (Atom.bad 2 5 7) = false :=
    forceHead (sat_bad_pool profile.values 2 5 7) (fun tail => stripKnown (tail) u918)
  have u1923 : truth profile.values (Atom.bad 2 36 38) = false :=
    forceHead (sat_bad_pool profile.values 2 36 38) (fun tail => stripKnown (tail) u1042)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) inv131)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) inv130)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) inv634)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 25 (by decide)) u89) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) u89) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 56 (by decide)) u89) (fun tail => tail)
  have u2111 : truth profile.values (Atom.bad 1 24 61) = false :=
    forceHead (sat_bad_own profile.values 1 24 61) (fun tail => stripKnown (tail) u89)
  have u2112 : truth profile.values (Atom.bad 1 24 26) = false :=
    forceHead (sat_bad_own profile.values 1 24 26) (fun tail => stripKnown (tail) u89)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u2616 : truth profile.values (Atom.bad 1 25 27) = false :=
    forceHead (sat_bad_own profile.values 1 25 27) (fun tail => stripKnown (tail) u90)
  have u2617 : truth profile.values (Atom.bad 1 25 61) = false :=
    forceHead (sat_bad_own profile.values 1 25 61) (fun tail => stripKnown (tail) u90)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    forceHead (sat_bad_own profile.values 1 56 63) (fun tail => stripKnown (tail) u121)
  have u2115 : truth profile.values (Atom.bad 1 56 61) = false :=
    forceHead (sat_bad_own profile.values 1 56 61) (fun tail => stripKnown (tail) u121)
  have u2116 : truth profile.values (Atom.bad 1 56 58) = false :=
    forceHead (sat_bad_own profile.values 1 56 58) (fun tail => stripKnown (tail) u121)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) u1768) u1767)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7855 profile) u1433) u1432) (fun tail => tail)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 351) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1314) u1315) u1316)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 35 63) u1431) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 7 63) u1313) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_right profile.values 0 1 38) (fun tail => stripKnown (tail) u39)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_right profile.values 0 4 35) (fun tail => stripKnown (tail) u36)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7532 profile) u36) (fun tail => tail)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_left profile.values 0 7 32) (fun tail => stripKnown (tail) u8)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_right profile.values 0 1 6) (fun tail => stripKnown (tail) u7)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) u7)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_right profile.values 0 1 34) (fun tail => stripKnown (tail) u35)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_right profile.values 0 4 34) (fun tail => stripKnown (tail) u35)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_right profile.values 0 3 36) (fun tail => stripKnown (tail) u37)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_left profile.values 0 3 4) (fun tail => stripKnown (tail) u4)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_left profile.values 0 3 32) (fun tail => stripKnown (tail) u4)
  have u2857 : truth profile.values (Atom.bad 0 16 51) = false :=
    forceHead (sat_bad_pool profile.values 0 16 51) (fun tail => stripKnown (tail) u406)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2554 : truth profile.values (Atom.bad 0 2 7) = false :=
    forceHead (sat_bad_pool profile.values 0 2 7) (fun tail => stripKnown (tail) u202)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    forceHead (sat_bad_pool profile.values 0 0 7) (fun tail => stripKnown (tail) u202)
  have u2615 : truth profile.values (Atom.bad 0 2 38) = false :=
    forceHead (sat_bad_pool profile.values 0 2 38) (fun tail => stripKnown (tail) u326)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u2550 : truth profile.values (Atom.bad 0 2 39) = false :=
    forceHead (sat_bad_pool profile.values 0 2 39) (fun tail => stripKnown (tail) u334)
  have u2869 : truth profile.values (Atom.bad 0 0 35) = false :=
    forceHead (sat_bad_pool profile.values 0 0 35) (fun tail => stripKnown (tail) u316)
  have u3156 : truth profile.values (Atom.bad 2 5 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 371) u2555) u2554) u2116) u2115) u3155) (fun tail => tail)
  have u3225 : truth profile.values (Atom.bad 2 7 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 377) u2819) u2818) u1314) (fun tail => tail)
  have u1922 : truth profile.values (Atom.bad 2 36 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 613) u2614) u2615) u2616) u2617) u1923) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) u3009) u2411) (fun tail => tail)
  have u3158 : truth profile.values (Atom.bad 2 37 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 614) u2551) u2550) u2112) u2111) u3157) (fun tail => tail)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (step8278 profile) (fun tail => stripKnown (tail) u2869)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 61) u3156) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 7 63) u3225) (fun tail => tail)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 36 61) u1922) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 38 63) u2284) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 61) u3158) (fun tail => tail)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_right profile.values 2 11 36) (fun tail => stripKnown (tail) u165)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_right profile.values 2 9 38) (fun tail => stripKnown (tail) u167)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_right profile.values 2 10 37) (fun tail => stripKnown (tail) u166)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (step7518 profile) (fun tail => stripKnown (stripKnown (tail) inv634) u631)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (stripKnown (step7829 profile) u1097) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1094) u1089) u1102) u1103) u1101) u1090) u1093) u1095) u1091) u1099) u1098)
  have u1447 : truth profile.values (Atom.bad 1 12 47) = false :=
    forceHead (sat_bad_own profile.values 1 12 47) (fun tail => stripKnown (tail) u77)
  have u1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    forceHead (sat_bad_own profile.values 1 12 28) (fun tail => stripKnown (tail) u77)
  have u3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    forceHead (sat_bad_pool profile.values 2 35 47) (fun tail => stripKnown (tail) u1104)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 530) u2858) u2857) u1448) u1447) u3188) u3187

theorem step8629 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), false), ((Atom.bad 0 28 63), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), false)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (step8237 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (step8364 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (step8379 profile) (fun tail => tail)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (step8383 profile) (fun tail => tail)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (step8325 profile) (fun tail => tail)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (step8412 profile) (fun tail => tail)
  have u2555 : truth profile.values (Atom.bad 0 2 58) = false :=
    forceHead (step8514 profile) (fun tail => tail)
  have u2819 : truth profile.values (Atom.bad 0 0 56) = false :=
    forceHead (step8585 profile) (fun tail => tail)
  have u2614 : truth profile.values (Atom.bad 0 2 27) = false :=
    forceHead (step8616 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u2551 : truth profile.values (Atom.bad 0 2 26) = false :=
    forceHead (step8496 profile) (fun tail => tail)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (step8152 profile) (fun tail => tail)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (step8628 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (step8626 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) u1768) u1767)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (step8627 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2668) u1315) u1768) u1767)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u3157 : truth profile.values (Atom.bad 2 37 39) = false :=
    forceHead (sat_bad_pool profile.values 2 37 39) (fun tail => stripKnown (tail) u1050)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_right profile.values 2 13 34) (fun tail => stripKnown (tail) u163)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_right profile.values 2 14 33) (fun tail => stripKnown (tail) u162)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) inv2668) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (step7799 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u761) u759) u757) u758) u760)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u3155 : truth profile.values (Atom.bad 2 5 7) = false :=
    forceHead (sat_bad_pool profile.values 2 5 7) (fun tail => stripKnown (tail) u918)
  have u1923 : truth profile.values (Atom.bad 2 36 38) = false :=
    forceHead (sat_bad_pool profile.values 2 36 38) (fun tail => stripKnown (tail) u1042)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) inv131)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) inv130)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 25 (by decide)) inv89) (fun tail => tail)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 26 (by decide)) inv89) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) inv89) (fun tail => tail)
  have u121 : truth profile.values (Atom.value 1 56) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 56 (by decide)) inv89) (fun tail => tail)
  have u2111 : truth profile.values (Atom.bad 1 24 61) = false :=
    forceHead (sat_bad_own profile.values 1 24 61) (fun tail => stripKnown (tail) inv89)
  have u2112 : truth profile.values (Atom.bad 1 24 26) = false :=
    forceHead (sat_bad_own profile.values 1 24 26) (fun tail => stripKnown (tail) inv89)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u2616 : truth profile.values (Atom.bad 1 25 27) = false :=
    forceHead (sat_bad_own profile.values 1 25 27) (fun tail => stripKnown (tail) u90)
  have u2617 : truth profile.values (Atom.bad 1 25 61) = false :=
    forceHead (sat_bad_own profile.values 1 25 61) (fun tail => stripKnown (tail) u90)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    forceHead (sat_bad_own profile.values 1 56 63) (fun tail => stripKnown (tail) u121)
  have u2115 : truth profile.values (Atom.bad 1 56 61) = false :=
    forceHead (sat_bad_own profile.values 1 56 61) (fun tail => stripKnown (tail) u121)
  have u2116 : truth profile.values (Atom.bad 1 56 58) = false :=
    forceHead (sat_bad_own profile.values 1 56 58) (fun tail => stripKnown (tail) u121)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) u1768) u1767)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 111) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1676) u1677) u1678)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7855 profile) u1433) u1432) (fun tail => tail)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 351) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1314) u1315) u1316)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 63) u1675) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 35 63) u1431) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 7 63) u1313) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_right profile.values 0 1 38) (fun tail => stripKnown (tail) u39)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_right profile.values 0 9 38) (fun tail => stripKnown (tail) u39)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_right profile.values 0 4 35) (fun tail => stripKnown (tail) u36)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_right profile.values 0 12 35) (fun tail => stripKnown (tail) u36)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (stripKnown (step7532 profile) u36) (fun tail => tail)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_left profile.values 0 7 32) (fun tail => stripKnown (tail) u8)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_left profile.values 0 7 40) (fun tail => stripKnown (tail) u8)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 6 (by decide)) (fun tail => stripKnown (tail) u7)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_right profile.values 0 1 6) (fun tail => stripKnown (tail) u7)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) u7)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) u7)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) u7)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_right profile.values 0 4 34) (fun tail => stripKnown (tail) u35)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_right profile.values 0 13 34) (fun tail => stripKnown (tail) u35)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_right profile.values 0 3 36) (fun tail => stripKnown (tail) u37)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_right profile.values 0 11 36) (fun tail => stripKnown (tail) u37)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_right profile.values 0 14 33) (fun tail => stripKnown (tail) u34)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_left profile.values 0 3 4) (fun tail => stripKnown (tail) u4)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  have u1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    forceHead (sat_bad_pool profile.values 0 35 51) (fun tail => stripKnown (tail) u406)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) u5)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) u33)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u2554 : truth profile.values (Atom.bad 0 2 7) = false :=
    forceHead (sat_bad_pool profile.values 0 2 7) (fun tail => stripKnown (tail) u202)
  have u2818 : truth profile.values (Atom.bad 0 0 7) = false :=
    forceHead (sat_bad_pool profile.values 0 0 7) (fun tail => stripKnown (tail) u202)
  have u2615 : truth profile.values (Atom.bad 0 2 38) = false :=
    forceHead (sat_bad_pool profile.values 0 2 38) (fun tail => stripKnown (tail) u326)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u2550 : truth profile.values (Atom.bad 0 2 39) = false :=
    forceHead (sat_bad_pool profile.values 0 2 39) (fun tail => stripKnown (tail) u334)
  have u388 : truth profile.values (Atom.pool 0 47) = false :=
    forceHead (sat_pool profile.values 0 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u373) u374) u375) u376) u377) u378) u379) u380) u381) u382) u383) u384) u385) u386) u387)
  have u3156 : truth profile.values (Atom.bad 2 5 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 371) u2555) u2554) u2116) u2115) u3155) (fun tail => tail)
  have u3225 : truth profile.values (Atom.bad 2 7 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 377) u2819) u2818) u1314) (fun tail => tail)
  have u1922 : truth profile.values (Atom.bad 2 36 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 613) u2614) u2615) u2616) u2617) u1923) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) u3009) u2411) (fun tail => tail)
  have u3158 : truth profile.values (Atom.bad 2 37 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 614) u2551) u2550) u2112) u2111) u3157) (fun tail => tail)
  have u1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    forceHead (sat_bad_pool profile.values 0 35 47) (fun tail => stripKnown (tail) u388)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 61) u3156) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 7 63) u3225) (fun tail => tail)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 36 61) u1922) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 38 63) u2284) (fun tail => tail)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 37 61) u3158) (fun tail => tail)
  have u1596 : truth profile.values (Atom.bad 2 12 47) = true :=
    forceHead (step7870 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1445) u1595) u1594) u1446)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_right profile.values 2 11 36) (fun tail => stripKnown (tail) u165)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_right profile.values 2 9 38) (fun tail => stripKnown (tail) u167)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_right profile.values 2 10 37) (fun tail => stripKnown (tail) u166)
  have u1104 : truth profile.values (Atom.pool 2 47) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 12 47) u1596) (fun tail => tail)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7829 profile) u1097) u1104) u1094) u1089) u1102) u1103) u1101) u1090) u1093) u1095) u1091) u1099) u1098

theorem step8630 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), true), ((Atom.bad 0 35 51), true), ((Atom.bad 2 33 45), true), ((Atom.cut 0 1 52), true), ((Atom.cut 0 1 46), true), ((Atom.cut 0 1 44), true), ((Atom.cut 0 5 48), true), ((Atom.cut 0 5 42), true), ((Atom.cut 0 5 40), true), ((Atom.cut 0 3 44), true), ((Atom.cut 0 7 40), true), ((Atom.bad 2 16 53), true), ((Atom.cut 0 21 32), true), ((Atom.cut 0 15 32), true), ((Atom.cut 0 13 32), true), ((Atom.cut 0 17 36), true), ((Atom.cut 0 11 36), true), ((Atom.cut 0 9 36), true), ((Atom.cut 0 13 34), true), ((Atom.cut 0 9 38), true), ((Atom.cut 0 6 41), true), ((Atom.bad 1 10 26), true), ((Atom.cut 0 4 49), true), ((Atom.cut 0 4 43), true), ((Atom.cut 0 4 41), true), ((Atom.cut 1 14 16), true), ((Atom.cut 1 8 22), true), ((Atom.cut 1 6 24), true), ((Atom.bad 1 12 28), true), ((Atom.bad 2 33 51), true), ((Atom.bad 2 16 51), true), ((Atom.bad 1 18 51), true), ((Atom.bad 2 16 26), true)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), true)) (List.Mem.head _) h)
  have inv1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 51), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv3102 : truth profile.values (Atom.bad 2 33 45) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 45), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv417 : truth profile.values (Atom.cut 0 1 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv387 : truth profile.values (Atom.cut 0 1 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv363 : truth profile.values (Atom.cut 0 1 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv415 : truth profile.values (Atom.cut 0 5 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv383 : truth profile.values (Atom.cut 0 5 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv361 : truth profile.values (Atom.cut 0 5 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv385 : truth profile.values (Atom.cut 0 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv381 : truth profile.values (Atom.cut 0 7 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 7 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1693 : truth profile.values (Atom.bad 2 16 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv411 : truth profile.values (Atom.cut 0 21 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 21 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv373 : truth profile.values (Atom.cut 0 15 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 15 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv357 : truth profile.values (Atom.cut 0 13 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv413 : truth profile.values (Atom.cut 0 17 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 17 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv377 : truth profile.values (Atom.cut 0 11 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 11 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv359 : truth profile.values (Atom.cut 0 9 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have inv375 : truth profile.values (Atom.cut 0 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) h)
  have inv379 : truth profile.values (Atom.cut 0 9 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) h)
  have inv382 : truth profile.values (Atom.cut 0 6 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) h)
  have inv1692 : truth profile.values (Atom.bad 1 10 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 10 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) h)
  have inv416 : truth profile.values (Atom.cut 0 4 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) h)
  have inv384 : truth profile.values (Atom.cut 0 4 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) h)
  have inv362 : truth profile.values (Atom.cut 0 4 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) h)
  have inv643 : truth profile.values (Atom.cut 1 14 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 14 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))) h)
  have inv646 : truth profile.values (Atom.cut 1 8 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))) h)
  have inv647 : truth profile.values (Atom.cut 1 6 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))) h)
  have inv1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 12 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))) h)
  have inv3101 : truth profile.values (Atom.bad 2 33 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))) h)
  have inv1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))) h)
  have inv2034 : truth profile.values (Atom.bad 1 18 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 18 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))) h)
  have inv1694 : truth profile.values (Atom.bad 2 16 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))) h)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (step8383 profile) (fun tail => tail)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (step8325 profile) (fun tail => tail)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (step8412 profile) (fun tail => tail)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (step8410 profile) (fun tail => tail)
  have u414 : truth profile.values (Atom.cut 0 16 37) = false :=
    forceHead (step8440 profile) (fun tail => tail)
  have u2888 : truth profile.values (Atom.bad 0 12 30) = false :=
    forceHead (step8531 profile) (fun tail => tail)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_right profile.values 0 12 35) (fun tail => stripKnown (tail) inv36)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_right profile.values 0 12 33) (fun tail => stripKnown (tail) u34)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_right profile.values 0 14 33) (fun tail => stripKnown (tail) u34)
  have u412 : truth profile.values (Atom.cut 0 20 33) = false :=
    forceHead (sat_cut_right profile.values 0 20 33) (fun tail => stripKnown (tail) u34)
  have u388 : truth profile.values (Atom.pool 0 47) = false :=
    forceHead (sat_pool profile.values 0 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv373) u374) inv375) u376) inv377) u378) inv379) u380) inv381) inv382) inv383) inv384) inv385) u386) inv387)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv357) u358) inv359) u360) inv361) inv362) inv363)
  have u418 : truth profile.values (Atom.pool 0 53) = false :=
    forceHead (sat_pool profile.values 0 53) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv411) u412) inv413) u414) inv415) inv416) inv417)
  have u1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    forceHead (sat_bad_pool profile.values 0 35 47) (fun tail => stripKnown (tail) u388)
  have u1689 : truth profile.values (Atom.bad 0 37 47) = false :=
    forceHead (sat_bad_pool profile.values 0 37 47) (fun tail => stripKnown (tail) u388)
  have u2887 : truth profile.values (Atom.bad 0 12 45) = false :=
    forceHead (sat_bad_pool profile.values 0 12 45) (fun tail => stripKnown (tail) u364)
  have u1690 : truth profile.values (Atom.bad 0 37 53) = false :=
    forceHead (sat_bad_pool profile.values 0 37 53) (fun tail => stripKnown (tail) u418)
  have u1447 : truth profile.values (Atom.bad 1 12 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7856 profile) inv1449) u1445) inv1446) inv1448) (fun tail => tail)
  have u1691 : truth profile.values (Atom.bad 1 10 47) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 192) u1689) u1690) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv1692) inv1693) inv1694)
  have u2035 : truth profile.values (Atom.bad 1 18 30) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 572) u2888) u2887) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2034) inv3102) inv3101)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 47) u1447) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 10 47) u1691) (fun tail => tail)
  have u650 : truth profile.values (Atom.pool 1 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 18 30) u2035) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u644 : truth profile.values (Atom.cut 1 12 18) = false :=
    forceHead (sat_cut_left profile.values 1 12 18) (fun tail => stripKnown (tail) u77)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_left profile.values 1 10 20) (fun tail => stripKnown (tail) u75)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_left profile.values 1 4 26) (fun tail => stripKnown (tail) u69)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7785 profile) u650) inv647) u648) inv646) u645) u644) inv643

theorem step8631 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 56), false), ((Atom.value 1 25), false), ((Atom.value 0 6), true), ((Atom.bad 0 28 63), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv121 : truth profile.values (Atom.value 1 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 56), false)) (List.Mem.head _) h)
  have inv90 : truth profile.values (Atom.value 1 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 25), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv7 : truth profile.values (Atom.value 0 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 6), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (step8149 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u200 : truth profile.values (Atom.cut 0 2 5) = false :=
    forceHead (step8364 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u2614 : truth profile.values (Atom.bad 0 2 27) = false :=
    forceHead (step8616 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (step8229 profile) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (step8237 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (step8152 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u2555 : truth profile.values (Atom.bad 0 2 58) = false :=
    forceHead (step8514 profile) (fun tail => tail)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (step8118 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (step8397 profile) (fun tail => tail)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (step8368 profile) (fun tail => tail)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (step8317 profile) (fun tail => tail)
  have u247 : truth profile.values (Atom.cut 0 7 16) = false :=
    forceHead (step8428 profile) (fun tail => tail)
  have u249 : truth profile.values (Atom.cut 0 5 18) = false :=
    forceHead (step8333 profile) (fun tail => tail)
  have u252 : truth profile.values (Atom.cut 0 2 21) = false :=
    forceHead (step8372 profile) (fun tail => tail)
  have u346 : truth profile.values (Atom.cut 0 10 33) = false :=
    forceHead (step8323 profile) (fun tail => tail)
  have u350 : truth profile.values (Atom.cut 0 2 41) = false :=
    forceHead (step8381 profile) (fun tail => tail)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (step8408 profile) (fun tail => tail)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (step8438 profile) (fun tail => tail)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (step8339 profile) (fun tail => tail)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (step8385 profile) (fun tail => tail)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (step8623 profile) (fun tail => tail)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (step8246 profile) (fun tail => tail)
  have u1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    forceHead (step8164 profile) (fun tail => tail)
  have u1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    forceHead (step8137 profile) (fun tail => tail)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (step8627 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2668) u1315) u1768) u1767)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_right profile.values 2 20 33) (fun tail => stripKnown (tail) u162)
  have u2617 : truth profile.values (Atom.bad 1 25 61) = false :=
    forceHead (sat_bad_own profile.values 1 25 61) (fun tail => stripKnown (tail) inv90)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) inv2668) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_left profile.values 1 3 36) (fun tail => stripKnown (tail) u68)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_right profile.values 1 4 35) (fun tail => stripKnown (tail) u100)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    forceHead (sat_bad_pool profile.values 1 0 39) (fun tail => stripKnown (tail) u692)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (step7799 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u761) u759) u757) u758) u760)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) inv131)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_right profile.values 1 8 35) (fun tail => stripKnown (tail) u100)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (step7793 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u707) u706) u703) u704) u705)
  have u1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    forceHead (sat_bad_pool profile.values 1 0 43) (fun tail => stripKnown (tail) u710)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8629 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7537 profile) u81) u1120) u1102) u1048) u1594) u1538) u1362) u1115) u1089) u1043) inv130) (fun tail => tail)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) inv7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u2615 : truth profile.values (Atom.bad 0 2 38) = false :=
    forceHead (sat_bad_pool profile.values 0 2 38) (fun tail => stripKnown (tail) u326)
  have u1923 : truth profile.values (Atom.bad 2 36 38) = false :=
    forceHead (sat_bad_pool profile.values 2 36 38) (fun tail => stripKnown (tail) u1042)
  have u2616 : truth profile.values (Atom.bad 1 25 27) = false :=
    forceHead (sat_bad_own profile.values 1 25 27) (fun tail => stripKnown (tail) inv90)
  have u1922 : truth profile.values (Atom.bad 2 36 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 613) u2614) u2615) u2616) u2617) u1923) (fun tail => tail)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 36 61) u1922) (fun tail => tail)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_right profile.values 2 17 36) (fun tail => stripKnown (tail) u165)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (step7831 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1129) u1128) u1130) u1127) u1133) u1131)
  have u1693 : truth profile.values (Atom.bad 2 16 53) = false :=
    forceHead (sat_bad_pool profile.values 2 16 53) (fun tail => stripKnown (tail) u1134)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) inv90)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) u1768) u1767)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u411 : truth profile.values (Atom.cut 0 21 32) = false :=
    forceHead (sat_cut_right profile.values 0 21 32) (fun tail => stripKnown (tail) u33)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) u33)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) u33)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) u33)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) u3009) u2411) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 38 63) u2284) (fun tail => tail)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 38 (by decide)) (fun tail => stripKnown (tail) u167)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u413 : truth profile.values (Atom.cut 0 17 36) = false :=
    forceHead (sat_cut_right profile.values 0 17 36) (fun tail => stripKnown (tail) u37)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_right profile.values 0 11 36) (fun tail => stripKnown (tail) u37)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_right profile.values 0 9 36) (fun tail => stripKnown (tail) u37)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_right profile.values 0 17 34) (fun tail => stripKnown (tail) u35)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_right profile.values 0 13 34) (fun tail => stripKnown (tail) u35)
  have u347 : truth profile.values (Atom.cut 0 9 34) = false :=
    forceHead (sat_cut_right profile.values 0 9 34) (fun tail => stripKnown (tail) u35)
  have u1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    forceHead (sat_cut_right profile.values 2 24 36) (fun tail => stripKnown (tail) u165)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_right profile.values 2 9 36) (fun tail => stripKnown (tail) u165)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_right profile.values 0 9 38) (fun tail => stripKnown (tail) u39)
  have u199 : truth profile.values (Atom.cut 0 3 4) = false :=
    forceHead (sat_cut_right profile.values 0 3 4) (fun tail => stripKnown (tail) u5)
  have u201 : truth profile.values (Atom.cut 0 1 6) = false :=
    forceHead (sat_cut_right profile.values 0 1 6) (fun tail => stripKnown (tail) inv7)
  have u202 : truth profile.values (Atom.pool 0 7) = false :=
    forceHead (sat_pool profile.values 0 7) (fun tail => stripKnown (stripKnown (stripKnown (tail) u199) u200) u201)
  have u2554 : truth profile.values (Atom.bad 0 2 7) = false :=
    forceHead (sat_bad_pool profile.values 0 2 7) (fun tail => stripKnown (tail) u202)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) inv7)
  have u248 : truth profile.values (Atom.cut 0 6 17) = false :=
    forceHead (sat_cut_left profile.values 0 6 17) (fun tail => stripKnown (tail) inv7)
  have u222 : truth profile.values (Atom.cut 0 6 9) = false :=
    forceHead (sat_cut_left profile.values 0 6 9) (fun tail => stripKnown (tail) inv7)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u1692 : truth profile.values (Atom.bad 1 10 26) = false :=
    forceHead (sat_bad_pool profile.values 1 10 26) (fun tail => stripKnown (tail) u622)
  have u416 : truth profile.values (Atom.cut 0 4 49) = false :=
    forceHead (sat_cut_left profile.values 0 4 49) (fun tail => stripKnown (tail) u5)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) u5)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) u5)
  have u250 : truth profile.values (Atom.cut 0 4 19) = false :=
    forceHead (sat_cut_left profile.values 0 4 19) (fun tail => stripKnown (tail) u5)
  have u224 : truth profile.values (Atom.cut 0 4 11) = false :=
    forceHead (sat_cut_left profile.values 0 4 11) (fun tail => stripKnown (tail) u5)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_right profile.values 1 14 16) (fun tail => stripKnown (tail) u81)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_right profile.values 1 6 24) (fun tail => stripKnown (tail) u89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (step8628 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    forceHead (sat_bad_pool profile.values 1 8 28) (fun tail => stripKnown (tail) u634)
  have u1484 : truth profile.values (Atom.bad 1 20 28) = false :=
    forceHead (sat_bad_pool profile.values 1 20 28) (fun tail => stripKnown (tail) u634)
  have u1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    forceHead (sat_bad_pool profile.values 1 12 28) (fun tail => stripKnown (tail) u634)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u3101 : truth profile.values (Atom.bad 2 33 51) = false :=
    forceHead (sat_bad_pool profile.values 2 33 51) (fun tail => stripKnown (tail) u1122)
  have u1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    forceHead (sat_bad_pool profile.values 2 16 51) (fun tail => stripKnown (tail) u1122)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (step8626 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) u1768) u1767)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_left profile.values 2 3 40) (fun tail => stripKnown (tail) u132)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_right profile.values 2 10 33) (fun tail => stripKnown (tail) u162)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) inv131)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) inv130)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_right profile.values 2 9 34) (fun tail => stripKnown (tail) u163)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (stripKnown (step7826 profile) u1065) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1067) u1063) u1062) u1066) u1061)
  have u1485 : truth profile.values (Atom.bad 2 8 43) = false :=
    forceHead (sat_bad_pool profile.values 2 8 43) (fun tail => stripKnown (tail) u1068)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u2034 : truth profile.values (Atom.bad 1 18 51) = false :=
    forceHead (sat_bad_pool profile.values 1 18 51) (fun tail => stripKnown (tail) u764)
  have u1576 : truth profile.values (Atom.bad 1 40 43) = false :=
    forceHead (sat_bad_pool profile.values 1 40 43) (fun tail => stripKnown (tail) u710)
  have u1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    forceHead (sat_bad_pool profile.values 1 8 43) (fun tail => stripKnown (tail) u710)
  have u3155 : truth profile.values (Atom.bad 2 5 7) = false :=
    forceHead (sat_bad_pool profile.values 2 5 7) (fun tail => stripKnown (tail) u918)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1694 : truth profile.values (Atom.bad 2 16 26) = false :=
    forceHead (sat_bad_pool profile.values 2 16 26) (fun tail => stripKnown (tail) u980)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) inv131)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) inv130)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) inv130)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = false :=
    forceHead (sat_bad_own profile.values 1 56 63) (fun tail => stripKnown (tail) inv121)
  have u2115 : truth profile.values (Atom.bad 1 56 61) = false :=
    forceHead (sat_bad_own profile.values 1 56 61) (fun tail => stripKnown (tail) inv121)
  have u2116 : truth profile.values (Atom.bad 1 56 58) = false :=
    forceHead (sat_bad_own profile.values 1 56 58) (fun tail => stripKnown (tail) inv121)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 351) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1314) u1315) u1316)
  have u3156 : truth profile.values (Atom.bad 2 5 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 371) u2555) u2554) u2116) u2115) u3155) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 7 63) u1313) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 61) u3156) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_left profile.values 0 7 40) (fun tail => stripKnown (tail) u8)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_left profile.values 0 3 12) (fun tail => stripKnown (tail) u4)
  have u251 : truth profile.values (Atom.cut 0 3 20) = false :=
    forceHead (sat_cut_left profile.values 0 3 20) (fun tail => stripKnown (tail) u4)
  have u349 : truth profile.values (Atom.cut 0 3 40) = false :=
    forceHead (sat_cut_left profile.values 0 3 40) (fun tail => stripKnown (tail) u4)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_left profile.values 0 3 48) (fun tail => stripKnown (tail) u4)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u415 : truth profile.values (Atom.cut 0 5 48) = false :=
    forceHead (sat_cut_left profile.values 0 5 48) (fun tail => stripKnown (tail) u6)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7814 profile) u965) u964) u969) u968) u963) u967) (fun tail => tail)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) u1079) u1073)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u253 : truth profile.values (Atom.cut 0 1 22) = false :=
    forceHead (sat_cut_left profile.values 0 1 22) (fun tail => stripKnown (tail) u2)
  have u351 : truth profile.values (Atom.cut 0 1 42) = false :=
    forceHead (sat_cut_left profile.values 0 1 42) (fun tail => stripKnown (tail) u2)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u417 : truth profile.values (Atom.cut 0 1 52) = false :=
    forceHead (sat_cut_left profile.values 0 1 52) (fun tail => stripKnown (tail) u2)
  have u1578 : truth profile.values (Atom.bad 2 20 23) = false :=
    forceHead (sat_bad_pool profile.values 2 20 23) (fun tail => stripKnown (tail) u970)
  have u3102 : truth profile.values (Atom.bad 2 33 45) = false :=
    forceHead (sat_bad_pool profile.values 2 33 45) (fun tail => stripKnown (tail) u1080)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) u222) u223) u224) u225) u226) u227)
  have u254 : truth profile.values (Atom.pool 0 23) = false :=
    forceHead (sat_pool profile.values 0 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u247) u248) u249) u250) u251) u252) u253)
  have u352 : truth profile.values (Atom.pool 0 43) = false :=
    forceHead (sat_pool profile.values 0 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u345) u346) u347) u348) u349) u350) u351)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (sat_pool profile.values 0 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u399) u400) u401) u402) u403) u404) u405)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u1493 : truth profile.values (Atom.bad 0 3 23) = false :=
    forceHead (sat_bad_pool profile.values 0 3 23) (fun tail => stripKnown (tail) u254)
  have u1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    forceHead (sat_bad_pool profile.values 0 35 43) (fun tail => stripKnown (tail) u352)
  have u1494 : truth profile.values (Atom.bad 0 3 43) = false :=
    forceHead (sat_bad_pool profile.values 0 3 43) (fun tail => stripKnown (tail) u352)
  have u1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    forceHead (sat_bad_pool profile.values 0 35 51) (fun tail => stripKnown (tail) u406)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (step8004 profile) (fun tail => stripKnown (stripKnown (tail) u2801) u2802)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_right profile.values 1 12 48) (fun tail => stripKnown (tail) u113)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (step8630 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1446) u3102) u417) u387) u363) u415) u383) u361) u385) u381) u1693) u411) u373) u357) u413) u377) u359) u375) u379) u382) u1692) u416) u384) u362) u643) u646) u647) u1448) u3101) u1449) u2034) u1694)
  have u1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    forceHead (sat_bad_own profile.values 0 35 55) (fun tail => stripKnown (tail) u36)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (step8068 profile) (fun tail => stripKnown (stripKnown (tail) u36) u1449)
  have u1483 : truth profile.values (Atom.bad 1 20 55) = true :=
    forceHead (stripKnown (stripKnown (step7860 profile) u1485) u1481) (fun tail => stripKnown (stripKnown (tail) u1482) u1484)
  have u1574 : truth profile.values (Atom.bad 2 20 55) = true :=
    forceHead (step7868 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1481) u1573) u1572) u1482)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 20 55) u1483) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 20 55) u1574) (fun tail => tail)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) u69)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_left profile.values 1 20 40) (fun tail => stripKnown (tail) u85)
  have u1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    forceHead (sat_cut_left profile.values 2 20 40) (fun tail => stripKnown (tail) u149)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u1202 : truth profile.values (Atom.pool 2 60) = false :=
    forceHead (step7838 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1197) u1198) u1196) u1195)
  have u1577 : truth profile.values (Atom.bad 1 40 60) = false :=
    forceHead (sat_bad_pool profile.values 1 40 60) (fun tail => stripKnown (tail) u844)
  have u1579 : truth profile.values (Atom.bad 2 20 60) = false :=
    forceHead (sat_bad_pool profile.values 2 20 60) (fun tail => stripKnown (tail) u1202)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 450) u1494) u1493) u1576) u1577) u1578) u1579

theorem step8632 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), false), ((Atom.bad 0 35 43), true), ((Atom.bad 1 24 58), true), ((Atom.bad 0 34 39), true), ((Atom.bad 0 35 39), true), ((Atom.cut 1 13 16), true), ((Atom.cut 1 8 21), true), ((Atom.cut 1 5 24), true), ((Atom.bad 1 8 28), true), ((Atom.bad 1 4 28), true), ((Atom.bad 1 20 28), true), ((Atom.bad 2 16 51), true), ((Atom.bad 2 8 43), true), ((Atom.bad 2 5 39), true), ((Atom.bad 1 4 39), true), ((Atom.bad 1 8 43), true), ((Atom.cut 2 1 28), true)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.head _) h)
  have inv1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 43), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2120 : truth profile.values (Atom.bad 1 24 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 24 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2546 : truth profile.values (Atom.bad 0 34 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 34 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv635 : truth profile.values (Atom.cut 1 13 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv638 : truth profile.values (Atom.cut 1 8 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv639 : truth profile.values (Atom.cut 1 5 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv1502 : truth profile.values (Atom.bad 1 4 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1484 : truth profile.values (Atom.bad 1 20 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 20 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1485 : truth profile.values (Atom.bad 2 8 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 8 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv1501 : truth profile.values (Atom.bad 1 4 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv999 : truth profile.values (Atom.cut 2 1 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u2547 : truth profile.values (Atom.bad 0 34 58) = false :=
    forceHead (step8513 profile) (fun tail => tail)
  have u1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    forceHead (sat_bad_own profile.values 0 35 55) (fun tail => stripKnown (tail) inv36)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    forceHead (sat_bad_own profile.values 0 35 59) (fun tail => stripKnown (tail) inv36)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (step8068 profile) (fun tail => stripKnown (stripKnown (tail) inv36) inv1449)
  have u1483 : truth profile.values (Atom.bad 1 20 55) = true :=
    forceHead (stripKnown (stripKnown (step7860 profile) inv1485) u1481) (fun tail => stripKnown (stripKnown (tail) inv1482) inv1484)
  have u1574 : truth profile.values (Atom.bad 2 20 55) = true :=
    forceHead (step7868 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1481) inv1573) inv1572) inv1482)
  have u1503 : truth profile.values (Atom.bad 2 24 59) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (step7861 profile) inv1501) inv1502) inv1499) (fun tail => stripKnown (tail) u1500)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_left profile.values 1 12 17) (fun tail => stripKnown (tail) u77)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 20 55) u1483) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 20 55) u1574) (fun tail => tail)
  have u153 : truth profile.values (Atom.value 2 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 24 59) u1503) (fun tail => tail)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_left profile.values 1 4 25) (fun tail => stripKnown (tail) u69)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_right profile.values 1 9 20) (fun tail => stripKnown (tail) u85)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_right profile.values 2 9 20) (fun tail => stripKnown (tail) u149)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_right profile.values 2 5 24) (fun tail => stripKnown (tail) u153)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (stripKnown (step7784 profile) inv639) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv635) inv638) u637) u636) u640)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) u995) inv999) u993) u997) (fun tail => tail)
  have u2119 : truth profile.values (Atom.bad 1 24 29) = false :=
    forceHead (sat_bad_pool profile.values 1 24 29) (fun tail => stripKnown (tail) u642)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (sat_bad_pool profile.values 2 5 29) (fun tail => stripKnown (tail) u1000)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 128) u2547) inv2546) inv2120) u2119) inv3153) u3154

theorem step8633 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 7), true), ((Atom.bad 1 24 58), true), ((Atom.bad 0 34 39), true), ((Atom.bad 0 35 39), true), ((Atom.bad 2 33 53), true), ((Atom.bad 2 16 53), true), ((Atom.cut 0 21 32), true), ((Atom.cut 0 19 32), true), ((Atom.cut 0 15 32), true), ((Atom.cut 0 11 32), true), ((Atom.cut 0 17 36), true), ((Atom.cut 0 11 36), true), ((Atom.cut 0 17 34), true), ((Atom.cut 0 13 34), true), ((Atom.cut 0 9 34), true), ((Atom.cut 0 9 38), true), ((Atom.cut 0 6 41), true), ((Atom.bad 1 10 26), true), ((Atom.cut 0 4 49), true), ((Atom.cut 0 4 43), true), ((Atom.cut 1 14 16), true), ((Atom.cut 1 13 16), true), ((Atom.cut 1 8 22), true), ((Atom.cut 1 8 21), true), ((Atom.cut 1 6 24), true), ((Atom.cut 1 5 24), true), ((Atom.bad 1 8 28), true), ((Atom.bad 1 4 28), true), ((Atom.bad 1 20 28), true), ((Atom.bad 1 12 28), true), ((Atom.bad 2 16 51), true), ((Atom.bad 2 33 43), true), ((Atom.bad 2 8 43), true), ((Atom.bad 2 5 39), true), ((Atom.bad 1 4 39), true), ((Atom.bad 1 10 43), true), ((Atom.bad 1 8 43), true), ((Atom.bad 2 16 26), true), ((Atom.cut 2 1 28), true)] := by
  classical
  by_contra hfalse
  have inv8 : truth profile.values (Atom.value 0 7) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 7), true)) (List.Mem.head _) h)
  have inv2120 : truth profile.values (Atom.bad 1 24 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 24 58), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2546 : truth profile.values (Atom.bad 0 34 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 34 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3090 : truth profile.values (Atom.bad 2 33 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1693 : truth profile.values (Atom.bad 2 16 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv411 : truth profile.values (Atom.cut 0 21 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 21 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv399 : truth profile.values (Atom.cut 0 19 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 19 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv373 : truth profile.values (Atom.cut 0 15 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 15 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv345 : truth profile.values (Atom.cut 0 11 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 11 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv413 : truth profile.values (Atom.cut 0 17 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 17 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv377 : truth profile.values (Atom.cut 0 11 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 11 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv401 : truth profile.values (Atom.cut 0 17 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 17 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv375 : truth profile.values (Atom.cut 0 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv347 : truth profile.values (Atom.cut 0 9 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv379 : truth profile.values (Atom.cut 0 9 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv382 : truth profile.values (Atom.cut 0 6 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv1692 : truth profile.values (Atom.bad 1 10 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 10 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have inv416 : truth profile.values (Atom.cut 0 4 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) h)
  have inv384 : truth profile.values (Atom.cut 0 4 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) h)
  have inv643 : truth profile.values (Atom.cut 1 14 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 14 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) h)
  have inv635 : truth profile.values (Atom.cut 1 13 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) h)
  have inv646 : truth profile.values (Atom.cut 1 8 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) h)
  have inv638 : truth profile.values (Atom.cut 1 8 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) h)
  have inv647 : truth profile.values (Atom.cut 1 6 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) h)
  have inv639 : truth profile.values (Atom.cut 1 5 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))) h)
  have inv1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))) h)
  have inv1502 : truth profile.values (Atom.bad 1 4 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))) h)
  have inv1484 : truth profile.values (Atom.bad 1 20 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 20 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))) h)
  have inv1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 12 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))) h)
  have inv1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))) h)
  have inv3089 : truth profile.values (Atom.bad 2 33 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))) h)
  have inv1485 : truth profile.values (Atom.bad 2 8 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 8 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))) h)
  have inv3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))) h)
  have inv1501 : truth profile.values (Atom.bad 1 4 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))) h)
  have inv1998 : truth profile.values (Atom.bad 1 10 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 10 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))) h)
  have inv1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))) h)
  have inv1694 : truth profile.values (Atom.bad 2 16 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))))) h)
  have inv999 : truth profile.values (Atom.cut 2 1 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))))) h)
  have u346 : truth profile.values (Atom.cut 0 10 33) = false :=
    forceHead (step8323 profile) (fun tail => tail)
  have u350 : truth profile.values (Atom.cut 0 2 41) = false :=
    forceHead (step8381 profile) (fun tail => tail)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (step8408 profile) (fun tail => tail)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (step8438 profile) (fun tail => tail)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (step8339 profile) (fun tail => tail)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (step8385 profile) (fun tail => tail)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (step8383 profile) (fun tail => tail)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (step8325 profile) (fun tail => tail)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (step8412 profile) (fun tail => tail)
  have u414 : truth profile.values (Atom.cut 0 16 37) = false :=
    forceHead (step8440 profile) (fun tail => tail)
  have u2912 : truth profile.values (Atom.bad 0 20 30) = false :=
    forceHead (step8532 profile) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 7 (by decide)) (fun tail => stripKnown (tail) inv8)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 7 (by decide)) (fun tail => stripKnown (tail) inv8)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_left profile.values 0 7 40) (fun tail => stripKnown (tail) inv8)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u349 : truth profile.values (Atom.cut 0 3 40) = false :=
    forceHead (sat_cut_left profile.values 0 3 40) (fun tail => stripKnown (tail) u4)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_left profile.values 0 3 48) (fun tail => stripKnown (tail) u4)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u415 : truth profile.values (Atom.cut 0 5 48) = false :=
    forceHead (sat_cut_left profile.values 0 5 48) (fun tail => stripKnown (tail) u6)
  have u351 : truth profile.values (Atom.cut 0 1 42) = false :=
    forceHead (sat_cut_left profile.values 0 1 42) (fun tail => stripKnown (tail) u2)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u417 : truth profile.values (Atom.cut 0 1 52) = false :=
    forceHead (sat_cut_left profile.values 0 1 52) (fun tail => stripKnown (tail) u2)
  have u352 : truth profile.values (Atom.pool 0 43) = false :=
    forceHead (sat_pool profile.values 0 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv345) u346) inv347) u348) u349) u350) u351)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (sat_pool profile.values 0 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv399) u400) inv401) u402) u403) u404) u405)
  have u1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    forceHead (sat_bad_pool profile.values 0 35 43) (fun tail => stripKnown (tail) u352)
  have u1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    forceHead (sat_bad_pool profile.values 0 35 51) (fun tail => stripKnown (tail) u406)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (step8632 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1482) inv2120) inv2546) inv1499) inv635) inv638) inv639) inv1573) inv1502) inv1484) inv1449) inv1485) inv3153) inv1501) inv1572) inv999)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_right profile.values 0 12 35) (fun tail => stripKnown (tail) u36)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_right profile.values 0 14 33) (fun tail => stripKnown (tail) u34)
  have u412 : truth profile.values (Atom.cut 0 20 33) = false :=
    forceHead (sat_cut_right profile.values 0 20 33) (fun tail => stripKnown (tail) u34)
  have u388 : truth profile.values (Atom.pool 0 47) = false :=
    forceHead (sat_pool profile.values 0 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv373) u374) inv375) u376) inv377) u378) inv379) u380) u381) inv382) u383) inv384) u385) u386) u387)
  have u418 : truth profile.values (Atom.pool 0 53) = false :=
    forceHead (sat_pool profile.values 0 53) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv411) u412) inv413) u414) u415) inv416) u417)
  have u1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    forceHead (sat_bad_pool profile.values 0 35 47) (fun tail => stripKnown (tail) u388)
  have u1689 : truth profile.values (Atom.bad 0 37 47) = false :=
    forceHead (sat_bad_pool profile.values 0 37 47) (fun tail => stripKnown (tail) u388)
  have u1690 : truth profile.values (Atom.bad 0 37 53) = false :=
    forceHead (sat_bad_pool profile.values 0 37 53) (fun tail => stripKnown (tail) u418)
  have u2911 : truth profile.values (Atom.bad 0 20 53) = false :=
    forceHead (sat_bad_pool profile.values 0 20 53) (fun tail => stripKnown (tail) u418)
  have u1447 : truth profile.values (Atom.bad 1 12 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7856 profile) inv1449) u1445) u1446) inv1448) (fun tail => tail)
  have u1691 : truth profile.values (Atom.bad 1 10 47) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 192) u1689) u1690) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv1692) inv1693) inv1694)
  have u1999 : truth profile.values (Atom.bad 1 10 30) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 518) u2912) u2911) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv1998) inv3090) inv3089)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 47) u1447) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 10 47) u1691) (fun tail => tail)
  have u650 : truth profile.values (Atom.pool 1 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 10 30) u1999) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u644 : truth profile.values (Atom.cut 1 12 18) = false :=
    forceHead (sat_cut_left profile.values 1 12 18) (fun tail => stripKnown (tail) u77)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_left profile.values 1 10 20) (fun tail => stripKnown (tail) u75)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_left profile.values 1 4 26) (fun tail => stripKnown (tail) u69)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7785 profile) u650) inv647) u648) inv646) u645) u644) inv643

theorem step8634 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 25), false), ((Atom.value 0 6), true), ((Atom.bad 0 28 63), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv90 : truth profile.values (Atom.value 1 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 25), false)) (List.Mem.head _) h)
  have inv7 : truth profile.values (Atom.value 0 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 6), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (step8149 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (step8242 profile) (fun tail => tail)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (step8378 profile) (fun tail => tail)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (step8229 profile) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (step8237 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (step8152 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u685 : truth profile.values (Atom.cut 1 7 32) = false :=
    forceHead (step8225 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (step8575 profile) (fun tail => tail)
  have u2614 : truth profile.values (Atom.bad 0 2 27) = false :=
    forceHead (step8616 profile) (fun tail => tail)
  have u1131 : truth profile.values (Atom.cut 2 5 48) = false :=
    forceHead (step8104 profile) (fun tail => tail)
  have u1127 : truth profile.values (Atom.cut 2 21 32) = false :=
    forceHead (step8157 profile) (fun tail => tail)
  have u1130 : truth profile.values (Atom.cut 2 16 37) = false :=
    forceHead (step8130 profile) (fun tail => tail)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (step8379 profile) (fun tail => tail)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (step8439 profile) (fun tail => tail)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (step8246 profile) (fun tail => tail)
  have u805 : truth profile.values (Atom.cut 1 25 32) = false :=
    forceHead (step8243 profile) (fun tail => tail)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (step8238 profile) (fun tail => tail)
  have u1167 : truth profile.values (Atom.cut 2 9 48) = false :=
    forceHead (step8107 profile) (fun tail => tail)
  have u1163 : truth profile.values (Atom.cut 2 25 32) = false :=
    forceHead (step8161 profile) (fun tail => tail)
  have u1166 : truth profile.values (Atom.cut 2 16 41) = false :=
    forceHead (step8134 profile) (fun tail => tail)
  have u1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    forceHead (step8162 profile) (fun tail => tail)
  have u1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    forceHead (step8108 profile) (fun tail => tail)
  have u1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    forceHead (step8135 profile) (fun tail => tail)
  have u1195 : truth profile.values (Atom.cut 2 28 32) = false :=
    forceHead (step8164 profile) (fun tail => tail)
  have u1198 : truth profile.values (Atom.cut 2 16 44) = false :=
    forceHead (step8137 profile) (fun tail => tail)
  have u2459 : truth profile.values (Atom.bad 0 6 30) = false :=
    forceHead (step8525 profile) (fun tail => tail)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (step8123 profile) (fun tail => tail)
  have u1488 : truth profile.values (Atom.bad 0 3 11) = false :=
    forceHead (step8474 profile) (fun tail => tail)
  have u440 : truth profile.values (Atom.cut 0 2 53) = false :=
    forceHead (step8387 profile) (fun tail => tail)
  have u434 : truth profile.values (Atom.cut 0 16 39) = false :=
    forceHead (step8442 profile) (fun tail => tail)
  have u432 : truth profile.values (Atom.cut 0 18 37) = false :=
    forceHead (step8341 profile) (fun tail => tail)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) inv2668) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u687 : truth profile.values (Atom.cut 1 5 34) = false :=
    forceHead (sat_cut_right profile.values 1 5 34) (fun tail => stripKnown (tail) u99)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u689 : truth profile.values (Atom.cut 1 3 36) = false :=
    forceHead (sat_cut_left profile.values 1 3 36) (fun tail => stripKnown (tail) u68)
  have u688 : truth profile.values (Atom.cut 1 4 35) = false :=
    forceHead (sat_cut_right profile.values 1 4 35) (fun tail => stripKnown (tail) u100)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 33 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u686 : truth profile.values (Atom.cut 1 6 33) = false :=
    forceHead (sat_cut_right profile.values 1 6 33) (fun tail => stripKnown (tail) u98)
  have u692 : truth profile.values (Atom.pool 1 39) = false :=
    forceHead (stripKnown (step7790 profile) u689) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u688) u685) u687) u686)
  have u1362 : truth profile.values (Atom.bad 1 0 39) = false :=
    forceHead (sat_bad_pool profile.values 1 0 39) (fun tail => stripKnown (tail) u692)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (step7799 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u761) u759) u757) u758) u760)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) inv131)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_right profile.values 1 8 35) (fun tail => stripKnown (tail) u100)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (step7793 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u707) u706) u703) u704) u705)
  have u1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    forceHead (sat_bad_pool profile.values 1 0 43) (fun tail => stripKnown (tail) u710)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8629 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7537 profile) u81) u1120) u1102) u1048) u1594) u1538) u1362) u1115) u1089) u1043) inv130) (fun tail => tail)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_left profile.values 0 6 32) (fun tail => stripKnown (tail) inv7)
  have u326 : truth profile.values (Atom.pool 0 38) = false :=
    forceHead (sat_pool profile.values 0 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u323) u324) u325)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = false :=
    forceHead (sat_bad_pool profile.values 0 0 38) (fun tail => stripKnown (tail) u326)
  have u2615 : truth profile.values (Atom.bad 0 2 38) = false :=
    forceHead (sat_bad_pool profile.values 0 2 38) (fun tail => stripKnown (tail) u326)
  have u436 : truth profile.values (Atom.cut 0 6 49) = false :=
    forceHead (sat_cut_left profile.values 0 6 49) (fun tail => stripKnown (tail) inv7)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) inv7)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_left profile.values 0 6 33) (fun tail => stripKnown (tail) inv7)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_left profile.values 1 16 40) (fun tail => stripKnown (tail) u81)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_left profile.values 1 8 48) (fun tail => stripKnown (tail) u73)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u1370 : truth profile.values (Atom.bad 1 0 56) = false :=
    forceHead (sat_bad_pool profile.values 1 0 56) (fun tail => stripKnown (tail) u804)
  have u619 : truth profile.values (Atom.cut 1 10 16) = false :=
    forceHead (sat_cut_right profile.values 1 10 16) (fun tail => stripKnown (tail) u81)
  have u620 : truth profile.values (Atom.cut 1 8 18) = false :=
    forceHead (sat_cut_left profile.values 1 8 18) (fun tail => stripKnown (tail) u73)
  have u622 : truth profile.values (Atom.pool 1 26) = false :=
    forceHead (step7782 profile) (fun tail => stripKnown (stripKnown (tail) u619) u620)
  have u1692 : truth profile.values (Atom.bad 1 10 26) = false :=
    forceHead (sat_bad_pool profile.values 1 10 26) (fun tail => stripKnown (tail) u622)
  have u438 : truth profile.values (Atom.cut 0 4 51) = false :=
    forceHead (sat_cut_left profile.values 0 4 51) (fun tail => stripKnown (tail) u5)
  have u416 : truth profile.values (Atom.cut 0 4 49) = false :=
    forceHead (sat_cut_left profile.values 0 4 49) (fun tail => stripKnown (tail) u5)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) u5)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) u5)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_left profile.values 0 4 33) (fun tail => stripKnown (tail) u5)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  have u808 : truth profile.values (Atom.cut 1 16 41) = false :=
    forceHead (sat_cut_left profile.values 1 16 41) (fun tail => stripKnown (tail) u81)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) u81)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_right profile.values 1 14 16) (fun tail => stripKnown (tail) u81)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u810 : truth profile.values (Atom.cut 1 8 49) = false :=
    forceHead (sat_cut_left profile.values 1 8 49) (fun tail => stripKnown (tail) u73)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_right profile.values 1 6 24) (fun tail => stripKnown (tail) u89)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (step8628 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    forceHead (sat_bad_pool profile.values 1 8 28) (fun tail => stripKnown (tail) u634)
  have u1502 : truth profile.values (Atom.bad 1 4 28) = false :=
    forceHead (sat_bad_pool profile.values 1 4 28) (fun tail => stripKnown (tail) u634)
  have u1484 : truth profile.values (Atom.bad 1 20 28) = false :=
    forceHead (sat_bad_pool profile.values 1 20 28) (fun tail => stripKnown (tail) u634)
  have u1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    forceHead (sat_bad_pool profile.values 1 12 28) (fun tail => stripKnown (tail) u634)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (step8627 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2668) u1315) u1768) u1767)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    forceHead (sat_bad_pool profile.values 2 16 51) (fun tail => stripKnown (tail) u1122)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (step8626 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) u1768) u1767)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_left profile.values 2 3 40) (fun tail => stripKnown (tail) u132)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_right profile.values 2 10 33) (fun tail => stripKnown (tail) u162)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) inv131)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) inv130)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_right profile.values 2 9 34) (fun tail => stripKnown (tail) u163)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (stripKnown (step7826 profile) u1065) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1067) u1063) u1062) u1066) u1061)
  have u3213 : truth profile.values (Atom.bad 2 11 43) = false :=
    forceHead (sat_bad_pool profile.values 2 11 43) (fun tail => stripKnown (tail) u1068)
  have u3089 : truth profile.values (Atom.bad 2 33 43) = false :=
    forceHead (sat_bad_pool profile.values 2 33 43) (fun tail => stripKnown (tail) u1068)
  have u1485 : truth profile.values (Atom.bad 2 8 43) = false :=
    forceHead (sat_bad_pool profile.values 2 8 43) (fun tail => stripKnown (tail) u1068)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    forceHead (sat_bad_pool profile.values 2 5 39) (fun tail => stripKnown (tail) u1050)
  have u3057 : truth profile.values (Atom.bad 2 33 39) = false :=
    forceHead (sat_bad_pool profile.values 2 33 39) (fun tail => stripKnown (tail) u1050)
  have u1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    forceHead (sat_cut_right profile.values 2 24 34) (fun tail => stripKnown (tail) u163)
  have u1164 : truth profile.values (Atom.cut 2 24 33) = false :=
    forceHead (sat_cut_right profile.values 2 24 33) (fun tail => stripKnown (tail) u162)
  have u1128 : truth profile.values (Atom.cut 2 20 33) = false :=
    forceHead (sat_cut_right profile.values 2 20 33) (fun tail => stripKnown (tail) u162)
  have u2460 : truth profile.values (Atom.bad 1 33 39) = false :=
    forceHead (sat_bad_pool profile.values 1 33 39) (fun tail => stripKnown (tail) u692)
  have u1501 : truth profile.values (Atom.bad 1 4 39) = false :=
    forceHead (sat_bad_pool profile.values 1 4 39) (fun tail => stripKnown (tail) u692)
  have u1998 : truth profile.values (Atom.bad 1 10 43) = false :=
    forceHead (sat_bad_pool profile.values 1 10 43) (fun tail => stripKnown (tail) u710)
  have u1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    forceHead (sat_bad_pool profile.values 1 8 43) (fun tail => stripKnown (tail) u710)
  have u1541 : truth profile.values (Atom.bad 1 32 43) = false :=
    forceHead (sat_bad_pool profile.values 1 32 43) (fun tail => stripKnown (tail) u710)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_left profile.values 1 3 8) (fun tail => stripKnown (tail) u68)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (step7773 profile) (fun tail => stripKnown (tail) u565)
  have u1580 : truth profile.values (Atom.bad 1 8 11) = false :=
    forceHead (sat_bad_pool profile.values 1 8 11) (fun tail => stripKnown (tail) u568)
  have u1545 : truth profile.values (Atom.bad 1 0 11) = false :=
    forceHead (sat_bad_pool profile.values 1 0 11) (fun tail => stripKnown (tail) u568)
  have u557 : truth profile.values (Atom.cut 1 3 4) = false :=
    forceHead (sat_cut_left profile.values 1 3 4) (fun tail => stripKnown (tail) u68)
  have u560 : truth profile.values (Atom.pool 1 7) = false :=
    forceHead (step7772 profile) (fun tail => stripKnown (tail) u557)
  have u1369 : truth profile.values (Atom.bad 1 0 7) = false :=
    forceHead (sat_bad_pool profile.values 1 0 7) (fun tail => stripKnown (tail) u560)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_right profile.values 1 24 34) (fun tail => stripKnown (tail) u99)
  have u806 : truth profile.values (Atom.cut 1 24 33) = false :=
    forceHead (sat_cut_right profile.values 1 24 33) (fun tail => stripKnown (tail) u98)
  have u1923 : truth profile.values (Atom.bad 2 36 38) = false :=
    forceHead (sat_bad_pool profile.values 2 36 38) (fun tail => stripKnown (tail) u1042)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1694 : truth profile.values (Atom.bad 2 16 26) = false :=
    forceHead (sat_bad_pool profile.values 2 16 26) (fun tail => stripKnown (tail) u980)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    forceHead (sat_cut_left profile.values 2 2 56) (fun tail => stripKnown (tail) inv131)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) inv131)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1687 : truth profile.values (Atom.bad 2 32 37) = false :=
    forceHead (sat_bad_pool profile.values 2 32 37) (fun tail => stripKnown (tail) u1038)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u1169 : truth profile.values (Atom.cut 2 1 56) = false :=
    forceHead (sat_cut_left profile.values 2 1 56) (fun tail => stripKnown (tail) inv130)
  have u1133 : truth profile.values (Atom.cut 2 1 52) = false :=
    forceHead (sat_cut_left profile.values 2 1 52) (fun tail => stripKnown (tail) inv130)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) inv130)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) inv90)
  have u2616 : truth profile.values (Atom.bad 1 25 27) = false :=
    forceHead (sat_bad_own profile.values 1 25 27) (fun tail => stripKnown (tail) inv90)
  have u2617 : truth profile.values (Atom.bad 1 25 61) = false :=
    forceHead (sat_bad_own profile.values 1 25 61) (fun tail => stripKnown (tail) inv90)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) u1768) u1767)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) u3009) u2411) (fun tail => tail)
  have u1922 : truth profile.values (Atom.bad 2 36 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 613) u2614) u2615) u2616) u2617) u1923) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 38 63) u2284) (fun tail => tail)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 36 61) u1922) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 36 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_right profile.values 0 1 38) (fun tail => stripKnown (tail) u39)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_right profile.values 0 9 38) (fun tail => stripKnown (tail) u39)
  have u433 : truth profile.values (Atom.cut 0 17 38) = false :=
    forceHead (sat_cut_right profile.values 0 17 38) (fun tail => stripKnown (tail) u39)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 38 (by decide)) (fun tail => stripKnown (tail) u167)
  have u1129 : truth profile.values (Atom.cut 2 17 36) = false :=
    forceHead (sat_cut_right profile.values 2 17 36) (fun tail => stripKnown (tail) u165)
  have u1196 : truth profile.values (Atom.cut 2 24 36) = false :=
    forceHead (sat_cut_right profile.values 2 24 36) (fun tail => stripKnown (tail) u165)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_right profile.values 0 5 34) (fun tail => stripKnown (tail) u35)
  have u347 : truth profile.values (Atom.cut 0 9 34) = false :=
    forceHead (sat_cut_right profile.values 0 9 34) (fun tail => stripKnown (tail) u35)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_right profile.values 0 13 34) (fun tail => stripKnown (tail) u35)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_right profile.values 0 17 34) (fun tail => stripKnown (tail) u35)
  have u429 : truth profile.values (Atom.cut 0 21 34) = false :=
    forceHead (sat_cut_right profile.values 0 21 34) (fun tail => stripKnown (tail) u35)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_right profile.values 0 1 36) (fun tail => stripKnown (tail) u37)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_right profile.values 0 3 36) (fun tail => stripKnown (tail) u37)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_right profile.values 0 11 36) (fun tail => stripKnown (tail) u37)
  have u413 : truth profile.values (Atom.cut 0 17 36) = false :=
    forceHead (sat_cut_right profile.values 0 17 36) (fun tail => stripKnown (tail) u37)
  have u431 : truth profile.values (Atom.cut 0 19 36) = false :=
    forceHead (sat_cut_right profile.values 0 19 36) (fun tail => stripKnown (tail) u37)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u1134 : truth profile.values (Atom.pool 2 53) = false :=
    forceHead (step7831 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1129) u1128) u1130) u1127) u1133) u1131)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) u33)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) u33)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) u33)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) u33)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_right profile.values 0 20 32) (fun tail => stripKnown (tail) u33)
  have u411 : truth profile.values (Atom.cut 0 21 32) = false :=
    forceHead (sat_cut_right profile.values 0 21 32) (fun tail => stripKnown (tail) u33)
  have u427 : truth profile.values (Atom.cut 0 23 32) = false :=
    forceHead (sat_cut_right profile.values 0 23 32) (fun tail => stripKnown (tail) u33)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u1693 : truth profile.values (Atom.bad 2 16 53) = false :=
    forceHead (sat_bad_pool profile.values 2 16 53) (fun tail => stripKnown (tail) u1134)
  have u3090 : truth profile.values (Atom.bad 2 33 53) = false :=
    forceHead (sat_bad_pool profile.values 2 33 53) (fun tail => stripKnown (tail) u1134)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_pool profile.values 0 35 39) (fun tail => stripKnown (tail) u334)
  have u2458 : truth profile.values (Atom.bad 0 6 39) = false :=
    forceHead (sat_bad_pool profile.values 0 6 39) (fun tail => stripKnown (tail) u334)
  have u2546 : truth profile.values (Atom.bad 0 34 39) = false :=
    forceHead (sat_bad_pool profile.values 0 34 39) (fun tail => stripKnown (tail) u334)
  have u1684 : truth profile.values (Atom.bad 0 5 37) = false :=
    forceHead (sat_bad_pool profile.values 0 5 37) (fun tail => stripKnown (tail) u322)
  have u2699 : truth profile.values (Atom.bad 0 20 52) = false :=
    forceHead (sat_bad_pool profile.values 0 20 52) (fun tail => stripKnown (tail) u410)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (step8631 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv90) inv7) inv2668) inv131) inv130)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_right profile.values 1 4 56) (fun tail => stripKnown (tail) u121)
  have u807 : truth profile.values (Atom.cut 1 17 40) = false :=
    forceHead (sat_cut_right profile.values 1 17 40) (fun tail => stripKnown (tail) u105)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_right profile.values 1 18 40) (fun tail => stripKnown (tail) u105)
  have u839 : truth profile.values (Atom.cut 1 20 40) = false :=
    forceHead (sat_cut_right profile.values 1 20 40) (fun tail => stripKnown (tail) u105)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_right profile.values 1 4 48) (fun tail => stripKnown (tail) u113)
  have u809 : truth profile.values (Atom.cut 1 9 48) = false :=
    forceHead (sat_cut_right profile.values 1 9 48) (fun tail => stripKnown (tail) u113)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_right profile.values 1 10 48) (fun tail => stripKnown (tail) u113)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_right profile.values 1 12 48) (fun tail => stripKnown (tail) u113)
  have u844 : truth profile.values (Atom.pool 1 60) = false :=
    forceHead (sat_pool profile.values 1 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u837) u838) u839) u840) u841) u842) u843)
  have u812 : truth profile.values (Atom.pool 1 57) = false :=
    forceHead (stripKnown (step7803 profile) u806) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u807) u808) u809) u810) u805)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (stripKnown (step7804 profile) u817) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u818) u814) u813) u815) u816)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u765) u766) u767)
  have u1581 : truth profile.values (Atom.bad 1 8 60) = false :=
    forceHead (sat_bad_pool profile.values 1 8 60) (fun tail => stripKnown (tail) u844)
  have u2319 : truth profile.values (Atom.bad 1 24 57) = false :=
    forceHead (sat_bad_pool profile.values 1 24 57) (fun tail => stripKnown (tail) u812)
  have u2461 : truth profile.values (Atom.bad 1 33 57) = false :=
    forceHead (sat_bad_pool profile.values 1 33 57) (fun tail => stripKnown (tail) u812)
  have u1686 : truth profile.values (Atom.bad 1 26 58) = false :=
    forceHead (sat_bad_pool profile.values 1 26 58) (fun tail => stripKnown (tail) u820)
  have u2120 : truth profile.values (Atom.bad 1 24 58) = false :=
    forceHead (sat_bad_pool profile.values 1 24 58) (fun tail => stripKnown (tail) u820)
  have u1542 : truth profile.values (Atom.bad 1 32 52) = false :=
    forceHead (sat_bad_pool profile.values 1 32 52) (fun tail => stripKnown (tail) u768)
  have u1546 : truth profile.values (Atom.bad 1 0 52) = false :=
    forceHead (sat_bad_pool profile.values 1 0 52) (fun tail => stripKnown (tail) u768)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (step8633 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2120) u2546) u1499) u3090) u1693) u411) u399) u373) u345) u413) u377) u401) u375) u347) u379) u382) u1692) u416) u384) u643) u635) u646) u638) u647) u639) u1573) u1502) u1484) u1448) u1449) u3089) u1485) u3153) u1501) u1998) u1572) u1694) u999)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u1371 : truth profile.values (Atom.bad 2 56 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 702) u1313) u1369) u1370) (fun tail => tail)
  have u185 : truth profile.values (Atom.value 2 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 56 63) u1371) (fun tail => tail)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 56 (by decide)) (fun tail => stripKnown (tail) u185)
  have u1165 : truth profile.values (Atom.cut 2 17 40) = false :=
    forceHead (sat_cut_right profile.values 2 17 40) (fun tail => stripKnown (tail) u169)
  have u1173 : truth profile.values (Atom.cut 2 18 40) = false :=
    forceHead (sat_cut_right profile.values 2 18 40) (fun tail => stripKnown (tail) u169)
  have u1197 : truth profile.values (Atom.cut 2 20 40) = false :=
    forceHead (sat_cut_right profile.values 2 20 40) (fun tail => stripKnown (tail) u169)
  have u1170 : truth profile.values (Atom.pool 2 57) = false :=
    forceHead (stripKnown (step7835 profile) u1165) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1166) u1163) u1164) u1169) u1167)
  have u1178 : truth profile.values (Atom.pool 2 58) = false :=
    forceHead (stripKnown (step7836 profile) u1173) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1172) u1174) u1177) u1175) u1171)
  have u1202 : truth profile.values (Atom.pool 2 60) = false :=
    forceHead (step7838 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1197) u1198) u1196) u1195)
  have u1892 : truth profile.values (Atom.bad 2 24 57) = false :=
    forceHead (sat_bad_pool profile.values 2 24 57) (fun tail => stripKnown (tail) u1170)
  have u3058 : truth profile.values (Atom.bad 2 33 57) = false :=
    forceHead (sat_bad_pool profile.values 2 33 57) (fun tail => stripKnown (tail) u1170)
  have u1688 : truth profile.values (Atom.bad 2 32 58) = false :=
    forceHead (sat_bad_pool profile.values 2 32 58) (fun tail => stripKnown (tail) u1178)
  have u1583 : truth profile.values (Atom.bad 2 52 60) = false :=
    forceHead (sat_bad_pool profile.values 2 52 60) (fun tail => stripKnown (tail) u1202)
  have u1893 : truth profile.values (Atom.bad 2 24 30) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 460) u2458) u2459) u2460) u2461) (fun tail => stripKnown (tail) u1892)
  have u2320 : truth profile.values (Atom.bad 1 24 30) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 596) u2459) u2458) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2319) u3057) u3058)
  have u1008 : truth profile.values (Atom.pool 2 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 24 30) u1893) (fun tail => tail)
  have u650 : truth profile.values (Atom.pool 1 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 24 30) u2320) (fun tail => tail)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = true :=
    forceHead (stripKnown (step7819 profile) u1008) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1005) u1001) u1007)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (step8008 profile) u650) (fun tail => tail)
  have u139 : truth profile.values (Atom.value 2 10) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 10 20) u1003) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 10 20) u1003) (fun tail => tail)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u1685 : truth profile.values (Atom.bad 1 26 31) = false :=
    forceHead (sat_bad_own profile.values 1 26 31) (fun tail => stripKnown (tail) u91)
  have u140 : truth profile.values (Atom.value 2 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 10 11 (by decide)) u139) (fun tail => tail)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 52 (by decide)) u149) (fun tail => tail)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 111) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1676) u1677) u1678)
  have u1683 : truth profile.values (Atom.bad 0 5 31) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 597) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1684) u1685) u1686) u1687) u1688)
  have u3211 : truth profile.values (Atom.bad 2 11 63) = false :=
    forceHead (sat_bad_own profile.values 2 11 63) (fun tail => stripKnown (tail) u140)
  have u3212 : truth profile.values (Atom.bad 2 11 31) = false :=
    forceHead (sat_bad_own profile.values 2 11 31) (fun tail => stripKnown (tail) u140)
  have u1582 : truth profile.values (Atom.bad 2 52 55) = false :=
    forceHead (sat_bad_own profile.values 2 52 55) (fun tail => stripKnown (tail) u181)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 63) u1675) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 5 31) u1683) (fun tail => tail)
  have u2694 : truth profile.values (Atom.bad 0 52 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 62) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1546) u1545) u3211)
  have u2698 : truth profile.values (Atom.bad 0 20 31) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 305) u2699) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1542) u1541) u3212) u3213)
  have u1487 : truth profile.values (Atom.bad 0 3 55) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 693) u1488) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1580) u1581) u1582) u1583)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u437 : truth profile.values (Atom.cut 0 5 50) = false :=
    forceHead (sat_cut_left profile.values 0 5 50) (fun tail => stripKnown (tail) u6)
  have u53 : truth profile.values (Atom.value 0 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 52 63) u2694) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 20 31) u2698) (fun tail => tail)
  have u442 : truth profile.values (Atom.pool 0 55) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 3 55) u1487) (fun tail => tail)
  have u428 : truth profile.values (Atom.cut 0 22 33) = false :=
    forceHead (sat_cut_right profile.values 0 22 33) (fun tail => stripKnown (tail) u34)
  have u441 : truth profile.values (Atom.cut 0 1 54) = false :=
    forceHead (sat_cut_left profile.values 0 1 54) (fun tail => stripKnown (tail) u2)
  have u49 : truth profile.values (Atom.value 0 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 48 52 (by decide)) (fun tail => stripKnown (tail) u53)
  have u439 : truth profile.values (Atom.cut 0 3 52) = false :=
    forceHead (sat_cut_right profile.values 0 3 52) (fun tail => stripKnown (tail) u53)
  have u430 : truth profile.values (Atom.cut 0 20 35) = false :=
    forceHead (sat_cut_left profile.values 0 20 35) (fun tail => stripKnown (tail) u21)
  have u435 : truth profile.values (Atom.cut 0 7 48) = false :=
    forceHead (sat_cut_right profile.values 0 7 48) (fun tail => stripKnown (tail) u49)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 55) u442) u427) u428) u429) u430) u431) u432) u433) u434) u435) u436) u437) u438) u439) u440) u441

theorem step8635 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 9 20), false), ((Atom.bad 1 0 21), true), ((Atom.bad 1 4 29), true), ((Atom.bad 1 16 29), true), ((Atom.bad 1 0 13), true), ((Atom.bad 0 34 38), true), ((Atom.bad 1 0 20), true), ((Atom.bad 1 0 28), true), ((Atom.bad 1 0 50), true), ((Atom.bad 1 16 50), true), ((Atom.bad 1 0 42), true), ((Atom.bad 1 4 38), true), ((Atom.bad 1 0 43), true)] := by
  classical
  by_contra hfalse
  have inv995 : truth profile.values (Atom.cut 2 9 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 20), false)) (List.Mem.head _) h)
  have inv2142 : truth profile.values (Atom.bad 1 0 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 21), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2175 : truth profile.values (Atom.bad 1 4 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2085 : truth profile.values (Atom.bad 1 16 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2096 : truth profile.values (Atom.bad 1 0 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv2607 : truth profile.values (Atom.bad 0 34 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 34 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1539 : truth profile.values (Atom.bad 1 0 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2097 : truth profile.values (Atom.bad 1 0 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv2086 : truth profile.values (Atom.bad 1 16 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv2143 : truth profile.values (Atom.bad 1 0 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv2176 : truth profile.values (Atom.bad 1 4 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1538 : truth profile.values (Atom.bad 1 0 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have u2511 : truth profile.values (Atom.bad 0 34 50) = false :=
    forceHead (step8502 profile) (fun tail => tail)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (step8254 profile) (fun tail => tail)
  have u472 : truth profile.values (Atom.cut 0 10 49) = false :=
    forceHead (step8327 profile) (fun tail => tail)
  have u470 : truth profile.values (Atom.cut 0 16 43) = false :=
    forceHead (step8446 profile) (fun tail => tail)
  have u464 : truth profile.values (Atom.cut 0 26 33) = false :=
    forceHead (step8310 profile) (fun tail => tail)
  have u474 : truth profile.values (Atom.cut 0 8 51) = false :=
    forceHead (step8416 profile) (fun tail => tail)
  have u466 : truth profile.values (Atom.cut 0 24 35) = false :=
    forceHead (step8356 profile) (fun tail => tail)
  have u476 : truth profile.values (Atom.cut 0 2 57) = false :=
    forceHead (step8389 profile) (fun tail => tail)
  have u468 : truth profile.values (Atom.cut 0 18 41) = false :=
    forceHead (step8343 profile) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 2 9 20) inv995) (fun tail => tail)
  have u149 : truth profile.values (Atom.value 2 20) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 9 20) inv995) (fun tail => tail)
  have u142 : truth profile.values (Atom.value 2 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 13 (by decide)) u138) (fun tail => tail)
  have u154 : truth profile.values (Atom.value 2 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 9 25 (by decide)) u138) (fun tail => tail)
  have u150 : truth profile.values (Atom.value 2 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 21 (by decide)) u149) (fun tail => tail)
  have u157 : truth profile.values (Atom.value 2 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 20 28 (by decide)) u149) (fun tail => tail)
  have u1540 : truth profile.values (Atom.bad 2 20 63) = false :=
    forceHead (sat_bad_own profile.values 2 20 63) (fun tail => stripKnown (tail) u149)
  have u3165 : truth profile.values (Atom.bad 2 13 63) = false :=
    forceHead (sat_bad_own profile.values 2 13 63) (fun tail => stripKnown (tail) u142)
  have u3169 : truth profile.values (Atom.bad 2 13 47) = false :=
    forceHead (sat_bad_own profile.values 2 13 47) (fun tail => stripKnown (tail) u142)
  have u3170 : truth profile.values (Atom.bad 2 13 29) = false :=
    forceHead (sat_bad_own profile.values 2 13 29) (fun tail => stripKnown (tail) u142)
  have u3127 : truth profile.values (Atom.bad 2 25 59) = false :=
    forceHead (sat_bad_own profile.values 2 25 59) (fun tail => stripKnown (tail) u154)
  have u3128 : truth profile.values (Atom.bad 2 25 29) = false :=
    forceHead (sat_bad_own profile.values 2 25 29) (fun tail => stripKnown (tail) u154)
  have u3143 : truth profile.values (Atom.bad 2 21 63) = false :=
    forceHead (sat_bad_own profile.values 2 21 63) (fun tail => stripKnown (tail) u150)
  have u1608 : truth profile.values (Atom.bad 2 28 63) = false :=
    forceHead (sat_bad_own profile.values 2 28 63) (fun tail => stripKnown (tail) u157)
  have u1385 : truth profile.values (Atom.bad 0 43 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 180) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv1538) inv1539) u1540)
  have u2494 : truth profile.values (Atom.bad 0 50 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 74) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2097) inv2096) u3165)
  have u2510 : truth profile.values (Atom.bad 0 34 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 155) u2511) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2086) inv2085) u3169) u3170)
  have u2606 : truth profile.values (Atom.bad 0 34 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 227) inv2607) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2176) inv2175) u3127) u3128)
  have u2474 : truth profile.values (Atom.bad 0 42 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 182) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2143) inv2142) u3143)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 234) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1606) inv1607) u1608)
  have u44 : truth profile.values (Atom.value 0 43) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 43 63) u1385) (fun tail => tail)
  have u51 : truth profile.values (Atom.value 0 50) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 50 63) u2494) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 47) u2510) (fun tail => tail)
  have u478 : truth profile.values (Atom.pool 0 59) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 34 59) u2606) (fun tail => tail)
  have u43 : truth profile.values (Atom.value 0 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 42 63) u2474) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 35 63) u1431) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 11 43 (by decide)) (fun tail => stripKnown (tail) u44)
  have u473 : truth profile.values (Atom.cut 0 9 50) = false :=
    forceHead (sat_cut_right profile.values 0 9 50) (fun tail => stripKnown (tail) u51)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 32 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u465 : truth profile.values (Atom.cut 0 25 34) = false :=
    forceHead (sat_cut_right profile.values 0 25 34) (fun tail => stripKnown (tail) u35)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 42 (by decide)) (fun tail => stripKnown (tail) u43)
  have u469 : truth profile.values (Atom.cut 0 17 42) = false :=
    forceHead (sat_cut_right profile.values 0 17 42) (fun tail => stripKnown (tail) u43)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u471 : truth profile.values (Atom.cut 0 11 48) = false :=
    forceHead (sat_cut_left profile.values 0 11 48) (fun tail => stripKnown (tail) u12)
  have u463 : truth profile.values (Atom.cut 0 27 32) = false :=
    forceHead (sat_cut_right profile.values 0 27 32) (fun tail => stripKnown (tail) u33)
  have u467 : truth profile.values (Atom.cut 0 19 40) = false :=
    forceHead (sat_cut_right profile.values 0 19 40) (fun tail => stripKnown (tail) u41)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u475 : truth profile.values (Atom.cut 0 3 56) = false :=
    forceHead (sat_cut_left profile.values 0 3 56) (fun tail => stripKnown (tail) u4)
  have u477 : truth profile.values (Atom.cut 0 1 58) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 59) u478) u463) u464) u465) u466) u467) u468) u469) u470) u471) u472) u473) u474) u475) u476) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 1 58) u477) u2

theorem step8637 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 5 29), false), ((Atom.cut 2 9 20), true), ((Atom.cut 2 1 28), true)] := by
  classical
  by_contra hfalse
  have inv3154 : truth profile.values (Atom.bad 2 5 29) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 29), false)) (List.Mem.head _) h)
  have inv995 : truth profile.values (Atom.cut 2 9 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 20), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv999 : truth profile.values (Atom.cut 2 1 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 29) inv3154) (fun tail => tail)
  have u1000 : truth profile.values (Atom.pool 2 29) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 5 29) inv3154) (fun tail => tail)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) inv995) inv999) u993) u997) u1000

theorem step8638 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 1), true), ((Atom.cut 0 13 32), true), ((Atom.cut 0 9 36), true), ((Atom.cut 0 5 40), true), ((Atom.bad 1 50 62), true), ((Atom.bad 1 50 58), true), ((Atom.bad 1 50 55), true), ((Atom.pool 1 58), false), ((Atom.bad 0 34 39), true), ((Atom.cut 2 9 20), true), ((Atom.bad 1 5 29), true), ((Atom.cut 0 6 9), true), ((Atom.cut 0 4 41), true), ((Atom.cut 0 4 11), true), ((Atom.cut 0 4 9), true), ((Atom.cut 1 16 42), true), ((Atom.cut 1 8 50), true), ((Atom.bad 2 1 51), true), ((Atom.cut 2 24 34), true), ((Atom.bad 1 5 39), true), ((Atom.bad 1 50 51), true), ((Atom.cut 1 24 34), true), ((Atom.cut 2 2 56), true), ((Atom.cut 2 1 28), true)] := by
  classical
  by_contra hfalse
  have inv2 : truth profile.values (Atom.value 0 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 1), true)) (List.Mem.head _) h)
  have inv357 : truth profile.values (Atom.cut 0 13 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv359 : truth profile.values (Atom.cut 0 9 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv361 : truth profile.values (Atom.cut 0 5 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2041 : truth profile.values (Atom.bad 1 50 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 62), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv1734 : truth profile.values (Atom.bad 1 50 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv1733 : truth profile.values (Atom.bad 1 50 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv2546 : truth profile.values (Atom.bad 0 34 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 34 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv995 : truth profile.values (Atom.cut 2 9 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv2549 : truth profile.values (Atom.bad 1 5 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 5 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv222 : truth profile.values (Atom.cut 0 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv362 : truth profile.values (Atom.cut 0 4 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv224 : truth profile.values (Atom.cut 0 4 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 11), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv214 : truth profile.values (Atom.cut 0 4 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv816 : truth profile.values (Atom.cut 1 16 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv818 : truth profile.values (Atom.cut 1 8 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv3097 : truth profile.values (Atom.bad 2 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have inv1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) h)
  have inv2548 : truth profile.values (Atom.bad 1 5 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 5 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) h)
  have inv2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) h)
  have inv814 : truth profile.values (Atom.cut 1 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) h)
  have inv1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) h)
  have inv999 : truth profile.values (Atom.cut 2 1 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) h)
  have u213 : truth profile.values (Atom.cut 0 5 8) = false :=
    forceHead (step8395 profile) (fun tail => tail)
  have u2944 : truth profile.values (Atom.bad 0 8 58) = false :=
    forceHead (step8518 profile) (fun tail => tail)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (step8122 profile) (fun tail => tail)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (step8397 profile) (fun tail => tail)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (step8368 profile) (fun tail => tail)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (step8317 profile) (fun tail => tail)
  have u2547 : truth profile.values (Atom.bad 0 34 58) = false :=
    forceHead (step8513 profile) (fun tail => tail)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (step8623 profile) (fun tail => tail)
  have u1171 : truth profile.values (Atom.cut 2 26 32) = false :=
    forceHead (step8162 profile) (fun tail => tail)
  have u1175 : truth profile.values (Atom.cut 2 10 48) = false :=
    forceHead (step8108 profile) (fun tail => tail)
  have u1174 : truth profile.values (Atom.cut 2 16 42) = false :=
    forceHead (step8135 profile) (fun tail => tail)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (step8410 profile) (fun tail => tail)
  have u2906 : truth profile.values (Atom.bad 0 4 22) = false :=
    forceHead (step8603 profile) (fun tail => tail)
  have u215 : truth profile.values (Atom.cut 0 1 12) = false :=
    forceHead (sat_cut_left profile.values 0 1 12) (fun tail => stripKnown (tail) inv2)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) inv2)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) inv2)
  have u216 : truth profile.values (Atom.pool 0 13) = false :=
    forceHead (sat_pool profile.values 0 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u213) inv214) u215)
  have u2889 : truth profile.values (Atom.bad 0 12 13) = false :=
    forceHead (sat_bad_pool profile.values 0 12 13) (fun tail => stripKnown (tail) u216)
  have u2943 : truth profile.values (Atom.bad 0 8 13) = false :=
    forceHead (sat_bad_pool profile.values 0 8 13) (fun tail => stripKnown (tail) u216)
  have u3147 : truth profile.values (Atom.bad 2 5 55) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7995 profile) u2944) u2943) inv1734) inv1733) (fun tail => tail)
  have u2890 : truth profile.values (Atom.bad 0 12 62) = true :=
    forceHead (step7990 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2889) inv2041) inv2040) inv3097)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 55) u3147) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 12 62) u2890) (fun tail => tail)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) u13)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_left profile.values 0 12 33) (fun tail => stripKnown (tail) u13)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (step7818 profile) inv995) inv999) u993) u997) (fun tail => tail)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) inv222) u223) inv224) u225) u226) u227)
  have u1753 : truth profile.values (Atom.bad 2 24 29) = false :=
    forceHead (sat_bad_pool profile.values 2 24 29) (fun tail => stripKnown (tail) u1000)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u1754 : truth profile.values (Atom.bad 2 24 58) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 226) inv2546) u2547) inv2548) inv2549) (fun tail => stripKnown (tail) u1753)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (step8004 profile) (fun tail => stripKnown (stripKnown (tail) u2801) u2802)
  have u1178 : truth profile.values (Atom.pool 2 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 24 58) u1754) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u1173 : truth profile.values (Atom.cut 2 18 40) = true :=
    forceHead (step7836 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1178) inv1172) u1174) inv1177) u1175) u1171)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_right profile.values 1 10 48) (fun tail => stripKnown (tail) u113)
  have u169 : truth profile.values (Atom.value 2 40) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 2 18 40) u1173) (fun tail => tail)
  have u815 : truth profile.values (Atom.cut 1 18 40) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7804 profile) u817) inv820) inv818) inv814) u813) (fun tail => stripKnown (tail) inv816)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv357) u358) inv359) u360) inv361) inv362) u363)
  have u170 : truth profile.values (Atom.value 2 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 40 41 (by decide)) u169) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 18 40) u815) (fun tail => tail)
  have u2905 : truth profile.values (Atom.bad 0 4 45) = false :=
    forceHead (sat_bad_pool profile.values 0 4 45) (fun tail => stripKnown (tail) u364)
  have u3119 : truth profile.values (Atom.bad 2 41 59) = false :=
    forceHead (sat_bad_own profile.values 2 41 59) (fun tail => stripKnown (tail) u170)
  have u3120 : truth profile.values (Atom.bad 2 41 45) = false :=
    forceHead (sat_bad_own profile.values 2 41 45) (fun tail => stripKnown (tail) u170)
  have u1926 : truth profile.values (Atom.bad 1 18 59) = false :=
    forceHead (sat_bad_own profile.values 1 18 59) (fun tail => stripKnown (tail) u83)
  have u1927 : truth profile.values (Atom.bad 1 18 22) = false :=
    forceHead (sat_bad_own profile.values 1 18 22) (fun tail => stripKnown (tail) u83)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 626) u2906) u2905) u1927) u1926) u3120) u3119

theorem step8639 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 34 39), true), ((Atom.cut 2 9 20), true), ((Atom.bad 1 5 29), true), ((Atom.bad 1 24 29), true), ((Atom.cut 0 6 9), true), ((Atom.cut 0 4 41), true), ((Atom.cut 0 4 11), true), ((Atom.cut 0 4 9), true), ((Atom.cut 1 16 42), true), ((Atom.cut 1 8 50), true), ((Atom.bad 2 1 51), true), ((Atom.bad 2 5 39), true), ((Atom.cut 2 24 34), true), ((Atom.bad 1 5 39), true), ((Atom.bad 1 50 51), true), ((Atom.value 1 34), true), ((Atom.cut 2 2 56), true), ((Atom.cut 2 1 28), true)] := by
  classical
  by_contra hfalse
  have inv2546 : truth profile.values (Atom.bad 0 34 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 34 39), true)) (List.Mem.head _) h)
  have inv995 : truth profile.values (Atom.cut 2 9 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 9 20), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2549 : truth profile.values (Atom.bad 1 5 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 5 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2119 : truth profile.values (Atom.bad 1 24 29) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 24 29), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv222 : truth profile.values (Atom.cut 0 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv362 : truth profile.values (Atom.cut 0 4 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv224 : truth profile.values (Atom.cut 0 4 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 11), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv214 : truth profile.values (Atom.cut 0 4 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv816 : truth profile.values (Atom.cut 1 16 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv818 : truth profile.values (Atom.cut 1 8 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv3097 : truth profile.values (Atom.bad 2 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 5 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv1172 : truth profile.values (Atom.cut 2 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv2548 : truth profile.values (Atom.bad 1 5 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 5 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) h)
  have inv1177 : truth profile.values (Atom.cut 2 2 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) h)
  have inv999 : truth profile.values (Atom.cut 2 1 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) h)
  have u2547 : truth profile.values (Atom.bad 0 34 58) = false :=
    forceHead (step8513 profile) (fun tail => tail)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (step8637 profile) (fun tail => stripKnown (stripKnown (tail) inv995) inv999)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_right profile.values 1 24 34) (fun tail => stripKnown (tail) inv99)
  have u2120 : truth profile.values (Atom.bad 1 24 58) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 128) u2547) inv2546) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2119) inv3153) u3154)
  have u820 : truth profile.values (Atom.pool 1 58) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 24 58) u2120) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7473 profile) (fun tail => stripKnown (stripKnown (tail) u820) inv99)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u1733 : truth profile.values (Atom.bad 1 50 55) = false :=
    forceHead (sat_bad_own profile.values 1 50 55) (fun tail => stripKnown (tail) u115)
  have u1734 : truth profile.values (Atom.bad 1 50 58) = false :=
    forceHead (sat_bad_own profile.values 1 50 58) (fun tail => stripKnown (tail) u115)
  have u2041 : truth profile.values (Atom.bad 1 50 62) = false :=
    forceHead (sat_bad_own profile.values 1 50 62) (fun tail => stripKnown (tail) u115)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (step7873 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u1634)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_left profile.values 0 9 36) (fun tail => stripKnown (tail) u10)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_left profile.values 0 13 32) (fun tail => stripKnown (tail) u14)
  have u2 : truth profile.values (Atom.value 0 1) = true :=
    forceHead (step8638 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u357) u359) u361) u2041) u1734) u1733) u820) inv2546) inv995) inv2549) inv222) inv362) inv224) inv214) inv816) inv818) inv3097) inv1172) inv2548) inv2040) u814) inv1177) inv999)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 1 5 (by decide)) u2) u6

theorem step8640 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 58), false), ((Atom.bad 0 0 54), true), ((Atom.cut 0 13 32), true), ((Atom.cut 0 6 9), true), ((Atom.bad 0 0 5), true), ((Atom.cut 0 4 41), true), ((Atom.cut 0 4 11), true), ((Atom.cut 1 16 42), true), ((Atom.cut 1 8 50), true), ((Atom.bad 2 33 51), true), ((Atom.bad 2 0 51), true), ((Atom.bad 1 18 51), true), ((Atom.value 1 34), true), ((Atom.cut 2 1 44), true)] := by
  classical
  by_contra hfalse
  have inv820 : truth profile.values (Atom.pool 1 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), false)) (List.Mem.head _) h)
  have inv3015 : truth profile.values (Atom.bad 0 0 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 54), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv357 : truth profile.values (Atom.cut 0 13 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv222 : truth profile.values (Atom.cut 0 6 9) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 9), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2978 : truth profile.values (Atom.bad 0 0 5) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 5), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv362 : truth profile.values (Atom.cut 0 4 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv224 : truth profile.values (Atom.cut 0 4 11) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 11), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv816 : truth profile.values (Atom.cut 1 16 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv818 : truth profile.values (Atom.cut 1 8 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv3101 : truth profile.values (Atom.bad 2 33 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv1419 : truth profile.values (Atom.bad 2 0 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv2034 : truth profile.values (Atom.bad 1 18 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 18 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv99 : truth profile.values (Atom.value 1 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    forceHead (step8199 profile) (fun tail => tail)
  have u3014 : truth profile.values (Atom.bad 0 0 9) = false :=
    forceHead (step8555 profile) (fun tail => tail)
  have u2979 : truth profile.values (Atom.bad 0 0 58) = false :=
    forceHead (step8522 profile) (fun tail => tail)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (step8150 profile) (fun tail => tail)
  have u221 : truth profile.values (Atom.cut 0 7 8) = false :=
    forceHead (step8397 profile) (fun tail => tail)
  have u226 : truth profile.values (Atom.cut 0 2 13) = false :=
    forceHead (step8368 profile) (fun tail => tail)
  have u223 : truth profile.values (Atom.cut 0 5 10) = false :=
    forceHead (step8317 profile) (fun tail => tail)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (step8410 profile) (fun tail => tail)
  have u2802 : truth profile.values (Atom.bad 0 0 48) = false :=
    forceHead (step8623 profile) (fun tail => tail)
  have u2888 : truth profile.values (Atom.bad 0 12 30) = false :=
    forceHead (step8531 profile) (fun tail => tail)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (step8244 profile) (fun tail => tail)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_right profile.values 1 24 34) (fun tail => stripKnown (tail) inv99)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (step7473 profile) (fun tail => stripKnown (stripKnown (tail) inv820) inv99)
  have u116 : truth profile.values (Atom.value 1 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 50 51 (by decide)) u115) (fun tail => tail)
  have u119 : truth profile.values (Atom.value 1 54) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 50 54 (by decide)) u115) (fun tail => tail)
  have u123 : truth profile.values (Atom.value 1 58) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 50 58 (by decide)) u115) (fun tail => tail)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u2677 : truth profile.values (Atom.bad 1 51 63) = false :=
    forceHead (sat_bad_own profile.values 1 51 63) (fun tail => stripKnown (tail) u116)
  have u1780 : truth profile.values (Atom.bad 1 54 63) = false :=
    forceHead (sat_bad_own profile.values 1 54 63) (fun tail => stripKnown (tail) u119)
  have u1680 : truth profile.values (Atom.bad 1 58 63) = false :=
    forceHead (sat_bad_own profile.values 1 58 63) (fun tail => stripKnown (tail) u123)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = true :=
    forceHead (step7873 profile) (fun tail => stripKnown (stripKnown (tail) u1636) u1634)
  have u2676 : truth profile.values (Atom.bad 0 12 63) = true :=
    forceHead (stripKnown (step7932 profile) inv1419) (fun tail => stripKnown (tail) u2677)
  have u3065 : truth profile.values (Atom.bad 2 9 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 392) inv3015) u3014) u1780) (fun tail => tail)
  have u3133 : truth profile.values (Atom.bad 2 5 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 374) u2979) inv2978) u1680) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 63) u1633) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 12 63) u2676) (fun tail => tail)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 9 63) u3065) (fun tail => tail)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 5 63) u3133) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 13 (by decide)) (fun tail => stripKnown (tail) u14)
  have u225 : truth profile.values (Atom.cut 0 3 12) = false :=
    forceHead (sat_cut_right profile.values 0 3 12) (fun tail => stripKnown (tail) u13)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_left profile.values 0 12 33) (fun tail => stripKnown (tail) u13)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_left profile.values 2 9 36) (fun tail => stripKnown (tail) u138)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_left profile.values 0 9 36) (fun tail => stripKnown (tail) u10)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (step7827 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1075) u1077) inv1079) u1073)
  have u227 : truth profile.values (Atom.cut 0 1 14) = false :=
    forceHead (sat_cut_left profile.values 0 1 14) (fun tail => stripKnown (tail) u2)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u3102 : truth profile.values (Atom.bad 2 33 45) = false :=
    forceHead (sat_bad_pool profile.values 2 33 45) (fun tail => stripKnown (tail) u1080)
  have u228 : truth profile.values (Atom.pool 0 15) = false :=
    forceHead (sat_pool profile.values 0 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u221) inv222) u223) inv224) u225) u226) u227)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv357) u358) u359) u360) u361) inv362) u363)
  have u2801 : truth profile.values (Atom.bad 0 0 15) = false :=
    forceHead (sat_bad_pool profile.values 0 0 15) (fun tail => stripKnown (tail) u228)
  have u2887 : truth profile.values (Atom.bad 0 12 45) = false :=
    forceHead (sat_bad_pool profile.values 0 12 45) (fun tail => stripKnown (tail) u364)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (step8004 profile) (fun tail => stripKnown (stripKnown (tail) u2801) u2802)
  have u2035 : truth profile.values (Atom.bad 1 18 30) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 572) u2888) u2887) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2034) u3102) inv3101)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 18 30) u2035) (fun tail => tail)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_right profile.values 1 10 48) (fun tail => stripKnown (tail) u113)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_left profile.values 1 18 40) (fun tail => stripKnown (tail) u83)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7804 profile) u817) inv820) inv818) u814) u813) u815) inv816

theorem step8641 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 3 36), false), ((Atom.bad 0 28 63), true), ((Atom.value 2 2), true), ((Atom.value 2 1), true)] := by
  classical
  by_contra hfalse
  have inv331 : truth profile.values (Atom.cut 0 3 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 36), false)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv131 : truth profile.values (Atom.value 2 2) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 2), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv130 : truth profile.values (Atom.value 2 1) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 1), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (step8144 profile) (fun tail => tail)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (step8120 profile) (fun tail => tail)
  have u949 : truth profile.values (Atom.cut 2 3 16) = false :=
    forceHead (step8115 profile) (fun tail => tail)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (step8143 profile) (fun tail => tail)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (step8146 profile) (fun tail => tail)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (step8149 profile) (fun tail => tail)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (step8128 profile) (fun tail => tail)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (step8103 profile) (fun tail => tail)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (step8155 profile) (fun tail => tail)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (step8145 profile) (fun tail => tail)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (step8119 profile) (fun tail => tail)
  have u1316 : truth profile.values (Atom.bad 2 0 56) = false :=
    forceHead (step8213 profile) (fun tail => tail)
  have u1392 : truth profile.values (Atom.bad 2 0 52) = false :=
    forceHead (step8206 profile) (fun tail => tail)
  have u861 : truth profile.values (Atom.cut 1 30 32) = false :=
    forceHead (step8248 profile) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step8629 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u868 : truth profile.values (Atom.cut 1 16 46) = false :=
    forceHead (sat_cut_left profile.values 1 16 46) (fun tail => stripKnown (tail) u81)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u872 : truth profile.values (Atom.cut 1 8 54) = false :=
    forceHead (sat_cut_left profile.values 1 8 54) (fun tail => stripKnown (tail) u73)
  have u864 : truth profile.values (Atom.cut 1 24 38) = false :=
    forceHead (sat_cut_left profile.values 1 24 38) (fun tail => stripKnown (tail) u89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (step8628 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) inv131) inv130)
  have u1484 : truth profile.values (Atom.bad 1 20 28) = false :=
    forceHead (sat_bad_pool profile.values 1 20 28) (fun tail => stripKnown (tail) u634)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) inv130)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) inv131)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) inv130)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (step7815 profile) (fun tail => stripKnown (stripKnown (tail) u975) u973)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) inv131)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (stripKnown (step7822 profile) u1041) (fun tail => stripKnown (tail) u1039)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u916 : truth profile.values (Atom.cut 2 2 5) = false :=
    forceHead (sat_cut_left profile.values 2 2 5) (fun tail => stripKnown (tail) inv131)
  have u917 : truth profile.values (Atom.cut 2 1 6) = false :=
    forceHead (sat_cut_left profile.values 2 1 6) (fun tail => stripKnown (tail) inv130)
  have u918 : truth profile.values (Atom.pool 2 7) = false :=
    forceHead (stripKnown (step7809 profile) u917) (fun tail => stripKnown (tail) u916)
  have u1315 : truth profile.values (Atom.bad 2 0 7) = false :=
    forceHead (sat_bad_pool profile.values 2 0 7) (fun tail => stripKnown (tail) u918)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (step8627 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2668) u1315) u1768) u1767)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    forceHead (sat_bad_pool profile.values 2 16 51) (fun tail => stripKnown (tail) u1122)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (step8626 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2668) u1768) u1767)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_left profile.values 2 3 40) (fun tail => stripKnown (tail) u132)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_right profile.values 2 10 33) (fun tail => stripKnown (tail) u162)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) inv131)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) inv130)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_right profile.values 2 9 34) (fun tail => stripKnown (tail) u163)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (stripKnown (step7826 profile) u1065) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1067) u1063) u1062) u1066) u1061)
  have u1485 : truth profile.values (Atom.bad 2 8 43) = false :=
    forceHead (sat_bad_pool profile.values 2 8 43) (fun tail => stripKnown (tail) u1068)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) inv131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) inv130)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_right profile.values 2 6 33) (fun tail => stripKnown (tail) u162)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_right profile.values 2 5 34) (fun tail => stripKnown (tail) u163)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (stripKnown (step7823 profile) u1047) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1044) u1045) u1043) u1049) u1048)
  have u3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    forceHead (sat_bad_pool profile.values 2 1 39) (fun tail => stripKnown (tail) u1050)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) inv131)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) inv130)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (stripKnown (step7930 profile) u1433) inv2668) (fun tail => tail)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 34 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u862 : truth profile.values (Atom.cut 1 28 34) = false :=
    forceHead (sat_cut_right profile.values 1 28 34) (fun tail => stripKnown (tail) u99)
  have u950 : truth profile.values (Atom.cut 2 2 17) = false :=
    forceHead (sat_cut_left profile.values 2 2 17) (fun tail => stripKnown (tail) inv131)
  have u951 : truth profile.values (Atom.cut 2 1 18) = false :=
    forceHead (sat_cut_left profile.values 2 1 18) (fun tail => stripKnown (tail) inv130)
  have u952 : truth profile.values (Atom.pool 2 19) = false :=
    forceHead (sat_pool profile.values 2 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u949) u950) u951)
  have u1423 : truth profile.values (Atom.bad 2 0 19) = false :=
    forceHead (sat_bad_pool profile.values 2 0 19) (fun tail => stripKnown (tail) u952)
  have u924 : truth profile.values (Atom.cut 2 2 9) = false :=
    forceHead (sat_cut_left profile.values 2 2 9) (fun tail => stripKnown (tail) inv131)
  have u925 : truth profile.values (Atom.cut 2 1 10) = false :=
    forceHead (sat_cut_left profile.values 2 1 10) (fun tail => stripKnown (tail) inv130)
  have u926 : truth profile.values (Atom.pool 2 11) = false :=
    forceHead (stripKnown (step7810 profile) u925) (fun tail => stripKnown (tail) u924)
  have u1391 : truth profile.values (Atom.bad 2 0 11) = false :=
    forceHead (sat_bad_pool profile.values 2 0 11) (fun tail => stripKnown (tail) u926)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) inv131)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (step7816 profile) (fun tail => stripKnown (stripKnown (tail) u977) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) inv130)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (stripKnown (step7821 profile) u1037) (fun tail => stripKnown (tail) u1035)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    forceHead (sat_bad_pool profile.values 2 1 25) (fun tail => stripKnown (tail) u976)
  have u4 : truth profile.values (Atom.value 0 3) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 3 36) inv331) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 0 3 36) inv331) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 7 (by decide)) u4) (fun tail => tail)
  have u12 : truth profile.values (Atom.value 0 11) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 11 (by decide)) u4) (fun tail => tail)
  have u20 : truth profile.values (Atom.value 0 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 19 (by decide)) u4) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 3 35 (by decide)) u4) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 36 37 (by decide)) u37) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 36 38 (by decide)) u37) (fun tail => tail)
  have u1313 : truth profile.values (Atom.bad 0 7 63) = false :=
    forceHead (sat_bad_own profile.values 0 7 63) (fun tail => stripKnown (tail) u8)
  have u1389 : truth profile.values (Atom.bad 0 11 63) = false :=
    forceHead (sat_bad_own profile.values 0 11 63) (fun tail => stripKnown (tail) u12)
  have u1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    forceHead (sat_bad_own profile.values 0 19 63) (fun tail => stripKnown (tail) u20)
  have u1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    forceHead (sat_bad_own profile.values 0 35 55) (fun tail => stripKnown (tail) u36)
  have u1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    forceHead (sat_bad_own profile.values 0 35 43) (fun tail => stripKnown (tail) u36)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (step8068 profile) (fun tail => stripKnown (stripKnown (tail) u36) u1449)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = false :=
    forceHead (sat_bad_own profile.values 0 37 63) (fun tail => stripKnown (tail) u38)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_own profile.values 0 38 39) (fun tail => stripKnown (tail) u39)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = false :=
    forceHead (sat_bad_own profile.values 0 38 62) (fun tail => stripKnown (tail) u39)
  have u1314 : truth profile.values (Atom.bad 1 56 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 351) u1313) (fun tail => stripKnown (stripKnown (tail) u1315) u1316)
  have u1390 : truth profile.values (Atom.bad 1 52 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 333) u1389) (fun tail => stripKnown (stripKnown (tail) u1391) u1392)
  have u1422 : truth profile.values (Atom.bad 1 44 63) = true :=
    forceHead (stripKnown (step7853 profile) u1423) (fun tail => stripKnown (tail) u1421)
  have u1483 : truth profile.values (Atom.bad 1 20 55) = true :=
    forceHead (stripKnown (stripKnown (step7860 profile) u1485) u1481) (fun tail => stripKnown (stripKnown (tail) u1482) u1484)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u870 : truth profile.values (Atom.cut 1 12 50) = false :=
    forceHead (sat_cut_left profile.values 1 12 50) (fun tail => stripKnown (tail) u77)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 111) u1675) (fun tail => stripKnown (stripKnown (tail) u1677) u1678)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = true :=
    forceHead (stripKnown (step7974 profile) u2455) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2454) u3054) u3053)
  have u121 : truth profile.values (Atom.value 1 56) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 56 63) u1314) (fun tail => tail)
  have u117 : truth profile.values (Atom.value 1 52) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 52 63) u1390) (fun tail => tail)
  have u109 : truth profile.values (Atom.value 1 44) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 44 63) u1422) (fun tail => tail)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 20 55) u1483) (fun tail => tail)
  have u874 : truth profile.values (Atom.cut 1 4 58) = false :=
    forceHead (sat_cut_left profile.values 1 4 58) (fun tail => stripKnown (tail) u69)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 26 63) u1676) (fun tail => tail)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 24 62) u2328) (fun tail => tail)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 40 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 48 56 (by decide)) (fun tail => stripKnown (tail) u121)
  have u873 : truth profile.values (Atom.cut 1 6 56) = false :=
    forceHead (sat_cut_right profile.values 1 6 56) (fun tail => stripKnown (tail) u121)
  have u871 : truth profile.values (Atom.cut 1 10 52) = false :=
    forceHead (sat_cut_right profile.values 1 10 52) (fun tail => stripKnown (tail) u117)
  have u867 : truth profile.values (Atom.cut 1 18 44) = false :=
    forceHead (sat_cut_right profile.values 1 18 44) (fun tail => stripKnown (tail) u109)
  have u866 : truth profile.values (Atom.cut 1 20 42) = false :=
    forceHead (sat_cut_left profile.values 1 20 42) (fun tail => stripKnown (tail) u85)
  have u863 : truth profile.values (Atom.cut 1 26 36) = false :=
    forceHead (sat_cut_left profile.values 1 26 36) (fun tail => stripKnown (tail) u91)
  have u865 : truth profile.values (Atom.cut 1 22 40) = false :=
    forceHead (sat_cut_right profile.values 1 22 40) (fun tail => stripKnown (tail) u105)
  have u869 : truth profile.values (Atom.cut 1 14 48) = false :=
    forceHead (sat_cut_right profile.values 1 14 48) (fun tail => stripKnown (tail) u113)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7807 profile) u873) u867) u865) u862) u866) u864) u868) u863) u861) u874) u869) u870) u871) u872) u876

end BinaryPMMS
