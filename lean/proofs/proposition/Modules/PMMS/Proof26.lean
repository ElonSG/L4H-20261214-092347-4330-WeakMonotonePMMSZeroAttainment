import PMMS.Allocation
import PMMS.Proof22
import PMMS.Proof23
import PMMS.Proof24
import PMMS.Proof25

namespace BinaryPMMS

theorem step8432 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 13 16), false)] := by
  classical
  by_contra hfalse
  have inv277 : truth profile.values (Atom.cut 0 13 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 13 16) inv277) u17

theorem step8433 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 14 16), false)] := by
  classical
  by_contra hfalse
  have inv285 : truth profile.values (Atom.cut 0 14 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 14 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 14 16) inv285) u17

theorem step8434 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 15 16), false)] := by
  classical
  by_contra hfalse
  have inv293 : truth profile.values (Atom.cut 0 15 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 15 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 15 16) inv293) u17

theorem step8435 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 32), false)] := by
  classical
  by_contra hfalse
  have inv389 : truth profile.values (Atom.cut 0 16 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 32), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 32) inv389) u17

theorem step8436 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 33), false)] := by
  classical
  by_contra hfalse
  have inv392 : truth profile.values (Atom.cut 0 16 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 33), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 33) inv392) u17

theorem step8437 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 34), false)] := by
  classical
  by_contra hfalse
  have inv396 : truth profile.values (Atom.cut 0 16 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 34), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 34) inv396) u17

theorem step8438 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 35), false)] := by
  classical
  by_contra hfalse
  have inv402 : truth profile.values (Atom.cut 0 16 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 35), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 35) inv402) u17

theorem step8439 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 36), false)] := by
  classical
  by_contra hfalse
  have inv408 : truth profile.values (Atom.cut 0 16 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 36), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 36) inv408) u17

theorem step8440 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 37), false)] := by
  classical
  by_contra hfalse
  have inv414 : truth profile.values (Atom.cut 0 16 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 37), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 37) inv414) u17

theorem step8441 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 38), false)] := by
  classical
  by_contra hfalse
  have inv422 : truth profile.values (Atom.cut 0 16 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 38), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 38) inv422) u17

theorem step8442 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 39), false)] := by
  classical
  by_contra hfalse
  have inv434 : truth profile.values (Atom.cut 0 16 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 39), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 39) inv434) u17

theorem step8443 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 40), false)] := by
  classical
  by_contra hfalse
  have inv444 : truth profile.values (Atom.cut 0 16 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 40), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 40) inv444) u17

theorem step8444 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 41), false)] := by
  classical
  by_contra hfalse
  have inv450 : truth profile.values (Atom.cut 0 16 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 41), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 41) inv450) u17

theorem step8445 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 42), false)] := by
  classical
  by_contra hfalse
  have inv458 : truth profile.values (Atom.cut 0 16 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 42), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 42) inv458) u17

theorem step8446 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 43), false)] := by
  classical
  by_contra hfalse
  have inv470 : truth profile.values (Atom.cut 0 16 43) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 43), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 43) inv470) u17

theorem step8447 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 44), false)] := by
  classical
  by_contra hfalse
  have inv482 : truth profile.values (Atom.cut 0 16 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 44), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 44) inv482) u17

theorem step8449 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 16 46), false)] := by
  classical
  by_contra hfalse
  have inv510 : truth profile.values (Atom.cut 0 16 46) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 16 46), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 46) inv510) u17

theorem step8451 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 26), false)] := by
  classical
  by_contra hfalse
  have inv264 : truth profile.values (Atom.pool 0 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 26), false)) (List.Mem.head _) h)
  have u262 : truth profile.values (Atom.cut 0 8 18) = false :=
    forceHead (step8334 profile) (fun tail => tail)
  have u261 : truth profile.values (Atom.cut 0 10 16) = false :=
    forceHead (step8318 profile) (fun tail => tail)
  have u263 : truth profile.values (Atom.cut 0 2 24) = false :=
    forceHead (step8347 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 26) inv264) u261) u262) u263

theorem step8452 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 50), false)] := by
  classical
  by_contra hfalse
  have inv398 : truth profile.values (Atom.pool 0 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 50), false)) (List.Mem.head _) h)
  have u395 : truth profile.values (Atom.cut 0 18 32) = false :=
    forceHead (step8338 profile) (fun tail => tail)
  have u396 : truth profile.values (Atom.cut 0 16 34) = false :=
    forceHead (step8437 profile) (fun tail => tail)
  have u397 : truth profile.values (Atom.cut 0 2 48) = false :=
    forceHead (step8384 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 50) inv398) u395) u396) u397

theorem step8453 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 58), false)] := by
  classical
  by_contra hfalse
  have inv462 : truth profile.values (Atom.pool 0 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 58), false)) (List.Mem.head _) h)
  have u457 : truth profile.values (Atom.cut 0 18 40) = false :=
    forceHead (step8342 profile) (fun tail => tail)
  have u458 : truth profile.values (Atom.cut 0 16 42) = false :=
    forceHead (step8445 profile) (fun tail => tail)
  have u455 : truth profile.values (Atom.cut 0 26 32) = false :=
    forceHead (step8309 profile) (fun tail => tail)
  have u460 : truth profile.values (Atom.cut 0 8 50) = false :=
    forceHead (step8415 profile) (fun tail => tail)
  have u461 : truth profile.values (Atom.cut 0 2 56) = false :=
    forceHead (step8388 profile) (fun tail => tail)
  have u459 : truth profile.values (Atom.cut 0 10 48) = false :=
    forceHead (step8326 profile) (fun tail => tail)
  have u456 : truth profile.values (Atom.cut 0 24 34) = false :=
    forceHead (step8355 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 58) inv462) u455) u456) u457) u458) u459) u460) u461

theorem step8454 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 30), false)] := by
  classical
  by_contra hfalse
  have inv292 : truth profile.values (Atom.pool 0 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 30), false)) (List.Mem.head _) h)
  have u289 : truth profile.values (Atom.cut 0 6 24) = false :=
    forceHead (step8351 profile) (fun tail => tail)
  have u285 : truth profile.values (Atom.cut 0 14 16) = false :=
    forceHead (step8433 profile) (fun tail => tail)
  have u291 : truth profile.values (Atom.cut 0 2 28) = false :=
    forceHead (step8374 profile) (fun tail => tail)
  have u286 : truth profile.values (Atom.cut 0 12 18) = false :=
    forceHead (step8336 profile) (fun tail => tail)
  have u288 : truth profile.values (Atom.cut 0 8 22) = false :=
    forceHead (step8403 profile) (fun tail => tail)
  have u287 : truth profile.values (Atom.cut 0 10 20) = false :=
    forceHead (step8320 profile) (fun tail => tail)
  have u290 : truth profile.values (Atom.cut 0 4 26) = false :=
    forceHead (step8307 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 30) inv292) u285) u286) u287) u288) u289) u290) u291

theorem step8457 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 4 28), false)] := by
  classical
  by_contra hfalse
  have inv2751 : truth profile.values (Atom.bad 0 4 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 4 28), false)) (List.Mem.head _) h)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (step8361 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 4 28) inv2751) u276

theorem step8460 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 16 28), false)] := by
  classical
  by_contra hfalse
  have inv2858 : truth profile.values (Atom.bad 0 16 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 28), false)) (List.Mem.head _) h)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (step8361 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 16 28) inv2858) u276

theorem step8466 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 34), false)] := by
  classical
  by_contra hfalse
  have inv312 : truth profile.values (Atom.pool 0 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 34), false)) (List.Mem.head _) h)
  have u311 : truth profile.values (Atom.cut 0 2 32) = false :=
    forceHead (step8376 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 0 34) inv312) u311

theorem step8467 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 9), false)] := by
  classical
  by_contra hfalse
  have inv204 : truth profile.values (Atom.pool 0 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 9), false)) (List.Mem.head _) h)
  have u203 : truth profile.values (Atom.cut 0 1 8) = false :=
    forceHead (step8392 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 0 9) inv204) u203

theorem step8469 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 14), false)] := by
  classical
  by_contra hfalse
  have inv220 : truth profile.values (Atom.pool 0 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 14), false)) (List.Mem.head _) h)
  have u217 : truth profile.values (Atom.cut 0 6 8) = false :=
    forceHead (step8396 profile) (fun tail => tail)
  have u218 : truth profile.values (Atom.cut 0 4 10) = false :=
    forceHead (step8316 profile) (fun tail => tail)
  have u219 : truth profile.values (Atom.cut 0 2 12) = false :=
    forceHead (step8367 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 14) inv220) u217) u218) u219

theorem step8470 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 24), false)] := by
  classical
  by_contra hfalse
  have inv256 : truth profile.values (Atom.pool 0 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 24), false)) (List.Mem.head _) h)
  have u255 : truth profile.values (Atom.cut 0 8 16) = false :=
    forceHead (step8398 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 0 24) inv256) u255

theorem step8471 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 25), false)] := by
  classical
  by_contra hfalse
  have inv260 : truth profile.values (Atom.pool 0 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 25), false)) (List.Mem.head _) h)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (step8399 profile) (fun tail => tail)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (step8429 profile) (fun tail => tail)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (step8346 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 25) inv260) u257) u258) u259

theorem step8473 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 56), false)] := by
  classical
  by_contra hfalse
  have inv446 : truth profile.values (Atom.pool 0 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 56), false)) (List.Mem.head _) h)
  have u445 : truth profile.values (Atom.cut 0 8 48) = false :=
    forceHead (step8413 profile) (fun tail => tail)
  have u444 : truth profile.values (Atom.cut 0 16 40) = false :=
    forceHead (step8443 profile) (fun tail => tail)
  have u443 : truth profile.values (Atom.cut 0 24 32) = false :=
    forceHead (step8353 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 56) inv446) u443) u444) u445

theorem step8474 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 3 11), false)] := by
  classical
  by_contra hfalse
  have inv1488 : truth profile.values (Atom.bad 0 3 11) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 3 11), false)) (List.Mem.head _) h)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (step8421 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 3 11) inv1488) u210

theorem step8479 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 8 11), false)] := by
  classical
  by_contra hfalse
  have inv2836 : truth profile.values (Atom.bad 0 8 11) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 11), false)) (List.Mem.head _) h)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (step8421 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 8 11) inv2836) u210

theorem step8480 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 11), false)] := by
  classical
  by_contra hfalse
  have inv2853 : truth profile.values (Atom.bad 0 0 11) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 11), false)) (List.Mem.head _) h)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (step8421 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 11) inv2853) u210

end BinaryPMMS
