import PMMS.Allocation
import PMMS.Proof21
import PMMS.Proof22

namespace BinaryPMMS

theorem step8355 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 24 34), false)] := by
  classical
  by_contra hfalse
  have inv456 : truth profile.values (Atom.cut 0 24 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 24 34), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 24 34) inv456) u25

theorem step8356 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 24 35), false)] := by
  classical
  by_contra hfalse
  have inv466 : truth profile.values (Atom.cut 0 24 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 24 35), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 24 35) inv466) u25

theorem step8357 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 24 36), false)] := by
  classical
  by_contra hfalse
  have inv480 : truth profile.values (Atom.cut 0 24 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 24 36), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 24 36) inv480) u25

theorem step8359 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 24 38), false)] := by
  classical
  by_contra hfalse
  have inv506 : truth profile.values (Atom.cut 0 24 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 24 38), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 24 38) inv506) u25

theorem step8361 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 28), false)] := by
  classical
  by_contra hfalse
  have inv276 : truth profile.values (Atom.pool 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 28), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (step8281 profile) u25) inv276

theorem step8364 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 5), false)] := by
  classical
  by_contra hfalse
  have inv200 : truth profile.values (Atom.cut 0 2 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 5), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 5) inv200) u3

theorem step8366 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 9), false)] := by
  classical
  by_contra hfalse
  have inv208 : truth profile.values (Atom.cut 0 2 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 9), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 9) inv208) u3

theorem step8367 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 12), false)] := by
  classical
  by_contra hfalse
  have inv219 : truth profile.values (Atom.cut 0 2 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 12), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 12) inv219) u3

theorem step8368 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 13), false)] := by
  classical
  by_contra hfalse
  have inv226 : truth profile.values (Atom.cut 0 2 13) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 13), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 13) inv226) u3

theorem step8370 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 17), false)] := by
  classical
  by_contra hfalse
  have inv234 : truth profile.values (Atom.cut 0 2 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 17), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 17) inv234) u3

theorem step8371 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 20), false)] := by
  classical
  by_contra hfalse
  have inv245 : truth profile.values (Atom.cut 0 2 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 20), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 20) inv245) u3

theorem step8372 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 21), false)] := by
  classical
  by_contra hfalse
  have inv252 : truth profile.values (Atom.cut 0 2 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 21), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 21) inv252) u3

theorem step8373 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 25), false)] := by
  classical
  by_contra hfalse
  have inv270 : truth profile.values (Atom.cut 0 2 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 25), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 25) inv270) u3

theorem step8374 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 28), false)] := by
  classical
  by_contra hfalse
  have inv291 : truth profile.values (Atom.cut 0 2 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 28), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 28) inv291) u3

theorem step8375 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 29), false)] := by
  classical
  by_contra hfalse
  have inv306 : truth profile.values (Atom.cut 0 2 29) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 29), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 29) inv306) u3

theorem step8376 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 32), false)] := by
  classical
  by_contra hfalse
  have inv311 : truth profile.values (Atom.cut 0 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 32), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 32) inv311) u3

theorem step8377 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 33), false)] := by
  classical
  by_contra hfalse
  have inv314 : truth profile.values (Atom.cut 0 2 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 33), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 33) inv314) u3

theorem step8378 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 36), false)] := by
  classical
  by_contra hfalse
  have inv325 : truth profile.values (Atom.cut 0 2 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 36), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 36) inv325) u3

theorem step8379 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 37), false)] := by
  classical
  by_contra hfalse
  have inv332 : truth profile.values (Atom.cut 0 2 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 37), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 37) inv332) u3

theorem step8380 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 40), false)] := by
  classical
  by_contra hfalse
  have inv343 : truth profile.values (Atom.cut 0 2 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 40), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 40) inv343) u3

theorem step8381 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 41), false)] := by
  classical
  by_contra hfalse
  have inv350 : truth profile.values (Atom.cut 0 2 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 41), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 41) inv350) u3

theorem step8382 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 44), false)] := by
  classical
  by_contra hfalse
  have inv371 : truth profile.values (Atom.cut 0 2 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 44), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 44) inv371) u3

theorem step8383 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 45), false)] := by
  classical
  by_contra hfalse
  have inv386 : truth profile.values (Atom.cut 0 2 45) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 45), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 45) inv386) u3

theorem step8384 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 48), false)] := by
  classical
  by_contra hfalse
  have inv397 : truth profile.values (Atom.cut 0 2 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 48), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 48) inv397) u3

theorem step8385 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 49), false)] := by
  classical
  by_contra hfalse
  have inv404 : truth profile.values (Atom.cut 0 2 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 49), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 49) inv404) u3

theorem step8386 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 52), false)] := by
  classical
  by_contra hfalse
  have inv425 : truth profile.values (Atom.cut 0 2 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 52), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 52) inv425) u3

theorem step8387 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 53), false)] := by
  classical
  by_contra hfalse
  have inv440 : truth profile.values (Atom.cut 0 2 53) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 53), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 53) inv440) u3

theorem step8388 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 56), false)] := by
  classical
  by_contra hfalse
  have inv461 : truth profile.values (Atom.cut 0 2 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 56), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 56) inv461) u3

theorem step8389 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 57), false)] := by
  classical
  by_contra hfalse
  have inv476 : truth profile.values (Atom.cut 0 2 57) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 57), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 57) inv476) u3

theorem step8390 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 60), false)] := by
  classical
  by_contra hfalse
  have inv517 : truth profile.values (Atom.cut 0 2 60) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 60), false)) (List.Mem.head _) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (step8313 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 2 60) inv517) u3

theorem step8392 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 1 8), false)] := by
  classical
  by_contra hfalse
  have inv203 : truth profile.values (Atom.cut 0 1 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 8), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 1 8) inv203) u9

theorem step8393 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 3 8), false)] := by
  classical
  by_contra hfalse
  have inv207 : truth profile.values (Atom.cut 0 3 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 8), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 3 8) inv207) u9

end BinaryPMMS
