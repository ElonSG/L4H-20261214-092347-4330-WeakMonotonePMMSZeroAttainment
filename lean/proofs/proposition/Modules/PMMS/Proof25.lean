import PMMS.Allocation
import PMMS.Proof22
import PMMS.Proof23
import PMMS.Proof24

namespace BinaryPMMS

theorem step8395 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 5 8), false)] := by
  classical
  by_contra hfalse
  have inv213 : truth profile.values (Atom.cut 0 5 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 8), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 5 8) inv213) u9

theorem step8396 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 6 8), false)] := by
  classical
  by_contra hfalse
  have inv217 : truth profile.values (Atom.cut 0 6 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 8), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 6 8) inv217) u9

theorem step8397 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 7 8), false)] := by
  classical
  by_contra hfalse
  have inv221 : truth profile.values (Atom.cut 0 7 8) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 7 8), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 7 8) inv221) u9

theorem step8398 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 16), false)] := by
  classical
  by_contra hfalse
  have inv255 : truth profile.values (Atom.cut 0 8 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 16), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 16) inv255) u9

theorem step8399 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 17), false)] := by
  classical
  by_contra hfalse
  have inv258 : truth profile.values (Atom.cut 0 8 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 17), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 17) inv258) u9

theorem step8400 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 19), false)] := by
  classical
  by_contra hfalse
  have inv268 : truth profile.values (Atom.cut 0 8 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 19), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 19) inv268) u9

theorem step8402 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 21), false)] := by
  classical
  by_contra hfalse
  have inv280 : truth profile.values (Atom.cut 0 8 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 21), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 21) inv280) u9

theorem step8403 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 22), false)] := by
  classical
  by_contra hfalse
  have inv288 : truth profile.values (Atom.cut 0 8 22) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 22), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 22) inv288) u9

theorem step8404 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 23), false)] := by
  classical
  by_contra hfalse
  have inv300 : truth profile.values (Atom.cut 0 8 23) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 23), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 23) inv300) u9

theorem step8406 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 33), false)] := by
  classical
  by_contra hfalse
  have inv338 : truth profile.values (Atom.cut 0 8 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 33), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 33) inv338) u9

theorem step8407 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 34), false)] := by
  classical
  by_contra hfalse
  have inv342 : truth profile.values (Atom.cut 0 8 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 34), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 34) inv342) u9

theorem step8408 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 35), false)] := by
  classical
  by_contra hfalse
  have inv348 : truth profile.values (Atom.cut 0 8 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 35), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 35) inv348) u9

theorem step8409 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 36), false)] := by
  classical
  by_contra hfalse
  have inv354 : truth profile.values (Atom.cut 0 8 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 36), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 36) inv354) u9

theorem step8410 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 37), false)] := by
  classical
  by_contra hfalse
  have inv360 : truth profile.values (Atom.cut 0 8 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 37), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 37) inv360) u9

theorem step8411 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 38), false)] := by
  classical
  by_contra hfalse
  have inv368 : truth profile.values (Atom.cut 0 8 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 38), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 38) inv368) u9

theorem step8412 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 39), false)] := by
  classical
  by_contra hfalse
  have inv380 : truth profile.values (Atom.cut 0 8 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 39), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 39) inv380) u9

theorem step8413 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 48), false)] := by
  classical
  by_contra hfalse
  have inv445 : truth profile.values (Atom.cut 0 8 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 48), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 48) inv445) u9

theorem step8414 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 49), false)] := by
  classical
  by_contra hfalse
  have inv452 : truth profile.values (Atom.cut 0 8 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 49), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 49) inv452) u9

theorem step8415 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 50), false)] := by
  classical
  by_contra hfalse
  have inv460 : truth profile.values (Atom.cut 0 8 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 50), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 50) inv460) u9

theorem step8416 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 51), false)] := by
  classical
  by_contra hfalse
  have inv474 : truth profile.values (Atom.cut 0 8 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 51), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 51) inv474) u9

theorem step8417 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 52), false)] := by
  classical
  by_contra hfalse
  have inv484 : truth profile.values (Atom.cut 0 8 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 52), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 52) inv484) u9

theorem step8419 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 54), false)] := by
  classical
  by_contra hfalse
  have inv514 : truth profile.values (Atom.cut 0 8 54) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 54), false)) (List.Mem.head _) h)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (step8314 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 8 54) inv514) u9

theorem step8421 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 11), false)] := by
  classical
  by_contra hfalse
  have inv210 : truth profile.values (Atom.pool 0 11) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 11), false)) (List.Mem.head _) h)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (step8315 profile) (fun tail => tail)
  have u207 : truth profile.values (Atom.cut 0 3 8) = false :=
    forceHead (step8393 profile) (fun tail => tail)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (step8366 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 11) inv210) u207) u208) u209

theorem step8422 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 42), false)] := by
  classical
  by_contra hfalse
  have inv344 : truth profile.values (Atom.pool 0 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 42), false)) (List.Mem.head _) h)
  have u341 : truth profile.values (Atom.cut 0 10 32) = false :=
    forceHead (step8322 profile) (fun tail => tail)
  have u342 : truth profile.values (Atom.cut 0 8 34) = false :=
    forceHead (step8407 profile) (fun tail => tail)
  have u343 : truth profile.values (Atom.cut 0 2 40) = false :=
    forceHead (step8380 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 42) inv344) u341) u342) u343

theorem step8423 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 1 16), false)] := by
  classical
  by_contra hfalse
  have inv229 : truth profile.values (Atom.cut 0 1 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 1 16) inv229) u17

theorem step8424 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 3 16), false)] := by
  classical
  by_contra hfalse
  have inv233 : truth profile.values (Atom.cut 0 3 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 3 16) inv233) u17

theorem step8425 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 4 16), false)] := by
  classical
  by_contra hfalse
  have inv237 : truth profile.values (Atom.cut 0 4 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 4 16) inv237) u17

theorem step8426 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 5 16), false)] := by
  classical
  by_contra hfalse
  have inv239 : truth profile.values (Atom.cut 0 5 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 5 16) inv239) u17

theorem step8427 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 6 16), false)] := by
  classical
  by_contra hfalse
  have inv243 : truth profile.values (Atom.cut 0 6 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 6 16) inv243) u17

theorem step8428 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 7 16), false)] := by
  classical
  by_contra hfalse
  have inv247 : truth profile.values (Atom.cut 0 7 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 7 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 7 16) inv247) u17

theorem step8429 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 9 16), false)] := by
  classical
  by_contra hfalse
  have inv257 : truth profile.values (Atom.cut 0 9 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 9 16) inv257) u17

theorem step8430 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 11 16), false)] := by
  classical
  by_contra hfalse
  have inv265 : truth profile.values (Atom.cut 0 11 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 11 16), false)) (List.Mem.head _) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (step8330 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 11 16) inv265) u17

end BinaryPMMS
