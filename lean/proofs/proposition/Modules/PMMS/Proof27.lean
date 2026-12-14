import PMMS.Allocation
import PMMS.Proof22
import PMMS.Proof23
import PMMS.Proof24
import PMMS.Proof25
import PMMS.Proof26

namespace BinaryPMMS

theorem step8481 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 10 42), false)] := by
  classical
  by_contra hfalse
  have inv2479 : truth profile.values (Atom.bad 0 10 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 10 42), false)) (List.Mem.head _) h)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (step8422 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 10 42) inv2479) u344

theorem step8487 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 42), false)] := by
  classical
  by_contra hfalse
  have inv2973 : truth profile.values (Atom.bad 0 0 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 42), false)) (List.Mem.head _) h)
  have u344 : truth profile.values (Atom.pool 0 42) = false :=
    forceHead (step8422 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 42) inv2973) u344

theorem step8488 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 17), false)] := by
  classical
  by_contra hfalse
  have inv230 : truth profile.values (Atom.pool 0 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 17), false)) (List.Mem.head _) h)
  have u229 : truth profile.values (Atom.cut 0 1 16) = false :=
    forceHead (step8423 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 0 17) inv230) u229

theorem step8489 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 19), false)] := by
  classical
  by_contra hfalse
  have inv236 : truth profile.values (Atom.pool 0 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 19), false)) (List.Mem.head _) h)
  have u233 : truth profile.values (Atom.cut 0 3 16) = false :=
    forceHead (step8424 profile) (fun tail => tail)
  have u234 : truth profile.values (Atom.cut 0 2 17) = false :=
    forceHead (step8370 profile) (fun tail => tail)
  have u235 : truth profile.values (Atom.cut 0 1 18) = false :=
    forceHead (step8331 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 19) inv236) u233) u234) u235

theorem step8490 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 20), false)] := by
  classical
  by_contra hfalse
  have inv238 : truth profile.values (Atom.pool 0 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 20), false)) (List.Mem.head _) h)
  have u237 : truth profile.values (Atom.cut 0 4 16) = false :=
    forceHead (step8425 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 0 20) inv238) u237

theorem step8491 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 22), false)] := by
  classical
  by_contra hfalse
  have inv246 : truth profile.values (Atom.pool 0 22) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 22), false)) (List.Mem.head _) h)
  have u243 : truth profile.values (Atom.cut 0 6 16) = false :=
    forceHead (step8427 profile) (fun tail => tail)
  have u244 : truth profile.values (Atom.cut 0 4 18) = false :=
    forceHead (step8332 profile) (fun tail => tail)
  have u245 : truth profile.values (Atom.cut 0 2 20) = false :=
    forceHead (step8371 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 22) inv246) u243) u244) u245

theorem step8492 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 27), false)] := by
  classical
  by_contra hfalse
  have inv272 : truth profile.values (Atom.pool 0 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 27), false)) (List.Mem.head _) h)
  have u265 : truth profile.values (Atom.cut 0 11 16) = false :=
    forceHead (step8430 profile) (fun tail => tail)
  have u270 : truth profile.values (Atom.cut 0 2 25) = false :=
    forceHead (step8373 profile) (fun tail => tail)
  have u266 : truth profile.values (Atom.cut 0 10 17) = false :=
    forceHead (step8319 profile) (fun tail => tail)
  have u267 : truth profile.values (Atom.cut 0 9 18) = false :=
    forceHead (step8335 profile) (fun tail => tail)
  have u268 : truth profile.values (Atom.cut 0 8 19) = false :=
    forceHead (step8400 profile) (fun tail => tail)
  have u271 : truth profile.values (Atom.cut 0 1 26) = false :=
    forceHead (step8306 profile) (fun tail => tail)
  have u269 : truth profile.values (Atom.cut 0 3 24) = false :=
    forceHead (step8348 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 27) inv272) u265) u266) u267) u268) u269) u270) u271

theorem step8493 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 48), false)] := by
  classical
  by_contra hfalse
  have inv390 : truth profile.values (Atom.pool 0 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 48), false)) (List.Mem.head _) h)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (step8435 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_pool profile.values 0 48) inv390) u389

theorem step8496 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 2 26), false)] := by
  classical
  by_contra hfalse
  have inv2551 : truth profile.values (Atom.bad 0 2 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 26), false)) (List.Mem.head _) h)
  have u264 : truth profile.values (Atom.pool 0 26) = false :=
    forceHead (step8451 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 2 26) inv2551) u264

theorem step8502 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 34 50), false)] := by
  classical
  by_contra hfalse
  have inv2511 : truth profile.values (Atom.bad 0 34 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 34 50), false)) (List.Mem.head _) h)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (step8452 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 34 50) inv2511) u398

theorem step8505 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 16 50), false)] := by
  classical
  by_contra hfalse
  have inv2950 : truth profile.values (Atom.bad 0 16 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 50), false)) (List.Mem.head _) h)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (step8452 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 16 50) inv2950) u398

theorem step8507 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 50), false)] := by
  classical
  by_contra hfalse
  have inv2961 : truth profile.values (Atom.bad 0 0 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 50), false)) (List.Mem.head _) h)
  have u398 : truth profile.values (Atom.pool 0 50) = false :=
    forceHead (step8452 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 50) inv2961) u398

theorem step8508 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 26 58), false)] := by
  classical
  by_contra hfalse
  have inv2471 : truth profile.values (Atom.bad 0 26 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 26 58), false)) (List.Mem.head _) h)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (step8453 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 26 58) inv2471) u462

theorem step8510 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 10 58), false)] := by
  classical
  by_contra hfalse
  have inv2491 : truth profile.values (Atom.bad 0 10 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 10 58), false)) (List.Mem.head _) h)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (step8453 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 10 58) inv2491) u462

theorem step8513 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 34 58), false)] := by
  classical
  by_contra hfalse
  have inv2547 : truth profile.values (Atom.bad 0 34 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 34 58), false)) (List.Mem.head _) h)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (step8453 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 34 58) inv2547) u462

theorem step8514 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 2 58), false)] := by
  classical
  by_contra hfalse
  have inv2555 : truth profile.values (Atom.bad 0 2 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 2 58), false)) (List.Mem.head _) h)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (step8453 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 2 58) inv2555) u462

theorem step8516 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 24 58), false)] := by
  classical
  by_contra hfalse
  have inv2932 : truth profile.values (Atom.bad 0 24 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 24 58), false)) (List.Mem.head _) h)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (step8453 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 24 58) inv2932) u462

theorem step8518 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 8 58), false)] := by
  classical
  by_contra hfalse
  have inv2944 : truth profile.values (Atom.bad 0 8 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 58), false)) (List.Mem.head _) h)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (step8453 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 8 58) inv2944) u462

theorem step8522 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 58), false)] := by
  classical
  by_contra hfalse
  have inv2979 : truth profile.values (Atom.bad 0 0 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 58), false)) (List.Mem.head _) h)
  have u462 : truth profile.values (Atom.pool 0 58) = false :=
    forceHead (step8453 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 58) inv2979) u462

theorem step8523 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 14 30), false)] := by
  classical
  by_contra hfalse
  have inv2395 : truth profile.values (Atom.bad 0 14 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 14 30), false)) (List.Mem.head _) h)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (step8454 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 14 30) inv2395) u292

theorem step8525 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 6 30), false)] := by
  classical
  by_contra hfalse
  have inv2459 : truth profile.values (Atom.bad 0 6 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 6 30), false)) (List.Mem.head _) h)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (step8454 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 6 30) inv2459) u292

theorem step8531 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 12 30), false)] := by
  classical
  by_contra hfalse
  have inv2888 : truth profile.values (Atom.bad 0 12 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 12 30), false)) (List.Mem.head _) h)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (step8454 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 12 30) inv2888) u292

theorem step8532 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 20 30), false)] := by
  classical
  by_contra hfalse
  have inv2912 : truth profile.values (Atom.bad 0 20 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 20 30), false)) (List.Mem.head _) h)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (step8454 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 20 30) inv2912) u292

theorem step8537 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 30), false)] := by
  classical
  by_contra hfalse
  have inv3031 : truth profile.values (Atom.bad 0 0 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 30), false)) (List.Mem.head _) h)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (step8454 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 30) inv3031) u292

theorem step8552 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 34), false)] := by
  classical
  by_contra hfalse
  have inv2955 : truth profile.values (Atom.bad 0 0 34) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 34), false)) (List.Mem.head _) h)
  have u312 : truth profile.values (Atom.pool 0 34) = false :=
    forceHead (step8466 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 34) inv2955) u312

theorem step8555 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 9), false)] := by
  classical
  by_contra hfalse
  have inv3014 : truth profile.values (Atom.bad 0 0 9) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 9), false)) (List.Mem.head _) h)
  have u204 : truth profile.values (Atom.pool 0 9) = false :=
    forceHead (step8467 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 9) inv3014) u204

theorem step8565 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 14), false)] := by
  classical
  by_contra hfalse
  have inv3025 : truth profile.values (Atom.bad 0 0 14) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 14), false)) (List.Mem.head _) h)
  have u220 : truth profile.values (Atom.pool 0 14) = false :=
    forceHead (step8469 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 14) inv3025) u220

theorem step8568 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 24), false)] := by
  classical
  by_contra hfalse
  have inv2817 : truth profile.values (Atom.bad 0 0 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 24), false)) (List.Mem.head _) h)
  have u256 : truth profile.values (Atom.pool 0 24) = false :=
    forceHead (step8470 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 24) inv2817) u256

theorem step8573 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 8 25), false)] := by
  classical
  by_contra hfalse
  have inv2990 : truth profile.values (Atom.bad 0 8 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 25), false)) (List.Mem.head _) h)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (step8471 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 8 25) inv2990) u260

theorem step8574 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 16 25), false)] := by
  classical
  by_contra hfalse
  have inv3002 : truth profile.values (Atom.bad 0 16 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 16 25), false)) (List.Mem.head _) h)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (step8471 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 16 25) inv3002) u260

theorem step8575 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 0 25), false)] := by
  classical
  by_contra hfalse
  have inv3008 : truth profile.values (Atom.bad 0 0 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 0 25), false)) (List.Mem.head _) h)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (step8471 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 0 25) inv3008) u260

theorem step8580 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 40 56), false)] := by
  classical
  by_contra hfalse
  have inv2775 : truth profile.values (Atom.bad 0 40 56) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 40 56), false)) (List.Mem.head _) h)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (step8473 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 0 40 56) inv2775) u446

end BinaryPMMS
