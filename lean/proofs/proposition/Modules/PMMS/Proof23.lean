import PMMS.Allocation
import PMMS.Proof22

namespace BinaryPMMS

theorem step8320 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 20), false)] := by
  classical
  by_contra hfalse
  have inv287 : truth profile.values (Atom.cut 0 10 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 20), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 20) inv287) u11

theorem step8321 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 21), false)] := by
  classical
  by_contra hfalse
  have inv298 : truth profile.values (Atom.cut 0 10 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 21), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 21) inv298) u11

theorem step8322 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 32), false)] := by
  classical
  by_contra hfalse
  have inv341 : truth profile.values (Atom.cut 0 10 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 32), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 32) inv341) u11

theorem step8323 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 33), false)] := by
  classical
  by_contra hfalse
  have inv346 : truth profile.values (Atom.cut 0 10 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 33), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 33) inv346) u11

theorem step8324 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 36), false)] := by
  classical
  by_contra hfalse
  have inv367 : truth profile.values (Atom.cut 0 10 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 36), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 36) inv367) u11

theorem step8325 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 37), false)] := by
  classical
  by_contra hfalse
  have inv378 : truth profile.values (Atom.cut 0 10 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 37), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 37) inv378) u11

theorem step8326 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 48), false)] := by
  classical
  by_contra hfalse
  have inv459 : truth profile.values (Atom.cut 0 10 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 48), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 48) inv459) u11

theorem step8327 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 49), false)] := by
  classical
  by_contra hfalse
  have inv472 : truth profile.values (Atom.cut 0 10 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 49), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 49) inv472) u11

theorem step8328 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 10 52), false)] := by
  classical
  by_contra hfalse
  have inv513 : truth profile.values (Atom.cut 0 10 52) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 10 52), false)) (List.Mem.head _) h)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (step8303 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 10 52) inv513) u11

theorem step8330 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 16), false)] := by
  classical
  by_contra hfalse
  have inv17 : truth profile.values (Atom.value 0 16) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 16), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_mono profile.values profile.monotone 0 16 18 (by decide)) inv17) u19

theorem step8331 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 1 18), false)] := by
  classical
  by_contra hfalse
  have inv235 : truth profile.values (Atom.cut 0 1 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 18), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 1 18) inv235) u19

theorem step8332 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 4 18), false)] := by
  classical
  by_contra hfalse
  have inv244 : truth profile.values (Atom.cut 0 4 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 18), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 4 18) inv244) u19

theorem step8333 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 5 18), false)] := by
  classical
  by_contra hfalse
  have inv249 : truth profile.values (Atom.cut 0 5 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 18), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 5 18) inv249) u19

theorem step8334 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 8 18), false)] := by
  classical
  by_contra hfalse
  have inv262 : truth profile.values (Atom.cut 0 8 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 8 18), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 8 18) inv262) u19

theorem step8335 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 9 18), false)] := by
  classical
  by_contra hfalse
  have inv267 : truth profile.values (Atom.cut 0 9 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 9 18), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 9 18) inv267) u19

theorem step8336 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 12 18), false)] := by
  classical
  by_contra hfalse
  have inv286 : truth profile.values (Atom.cut 0 12 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 12 18), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 12 18) inv286) u19

theorem step8337 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 13 18), false)] := by
  classical
  by_contra hfalse
  have inv295 : truth profile.values (Atom.cut 0 13 18) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 13 18), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 13 18) inv295) u19

theorem step8338 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 18 32), false)] := by
  classical
  by_contra hfalse
  have inv395 : truth profile.values (Atom.cut 0 18 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 32), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 18 32) inv395) u19

theorem step8339 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 18 33), false)] := by
  classical
  by_contra hfalse
  have inv400 : truth profile.values (Atom.cut 0 18 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 33), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 18 33) inv400) u19

theorem step8340 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 18 36), false)] := by
  classical
  by_contra hfalse
  have inv421 : truth profile.values (Atom.cut 0 18 36) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 36), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 18 36) inv421) u19

theorem step8341 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 18 37), false)] := by
  classical
  by_contra hfalse
  have inv432 : truth profile.values (Atom.cut 0 18 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 37), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 18 37) inv432) u19

theorem step8342 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 18 40), false)] := by
  classical
  by_contra hfalse
  have inv457 : truth profile.values (Atom.cut 0 18 40) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 40), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 18 40) inv457) u19

theorem step8343 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 18 41), false)] := by
  classical
  by_contra hfalse
  have inv468 : truth profile.values (Atom.cut 0 18 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 41), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 18 41) inv468) u19

theorem step8344 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 18 44), false)] := by
  classical
  by_contra hfalse
  have inv509 : truth profile.values (Atom.cut 0 18 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 18 44), false)) (List.Mem.head _) h)
  have u19 : truth profile.values (Atom.value 0 18) = false :=
    forceHead (step8304 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 18 44) inv509) u19

theorem step8346 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 1 24), false)] := by
  classical
  by_contra hfalse
  have inv259 : truth profile.values (Atom.cut 0 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 1 24), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 1 24) inv259) u25

theorem step8347 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 2 24), false)] := by
  classical
  by_contra hfalse
  have inv263 : truth profile.values (Atom.cut 0 2 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 2 24), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 2 24) inv263) u25

theorem step8348 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 3 24), false)] := by
  classical
  by_contra hfalse
  have inv269 : truth profile.values (Atom.cut 0 3 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 3 24), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 3 24) inv269) u25

theorem step8350 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 5 24), false)] := by
  classical
  by_contra hfalse
  have inv281 : truth profile.values (Atom.cut 0 5 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 5 24), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 5 24) inv281) u25

theorem step8351 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 6 24), false)] := by
  classical
  by_contra hfalse
  have inv289 : truth profile.values (Atom.cut 0 6 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 6 24), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 6 24) inv289) u25

theorem step8352 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 7 24), false)] := by
  classical
  by_contra hfalse
  have inv301 : truth profile.values (Atom.cut 0 7 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 7 24), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_right profile.values 0 7 24) inv301) u25

theorem step8353 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 24 32), false)] := by
  classical
  by_contra hfalse
  have inv443 : truth profile.values (Atom.cut 0 24 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 24 32), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 24 32) inv443) u25

theorem step8354 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 0 24 33), false)] := by
  classical
  by_contra hfalse
  have inv448 : truth profile.values (Atom.cut 0 24 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 24 33), false)) (List.Mem.head _) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (step8305 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 24 33) inv448) u25

end BinaryPMMS
