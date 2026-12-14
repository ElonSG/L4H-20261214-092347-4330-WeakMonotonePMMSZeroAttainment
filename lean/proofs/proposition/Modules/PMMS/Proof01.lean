import PMMS.Allocation

namespace BinaryPMMS

theorem step7241 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 47 63), false)] := by
  classical
  by_contra hfalse
  have inv3242 : truth profile.values (Atom.bad 2 47 63) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 47 63), false)) (List.Mem.head _) h)
  have u176 : truth profile.values (Atom.value 2 47) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 47 63) inv3242) (fun tail => tail)
  have u1266 : truth profile.values (Atom.pool 2 63) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 47 63) inv3242) (fun tail => tail)
  have u144 : truth profile.values (Atom.value 2 15) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 15 47 (by decide)) (fun tail => stripKnown (tail) u176)
  have u168 : truth profile.values (Atom.value 2 39) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 39 47 (by decide)) (fun tail => stripKnown (tail) u176)
  have u172 : truth profile.values (Atom.value 2 43) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 43 47 (by decide)) (fun tail => stripKnown (tail) u176)
  have u174 : truth profile.values (Atom.value 2 45) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 45 47 (by decide)) (fun tail => stripKnown (tail) u176)
  have u175 : truth profile.values (Atom.value 2 46) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 46 47 (by decide)) (fun tail => stripKnown (tail) u176)
  have u1250 : truth profile.values (Atom.cut 2 16 47) = false :=
    forceHead (sat_cut_right profile.values 2 16 47) (fun tail => stripKnown (tail) u176)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) u144)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) u144)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) u144)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) u144)
  have u1251 : truth profile.values (Atom.cut 2 15 48) = false :=
    forceHead (sat_cut_left profile.values 2 15 48) (fun tail => stripKnown (tail) u144)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 35 39 (by decide)) (fun tail => stripKnown (tail) u168)
  have u166 : truth profile.values (Atom.value 2 37) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 37 39 (by decide)) (fun tail => stripKnown (tail) u168)
  have u167 : truth profile.values (Atom.value 2 38) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 38 39 (by decide)) (fun tail => stripKnown (tail) u168)
  have u1242 : truth profile.values (Atom.cut 2 24 39) = false :=
    forceHead (sat_cut_right profile.values 2 24 39) (fun tail => stripKnown (tail) u168)
  have u170 : truth profile.values (Atom.value 2 41) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 41 43 (by decide)) (fun tail => stripKnown (tail) u172)
  have u171 : truth profile.values (Atom.value 2 42) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 42 43 (by decide)) (fun tail => stripKnown (tail) u172)
  have u1246 : truth profile.values (Atom.cut 2 20 43) = false :=
    forceHead (sat_cut_right profile.values 2 20 43) (fun tail => stripKnown (tail) u172)
  have u173 : truth profile.values (Atom.value 2 44) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 44 45 (by decide)) (fun tail => stripKnown (tail) u174)
  have u1248 : truth profile.values (Atom.cut 2 18 45) = false :=
    forceHead (sat_cut_right profile.values 2 18 45) (fun tail => stripKnown (tail) u174)
  have u1249 : truth profile.values (Atom.cut 2 17 46) = false :=
    forceHead (sat_cut_right profile.values 2 17 46) (fun tail => stripKnown (tail) u175)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1259 : truth profile.values (Atom.cut 2 7 56) = false :=
    forceHead (sat_cut_left profile.values 2 7 56) (fun tail => stripKnown (tail) u136)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1255 : truth profile.values (Atom.cut 2 11 52) = false :=
    forceHead (sat_cut_left profile.values 2 11 52) (fun tail => stripKnown (tail) u140)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1253 : truth profile.values (Atom.cut 2 13 50) = false :=
    forceHead (sat_cut_left profile.values 2 13 50) (fun tail => stripKnown (tail) u142)
  have u1252 : truth profile.values (Atom.cut 2 14 49) = false :=
    forceHead (sat_cut_left profile.values 2 14 49) (fun tail => stripKnown (tail) u143)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1238 : truth profile.values (Atom.cut 2 28 35) = false :=
    forceHead (sat_cut_right profile.values 2 28 35) (fun tail => stripKnown (tail) u164)
  have u165 : truth profile.values (Atom.value 2 36) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 36 37 (by decide)) (fun tail => stripKnown (tail) u166)
  have u1240 : truth profile.values (Atom.cut 2 26 37) = false :=
    forceHead (sat_cut_right profile.values 2 26 37) (fun tail => stripKnown (tail) u166)
  have u1241 : truth profile.values (Atom.cut 2 25 38) = false :=
    forceHead (sat_cut_right profile.values 2 25 38) (fun tail => stripKnown (tail) u167)
  have u169 : truth profile.values (Atom.value 2 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 40 41 (by decide)) (fun tail => stripKnown (tail) u170)
  have u1244 : truth profile.values (Atom.cut 2 22 41) = false :=
    forceHead (sat_cut_right profile.values 2 22 41) (fun tail => stripKnown (tail) u170)
  have u1245 : truth profile.values (Atom.cut 2 21 42) = false :=
    forceHead (sat_cut_right profile.values 2 21 42) (fun tail => stripKnown (tail) u171)
  have u1247 : truth profile.values (Atom.cut 2 19 44) = false :=
    forceHead (sat_cut_right profile.values 2 19 44) (fun tail => stripKnown (tail) u173)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1263 : truth profile.values (Atom.cut 2 3 60) = false :=
    forceHead (sat_cut_left profile.values 2 3 60) (fun tail => stripKnown (tail) u132)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1261 : truth profile.values (Atom.cut 2 5 58) = false :=
    forceHead (sat_cut_left profile.values 2 5 58) (fun tail => stripKnown (tail) u134)
  have u1260 : truth profile.values (Atom.cut 2 6 57) = false :=
    forceHead (sat_cut_left profile.values 2 6 57) (fun tail => stripKnown (tail) u135)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1257 : truth profile.values (Atom.cut 2 9 54) = false :=
    forceHead (sat_cut_left profile.values 2 9 54) (fun tail => stripKnown (tail) u138)
  have u1256 : truth profile.values (Atom.cut 2 10 53) = false :=
    forceHead (sat_cut_left profile.values 2 10 53) (fun tail => stripKnown (tail) u139)
  have u1254 : truth profile.values (Atom.cut 2 12 51) = false :=
    forceHead (sat_cut_left profile.values 2 12 51) (fun tail => stripKnown (tail) u141)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 32 33 (by decide)) (fun tail => stripKnown (tail) u162)
  have u1236 : truth profile.values (Atom.cut 2 30 33) = false :=
    forceHead (sat_cut_right profile.values 2 30 33) (fun tail => stripKnown (tail) u162)
  have u1237 : truth profile.values (Atom.cut 2 29 34) = false :=
    forceHead (sat_cut_right profile.values 2 29 34) (fun tail => stripKnown (tail) u163)
  have u1239 : truth profile.values (Atom.cut 2 27 36) = false :=
    forceHead (sat_cut_right profile.values 2 27 36) (fun tail => stripKnown (tail) u165)
  have u1243 : truth profile.values (Atom.cut 2 23 40) = false :=
    forceHead (sat_cut_right profile.values 2 23 40) (fun tail => stripKnown (tail) u169)
  have u1265 : truth profile.values (Atom.cut 2 1 62) = false :=
    forceHead (sat_cut_left profile.values 2 1 62) (fun tail => stripKnown (tail) u130)
  have u1264 : truth profile.values (Atom.cut 2 2 61) = false :=
    forceHead (sat_cut_left profile.values 2 2 61) (fun tail => stripKnown (tail) u131)
  have u1262 : truth profile.values (Atom.cut 2 4 59) = false :=
    forceHead (sat_cut_left profile.values 2 4 59) (fun tail => stripKnown (tail) u133)
  have u1258 : truth profile.values (Atom.cut 2 8 55) = false :=
    forceHead (sat_cut_left profile.values 2 8 55) (fun tail => stripKnown (tail) u137)
  have u1235 : truth profile.values (Atom.cut 2 31 32) = false :=
    forceHead (sat_cut_right profile.values 2 31 32) (fun tail => stripKnown (tail) u161)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 63) u1266) u1235) u1236) u1237) u1238) u1239) u1240) u1241) u1242) u1243) u1244) u1245) u1246) u1247) u1248) u1249) u1250) u1251) u1252) u1253) u1254) u1255) u1256) u1257) u1258) u1259) u1260) u1261) u1262) u1263) u1264) u1265

theorem step7246 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 30), true), ((Atom.pool 1 62), false)] := by
  classical
  by_contra hfalse
  have inv95 : truth profile.values (Atom.value 1 30) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 30), true)) (List.Mem.head _) h)
  have inv876 : truth profile.values (Atom.pool 1 62) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 62), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 14 30 (by decide)) (fun tail => stripKnown (tail) inv95)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 22 30 (by decide)) (fun tail => stripKnown (tail) inv95)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 26 30 (by decide)) (fun tail => stripKnown (tail) inv95)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 28 30 (by decide)) (fun tail => stripKnown (tail) inv95)
  have u861 : truth profile.values (Atom.cut 1 30 32) = false :=
    forceHead (sat_cut_left profile.values 1 30 32) (fun tail => stripKnown (tail) inv95)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u869 : truth profile.values (Atom.cut 1 14 48) = false :=
    forceHead (sat_cut_left profile.values 1 14 48) (fun tail => stripKnown (tail) u79)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u865 : truth profile.values (Atom.cut 1 22 40) = false :=
    forceHead (sat_cut_left profile.values 1 22 40) (fun tail => stripKnown (tail) u87)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 26 (by decide)) (fun tail => stripKnown (tail) u91)
  have u863 : truth profile.values (Atom.cut 1 26 36) = false :=
    forceHead (sat_cut_left profile.values 1 26 36) (fun tail => stripKnown (tail) u91)
  have u862 : truth profile.values (Atom.cut 1 28 34) = false :=
    forceHead (sat_cut_left profile.values 1 28 34) (fun tail => stripKnown (tail) u93)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u873 : truth profile.values (Atom.cut 1 6 56) = false :=
    forceHead (sat_cut_left profile.values 1 6 56) (fun tail => stripKnown (tail) u71)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u871 : truth profile.values (Atom.cut 1 10 52) = false :=
    forceHead (sat_cut_left profile.values 1 10 52) (fun tail => stripKnown (tail) u75)
  have u870 : truth profile.values (Atom.cut 1 12 50) = false :=
    forceHead (sat_cut_left profile.values 1 12 50) (fun tail => stripKnown (tail) u77)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u867 : truth profile.values (Atom.cut 1 18 44) = false :=
    forceHead (sat_cut_left profile.values 1 18 44) (fun tail => stripKnown (tail) u83)
  have u866 : truth profile.values (Atom.cut 1 20 42) = false :=
    forceHead (sat_cut_left profile.values 1 20 42) (fun tail => stripKnown (tail) u85)
  have u864 : truth profile.values (Atom.cut 1 24 38) = false :=
    forceHead (sat_cut_left profile.values 1 24 38) (fun tail => stripKnown (tail) u89)
  have u875 : truth profile.values (Atom.cut 1 2 60) = false :=
    forceHead (sat_cut_left profile.values 1 2 60) (fun tail => stripKnown (tail) u67)
  have u874 : truth profile.values (Atom.cut 1 4 58) = false :=
    forceHead (sat_cut_left profile.values 1 4 58) (fun tail => stripKnown (tail) u69)
  have u872 : truth profile.values (Atom.cut 1 8 54) = false :=
    forceHead (sat_cut_left profile.values 1 8 54) (fun tail => stripKnown (tail) u73)
  have u868 : truth profile.values (Atom.cut 1 16 46) = false :=
    forceHead (sat_cut_left profile.values 1 16 46) (fun tail => stripKnown (tail) u81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 62) inv876) u861) u862) u863) u864) u865) u866) u867) u868) u869) u870) u871) u872) u873) u874) u875

theorem step7264 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 28), true), ((Atom.value 0 24), true), ((Atom.pool 0 30), false)] := by
  classical
  by_contra hfalse
  have inv29 : truth profile.values (Atom.value 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), true)) (List.Mem.head _) h)
  have inv25 : truth profile.values (Atom.value 0 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv292 : truth profile.values (Atom.pool 0 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 30), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 24 (by decide)) (fun tail => stripKnown (tail) inv25)
  have u285 : truth profile.values (Atom.cut 0 14 16) = false :=
    forceHead (sat_cut_right profile.values 0 14 16) (fun tail => stripKnown (tail) u17)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 24 (by decide)) (fun tail => stripKnown (tail) inv25)
  have u288 : truth profile.values (Atom.cut 0 8 22) = false :=
    forceHead (sat_cut_left profile.values 0 8 22) (fun tail => stripKnown (tail) u9)
  have u289 : truth profile.values (Atom.cut 0 6 24) = false :=
    forceHead (sat_cut_right profile.values 0 6 24) (fun tail => stripKnown (tail) inv25)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) inv29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) inv29)
  have u291 : truth profile.values (Atom.cut 0 2 28) = false :=
    forceHead (sat_cut_right profile.values 0 2 28) (fun tail => stripKnown (tail) inv29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u286 : truth profile.values (Atom.cut 0 12 18) = false :=
    forceHead (sat_cut_left profile.values 0 12 18) (fun tail => stripKnown (tail) u13)
  have u287 : truth profile.values (Atom.cut 0 10 20) = false :=
    forceHead (sat_cut_right profile.values 0 10 20) (fun tail => stripKnown (tail) u21)
  have u290 : truth profile.values (Atom.cut 0 4 26) = false :=
    forceHead (sat_cut_left profile.values 0 4 26) (fun tail => stripKnown (tail) u5)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 30) inv292) u285) u286) u287) u288) u289) u290) u291

theorem step7265 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 28), false), ((Atom.bad 1 34 35), true), ((Atom.bad 1 34 62), true), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv29 : truth profile.values (Atom.value 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), false)) (List.Mem.head _) h)
  have inv2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 35), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2059 : truth profile.values (Atom.bad 1 34 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 34 62), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u3104 : truth profile.values (Atom.bad 2 1 29) = false :=
    forceHead (sat_bad_pool profile.values 2 1 29) (fun tail => stripKnown (tail) u1000)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u3103 : truth profile.values (Atom.bad 2 1 35) = false :=
    forceHead (sat_bad_pool profile.values 2 1 35) (fun tail => stripKnown (tail) u1032)
  have u2877 : truth profile.values (Atom.bad 0 28 29) = false :=
    forceHead (sat_bad_own profile.values 0 28 29) (fun tail => stripKnown (tail) inv29)
  have u2878 : truth profile.values (Atom.bad 0 28 62) = false :=
    forceHead (sat_bad_own profile.values 0 28 62) (fun tail => stripKnown (tail) inv29)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 248) u2878) u2877) inv2059) inv2058) u3104) u3103

theorem step7274 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 26), true), ((Atom.pool 1 30), false), ((Atom.cut 1 2 28), true)] := by
  classical
  by_contra hfalse
  have inv91 : truth profile.values (Atom.value 1 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 26), true)) (List.Mem.head _) h)
  have inv650 : truth profile.values (Atom.pool 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 30), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv649 : truth profile.values (Atom.cut 1 2 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 2 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 26 (by decide)) (fun tail => stripKnown (tail) inv91)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 26 (by decide)) (fun tail => stripKnown (tail) inv91)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 24 26 (by decide)) (fun tail => stripKnown (tail) inv91)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_right profile.values 1 4 26) (fun tail => stripKnown (tail) inv91)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_left profile.values 1 10 20) (fun tail => stripKnown (tail) u75)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 18 (by decide)) (fun tail => stripKnown (tail) u83)
  have u644 : truth profile.values (Atom.cut 1 12 18) = false :=
    forceHead (sat_cut_right profile.values 1 12 18) (fun tail => stripKnown (tail) u83)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_right profile.values 1 6 24) (fun tail => stripKnown (tail) u89)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_right profile.values 1 14 16) (fun tail => stripKnown (tail) u81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 30) inv650) u643) u644) u645) u646) u647) u648) inv649

theorem step7276 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), true), ((Atom.pool 1 28), false)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), true)) (List.Mem.head _) h)
  have inv634 : truth profile.values (Atom.pool 1 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 28), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_right profile.values 1 4 24) (fun tail => stripKnown (tail) inv89)
  have u632 : truth profile.values (Atom.cut 1 8 20) = false :=
    forceHead (sat_cut_left profile.values 1 8 20) (fun tail => stripKnown (tail) u73)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 28) inv634) u631) u632) u633

theorem step7277 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 28), false), ((Atom.value 2 32), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv29 : truth profile.values (Atom.value 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), false)) (List.Mem.head _) h)
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) inv161) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 35 (by decide)) u162) (fun tail => tail)
  have u180 : truth profile.values (Atom.value 2 51) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 35 51 (by decide)) u164) (fun tail => tail)
  have u3192 : truth profile.values (Atom.bad 2 51 63) = false :=
    forceHead (sat_bad_own profile.values 2 51 63) (fun tail => stripKnown (tail) u180)
  have u168 : truth profile.values (Atom.value 2 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 35 39 (by decide)) u164) (fun tail => tail)
  have u3228 : truth profile.values (Atom.bad 2 39 63) = false :=
    forceHead (sat_bad_own profile.values 2 39 63) (fun tail => stripKnown (tail) u168)
  have u165 : truth profile.values (Atom.value 2 36) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 36 (by decide)) inv161) (fun tail => tail)
  have u181 : truth profile.values (Atom.value 2 52) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 36 52 (by decide)) u165) (fun tail => tail)
  have u1583 : truth profile.values (Atom.bad 2 52 60) = false :=
    forceHead (sat_bad_own profile.values 2 52 60) (fun tail => stripKnown (tail) u181)
  have u1582 : truth profile.values (Atom.bad 2 52 55) = false :=
    forceHead (sat_bad_own profile.values 2 52 55) (fun tail => stripKnown (tail) u181)
  have u166 : truth profile.values (Atom.value 2 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 37 (by decide)) u162) (fun tail => tail)
  have u3158 : truth profile.values (Atom.bad 2 37 61) = false :=
    forceHead (sat_bad_own profile.values 2 37 61) (fun tail => stripKnown (tail) u166)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = false :=
    forceHead (sat_bad_own profile.values 2 35 63) (fun tail => stripKnown (tail) u164)
  have u1571 : truth profile.values (Atom.bad 2 36 60) = false :=
    forceHead (sat_bad_own profile.values 2 36 60) (fun tail => stripKnown (tail) u165)
  have u3108 : truth profile.values (Atom.bad 2 33 61) = false :=
    forceHead (sat_bad_own profile.values 2 33 61) (fun tail => stripKnown (tail) u162)
  have u3083 : truth profile.values (Atom.bad 2 33 59) = false :=
    forceHead (sat_bad_own profile.values 2 33 59) (fun tail => stripKnown (tail) u162)
  have u3058 : truth profile.values (Atom.bad 2 33 57) = false :=
    forceHead (sat_bad_own profile.values 2 33 57) (fun tail => stripKnown (tail) u162)
  have u1688 : truth profile.values (Atom.bad 2 32 58) = false :=
    forceHead (sat_bad_own profile.values 2 32 58) (fun tail => stripKnown (tail) inv161)
  have u1322 : truth profile.values (Atom.bad 2 32 56) = false :=
    forceHead (sat_bad_own profile.values 2 32 56) (fun tail => stripKnown (tail) inv161)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u3157 : truth profile.values (Atom.bad 2 37 39) = false :=
    forceHead (sat_bad_pool profile.values 2 37 39) (fun tail => stripKnown (tail) u1050)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    forceHead (sat_bad_pool profile.values 2 5 39) (fun tail => stripKnown (tail) u1050)
  have u3057 : truth profile.values (Atom.bad 2 33 39) = false :=
    forceHead (sat_bad_pool profile.values 2 33 39) (fun tail => stripKnown (tail) u1050)
  have u3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    forceHead (sat_bad_pool profile.values 2 1 39) (fun tail => stripKnown (tail) u1050)
  have u1570 : truth profile.values (Atom.bad 2 36 39) = false :=
    forceHead (sat_bad_pool profile.values 2 36 39) (fun tail => stripKnown (tail) u1050)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = false :=
    forceHead (sat_bad_pool profile.values 2 4 39) (fun tail => stripKnown (tail) u1050)
  have u1321 : truth profile.values (Atom.bad 2 32 39) = false :=
    forceHead (sat_bad_pool profile.values 2 32 39) (fun tail => stripKnown (tail) u1050)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (sat_bad_pool profile.values 2 5 29) (fun tail => stripKnown (tail) u1000)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_pool profile.values 2 4 28) (fun tail => stripKnown (tail) u992)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) u130)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) u131)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_left profile.values 2 3 24) (fun tail => stripKnown (tail) u132)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (sat_cut_left profile.values 2 8 19) (fun tail => stripKnown (tail) u137)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (sat_cut_left profile.values 2 11 16) (fun tail => stripKnown (tail) u140)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_left profile.values 2 10 17) (fun tail => stripKnown (tail) u139)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (sat_pool profile.values 2 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u982) u983) u984) u985) u986) u987)
  have u3081 : truth profile.values (Atom.bad 2 1 27) = false :=
    forceHead (sat_bad_pool profile.values 2 1 27) (fun tail => stripKnown (tail) u988)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) u131)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (sat_cut_left profile.values 2 8 18) (fun tail => stripKnown (tail) u137)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_left profile.values 2 10 16) (fun tail => stripKnown (tail) u139)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (sat_pool profile.values 2 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u977) u978) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) u130)
  have u974 : truth profile.values (Atom.cut 2 8 17) = false :=
    forceHead (sat_cut_left profile.values 2 8 17) (fun tail => stripKnown (tail) u137)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (sat_cut_left profile.values 2 9 16) (fun tail => stripKnown (tail) u138)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (sat_pool profile.values 2 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u973) u974) u975)
  have u3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    forceHead (sat_bad_pool profile.values 2 1 25) (fun tail => stripKnown (tail) u976)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_left profile.values 2 5 32) (fun tail => stripKnown (tail) u134)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u3084 : truth profile.values (Atom.bad 2 33 37) = false :=
    forceHead (sat_bad_pool profile.values 2 33 37) (fun tail => stripKnown (tail) u1038)
  have u3082 : truth profile.values (Atom.bad 2 1 37) = false :=
    forceHead (sat_bad_pool profile.values 2 1 37) (fun tail => stripKnown (tail) u1038)
  have u1687 : truth profile.values (Atom.bad 2 32 37) = false :=
    forceHead (sat_bad_pool profile.values 2 32 37) (fun tail => stripKnown (tail) u1038)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u3107 : truth profile.values (Atom.bad 2 33 35) = false :=
    forceHead (sat_bad_pool profile.values 2 33 35) (fun tail => stripKnown (tail) u1032)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 29 (by decide)) inv29) (fun tail => tail)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 30 (by decide)) inv29) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) inv29)
  have u2875 : truth profile.values (Atom.bad 0 28 61) = false :=
    forceHead (sat_bad_own profile.values 0 28 61) (fun tail => stripKnown (tail) inv29)
  have u2876 : truth profile.values (Atom.bad 0 28 30) = false :=
    forceHead (sat_bad_own profile.values 0 28 30) (fun tail => stripKnown (tail) inv29)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 29 31 (by decide)) u30) (fun tail => tail)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) (fun tail => stripKnown (stripKnown (tail) u1434) u1433)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 244) u2376) (fun tail => stripKnown (stripKnown (tail) u1824) u1823)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) u99)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (sat_cut_right profile.values 1 2 33) (fun tail => stripKnown (tail) u98)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u565 : truth profile.values (Atom.cut 1 3 8) = false :=
    forceHead (sat_cut_left profile.values 1 3 8) (fun tail => stripKnown (tail) u68)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_left profile.values 1 3 32) (fun tail => stripKnown (tail) u68)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u566 : truth profile.values (Atom.cut 1 2 9) = false :=
    forceHead (sat_cut_left profile.values 1 2 9) (fun tail => stripKnown (tail) u67)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (sat_cut_left profile.values 1 2 28) (fun tail => stripKnown (tail) u67)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (sat_cut_left profile.values 1 2 49) (fun tail => stripKnown (tail) u67)
  have u567 : truth profile.values (Atom.cut 1 1 10) = false :=
    forceHead (sat_cut_left profile.values 1 1 10) (fun tail => stripKnown (tail) u66)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) u66)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u568 : truth profile.values (Atom.pool 1 11) = false :=
    forceHead (sat_pool profile.values 1 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u565) u566) u567)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) u763)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u2052 : truth profile.values (Atom.bad 1 2 35) = false :=
    forceHead (sat_bad_pool profile.values 1 2 35) (fun tail => stripKnown (tail) u674)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (sat_bad_pool profile.values 1 34 35) (fun tail => stripKnown (tail) u674)
  have u1580 : truth profile.values (Atom.bad 1 8 11) = false :=
    forceHead (sat_bad_pool profile.values 1 8 11) (fun tail => stripKnown (tail) u568)
  have u1584 : truth profile.values (Atom.bad 1 0 51) = false :=
    forceHead (sat_bad_pool profile.values 1 0 51) (fun tail => stripKnown (tail) u764)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) u2668) (fun tail => stripKnown (stripKnown (tail) u1606) u3182)
  have u2053 : truth profile.values (Atom.bad 1 2 30) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 491) u2876) u2875) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2052) u3108) u3107)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = true :=
    forceHead (stripKnown (stripKnown (step7265 profile) inv29) u2058) (fun tail => stripKnown (tail) inv144)
  have u634 : truth profile.values (Atom.pool 1 28) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 28) u1607) (fun tail => tail)
  have u650 : truth profile.values (Atom.pool 1 30) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 2 30) u2053) (fun tail => tail)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 34 62) u2059) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u96 : truth profile.values (Atom.value 1 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 30 31 (by decide)) u95) (fun tail => tail)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u2795 : truth profile.values (Atom.bad 1 31 63) = false :=
    forceHead (sat_bad_own profile.values 1 31 63) (fun tail => stripKnown (tail) u96)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) u1824)
  have u2794 : truth profile.values (Atom.bad 0 32 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 121) (fun tail => stripKnown (stripKnown (tail) u2795) u1271)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 63) u2794) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_right profile.values 0 4 33) (fun tail => stripKnown (tail) u34)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_right profile.values 0 6 33) (fun tail => stripKnown (tail) u34)
  have u428 : truth profile.values (Atom.cut 0 22 33) = false :=
    forceHead (sat_cut_right profile.values 0 22 33) (fun tail => stripKnown (tail) u34)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) u33)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) u33)
  have u427 : truth profile.values (Atom.cut 0 23 32) = false :=
    forceHead (sat_cut_right profile.values 0 23 32) (fun tail => stripKnown (tail) u33)
  have u209 : truth profile.values (Atom.cut 0 1 10) = false :=
    forceHead (sat_cut_left profile.values 0 1 10) (fun tail => stripKnown (tail) u2)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_left profile.values 0 1 38) (fun tail => stripKnown (tail) u2)
  have u441 : truth profile.values (Atom.cut 0 1 54) = false :=
    forceHead (sat_cut_left profile.values 0 1 54) (fun tail => stripKnown (tail) u2)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u1684 : truth profile.values (Atom.bad 0 5 37) = false :=
    forceHead (sat_bad_pool profile.values 0 5 37) (fun tail => stripKnown (tail) u322)
  have u2921 : truth profile.values (Atom.bad 0 36 37) = false :=
    forceHead (sat_bad_pool profile.values 0 36 37) (fun tail => stripKnown (tail) u322)
  have u2923 : truth profile.values (Atom.bad 0 4 37) = false :=
    forceHead (sat_bad_pool profile.values 0 4 37) (fun tail => stripKnown (tail) u322)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (step7274 profile) (fun tail => stripKnown (stripKnown (tail) u650) u649)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u1685 : truth profile.values (Atom.bad 1 26 31) = false :=
    forceHead (sat_bad_own profile.values 1 26 31) (fun tail => stripKnown (tail) u91)
  have u1686 : truth profile.values (Atom.bad 1 26 58) = false :=
    forceHead (sat_bad_own profile.values 1 26 58) (fun tail => stripKnown (tail) u91)
  have u1980 : truth profile.values (Atom.bad 1 26 59) = false :=
    forceHead (sat_bad_own profile.values 1 26 59) (fun tail => stripKnown (tail) u91)
  have u1981 : truth profile.values (Atom.bad 1 26 30) = false :=
    forceHead (sat_bad_own profile.values 1 26 30) (fun tail => stripKnown (tail) u91)
  have u1992 : truth profile.values (Atom.bad 1 26 27) = false :=
    forceHead (sat_bad_own profile.values 1 26 27) (fun tail => stripKnown (tail) u91)
  have u1993 : truth profile.values (Atom.bad 1 26 62) = false :=
    forceHead (sat_bad_own profile.values 1 26 62) (fun tail => stripKnown (tail) u91)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 111) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1676) u1677) u1678)
  have u1683 : truth profile.values (Atom.bad 0 5 31) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 597) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1684) u1685) u1686) u1687) u1688)
  have u2924 : truth profile.values (Atom.bad 0 4 30) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 599) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2923) u1981) u1980) u3084) u3083)
  have u2922 : truth profile.values (Atom.bad 0 36 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 113) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2921) u1993) u1992) u3082) u3081)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 63) u1675) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 5 31) u1683) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 4 30) u2924) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 62) u2922) (fun tail => tail)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (sat_cut_right profile.values 0 2 37) (fun tail => stripKnown (tail) u38)
  have u432 : truth profile.values (Atom.cut 0 18 37) = false :=
    forceHead (sat_cut_right profile.values 0 18 37) (fun tail => stripKnown (tail) u38)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_left profile.values 0 5 34) (fun tail => stripKnown (tail) u6)
  have u437 : truth profile.values (Atom.cut 0 5 50) = false :=
    forceHead (sat_cut_left profile.values 0 5 50) (fun tail => stripKnown (tail) u6)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) u5)
  have u438 : truth profile.values (Atom.cut 0 4 51) = false :=
    forceHead (sat_cut_left profile.values 0 4 51) (fun tail => stripKnown (tail) u5)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_right profile.values 0 3 36) (fun tail => stripKnown (tail) u37)
  have u431 : truth profile.values (Atom.cut 0 19 36) = false :=
    forceHead (sat_cut_right profile.values 0 19 36) (fun tail => stripKnown (tail) u37)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u1318 : truth profile.values (Atom.bad 0 7 39) = false :=
    forceHead (sat_bad_pool profile.values 0 7 39) (fun tail => stripKnown (tail) u334)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_pool profile.values 0 35 39) (fun tail => stripKnown (tail) u334)
  have u1505 : truth profile.values (Atom.bad 0 3 39) = false :=
    forceHead (sat_bad_pool profile.values 0 3 39) (fun tail => stripKnown (tail) u334)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_pool profile.values 0 38 39) (fun tail => stripKnown (tail) u334)
  have u2458 : truth profile.values (Atom.bad 0 6 39) = false :=
    forceHead (sat_bad_pool profile.values 0 6 39) (fun tail => stripKnown (tail) u334)
  have u2546 : truth profile.values (Atom.bad 0 34 39) = false :=
    forceHead (sat_bad_pool profile.values 0 34 39) (fun tail => stripKnown (tail) u334)
  have u2816 : truth profile.values (Atom.bad 0 0 39) = false :=
    forceHead (sat_bad_pool profile.values 0 0 39) (fun tail => stripKnown (tail) u334)
  have u2550 : truth profile.values (Atom.bad 0 2 39) = false :=
    forceHead (sat_bad_pool profile.values 0 2 39) (fun tail => stripKnown (tail) u334)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (step7276 profile) (fun tail => stripKnown (tail) u634)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u1319 : truth profile.values (Atom.bad 1 24 31) = false :=
    forceHead (sat_bad_own profile.values 1 24 31) (fun tail => stripKnown (tail) u89)
  have u1320 : truth profile.values (Atom.bad 1 24 56) = false :=
    forceHead (sat_bad_own profile.values 1 24 56) (fun tail => stripKnown (tail) u89)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u1568 : truth profile.values (Atom.bad 1 24 27) = false :=
    forceHead (sat_bad_own profile.values 1 24 27) (fun tail => stripKnown (tail) u89)
  have u1569 : truth profile.values (Atom.bad 1 24 60) = false :=
    forceHead (sat_bad_own profile.values 1 24 60) (fun tail => stripKnown (tail) u89)
  have u2111 : truth profile.values (Atom.bad 1 24 61) = false :=
    forceHead (sat_bad_own profile.values 1 24 61) (fun tail => stripKnown (tail) u89)
  have u2112 : truth profile.values (Atom.bad 1 24 26) = false :=
    forceHead (sat_bad_own profile.values 1 24 26) (fun tail => stripKnown (tail) u89)
  have u2119 : truth profile.values (Atom.bad 1 24 29) = false :=
    forceHead (sat_bad_own profile.values 1 24 29) (fun tail => stripKnown (tail) u89)
  have u2120 : truth profile.values (Atom.bad 1 24 58) = false :=
    forceHead (sat_bad_own profile.values 1 24 58) (fun tail => stripKnown (tail) u89)
  have u2319 : truth profile.values (Atom.bad 1 24 57) = false :=
    forceHead (sat_bad_own profile.values 1 24 57) (fun tail => stripKnown (tail) u89)
  have u2320 : truth profile.values (Atom.bad 1 24 30) = false :=
    forceHead (sat_bad_own profile.values 1 24 30) (fun tail => stripKnown (tail) u89)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (sat_bad_own profile.values 1 24 25) (fun tail => stripKnown (tail) u89)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = false :=
    forceHead (sat_bad_own profile.values 1 24 62) (fun tail => stripKnown (tail) u89)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 108) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1310) u1311) u1312)
  have u2817 : truth profile.values (Atom.bad 0 0 24) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 620) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2816) u1310) u3228)
  have u1317 : truth profile.values (Atom.bad 0 7 31) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 594) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1318) u1319) u1320) u1321) u1322)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 126) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1499) u1560) u1561) u1562) u1563)
  have u1506 : truth profile.values (Atom.bad 0 3 27) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 612) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1505) u1568) u1569) u1570) u1571)
  have u2551 : truth profile.values (Atom.bad 0 2 26) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 614) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2550) u2112) u2111) u3157) u3158)
  have u2547 : truth profile.values (Atom.bad 0 34 58) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 128) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2546) u2120) u2119) u3153) u3154)
  have u2459 : truth profile.values (Atom.bad 0 6 30) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 596) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2458) u2320) u2319) u3057) u3058)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 110) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2454) u2328) u2327) u3053) u3054)
  have u40 : truth profile.values (Atom.value 0 39) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 39 63) u1309) (fun tail => tail)
  have u256 : truth profile.values (Atom.pool 0 24) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 24) u2817) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 7 31) u1317) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 35 59) u1500) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 3 27) u1506) (fun tail => tail)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 2 26) u2551) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 58) u2547) (fun tail => tail)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 6 30) u2459) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 62) u2455) (fun tail => tail)
  have u434 : truth profile.values (Atom.cut 0 16 39) = false :=
    forceHead (sat_cut_right profile.values 0 16 39) (fun tail => stripKnown (tail) u40)
  have u255 : truth profile.values (Atom.cut 0 8 16) = true :=
    forceHead (stripKnown (sat_pool profile.values 0 24) u256) (fun tail => tail)
  have u435 : truth profile.values (Atom.cut 0 7 48) = false :=
    forceHead (sat_cut_left profile.values 0 7 48) (fun tail => stripKnown (tail) u8)
  have u430 : truth profile.values (Atom.cut 0 20 35) = false :=
    forceHead (sat_cut_right profile.values 0 20 35) (fun tail => stripKnown (tail) u36)
  have u207 : truth profile.values (Atom.cut 0 3 8) = false :=
    forceHead (sat_cut_left profile.values 0 3 8) (fun tail => stripKnown (tail) u4)
  have u439 : truth profile.values (Atom.cut 0 3 52) = false :=
    forceHead (sat_cut_left profile.values 0 3 52) (fun tail => stripKnown (tail) u4)
  have u208 : truth profile.values (Atom.cut 0 2 9) = false :=
    forceHead (sat_cut_left profile.values 0 2 9) (fun tail => stripKnown (tail) u3)
  have u440 : truth profile.values (Atom.cut 0 2 53) = false :=
    forceHead (sat_cut_left profile.values 0 2 53) (fun tail => stripKnown (tail) u3)
  have u429 : truth profile.values (Atom.cut 0 21 34) = false :=
    forceHead (sat_cut_right profile.values 0 21 34) (fun tail => stripKnown (tail) u35)
  have u436 : truth profile.values (Atom.cut 0 6 49) = false :=
    forceHead (sat_cut_left profile.values 0 6 49) (fun tail => stripKnown (tail) u7)
  have u433 : truth profile.values (Atom.cut 0 17 38) = false :=
    forceHead (sat_cut_right profile.values 0 17 38) (fun tail => stripKnown (tail) u39)
  have u9 : truth profile.values (Atom.value 0 8) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 0 8 16) u255) (fun tail => tail)
  have u210 : truth profile.values (Atom.pool 0 11) = false :=
    forceHead (sat_pool profile.values 0 11) (fun tail => stripKnown (stripKnown (stripKnown (tail) u207) u208) u209)
  have u442 : truth profile.values (Atom.pool 0 55) = false :=
    forceHead (sat_pool profile.values 0 55) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u427) u428) u429) u430) u431) u432) u433) u434) u435) u436) u437) u438) u439) u440) u441)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 8 12 (by decide)) u9) (fun tail => tail)
  have u1488 : truth profile.values (Atom.bad 0 3 11) = false :=
    forceHead (sat_bad_pool profile.values 0 3 11) (fun tail => stripKnown (tail) u210)
  have u1487 : truth profile.values (Atom.bad 0 3 55) = false :=
    forceHead (sat_bad_pool profile.values 0 3 55) (fun tail => stripKnown (tail) u442)
  have u2676 : truth profile.values (Atom.bad 0 12 63) = false :=
    forceHead (sat_bad_own profile.values 0 12 63) (fun tail => stripKnown (tail) u13)
  have u1581 : truth profile.values (Atom.bad 1 8 60) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 693) u1488) u1487) u1580) (fun tail => stripKnown (stripKnown (tail) u1582) u1583)
  have u1585 : truth profile.values (Atom.bad 1 0 12) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 656) u2676) (fun tail => stripKnown (stripKnown (tail) u1584) u3192)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 8 60) u1581) (fun tail => tail)
  have u570 : truth profile.values (Atom.pool 1 12) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 0 12) u1585) (fun tail => tail)
  have u569 : truth profile.values (Atom.cut 1 4 8) = false :=
    forceHead (sat_cut_right profile.values 1 4 8) (fun tail => stripKnown (tail) u73)
  exact stripKnown (stripKnown (sat_pool profile.values 1 12) u570) u569

theorem step7278 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), false), ((Atom.value 2 32), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), false)) (List.Mem.head _) h)
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7277 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv144)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u484 : truth profile.values (Atom.cut 0 8 52) = false :=
    forceHead (sat_cut_left profile.values 0 8 52) (fun tail => stripKnown (tail) u9)
  have u483 : truth profile.values (Atom.cut 0 12 48) = false :=
    forceHead (sat_cut_left profile.values 0 12 48) (fun tail => stripKnown (tail) u13)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u481 : truth profile.values (Atom.cut 0 20 40) = false :=
    forceHead (sat_cut_left profile.values 0 20 40) (fun tail => stripKnown (tail) u21)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u485 : truth profile.values (Atom.cut 0 4 56) = false :=
    forceHead (sat_cut_left profile.values 0 4 56) (fun tail => stripKnown (tail) u5)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u480 : truth profile.values (Atom.cut 0 24 36) = false :=
    forceHead (sat_cut_left profile.values 0 24 36) (fun tail => stripKnown (tail) u25)
  have u479 : truth profile.values (Atom.cut 0 28 32) = false :=
    forceHead (sat_cut_left profile.values 0 28 32) (fun tail => stripKnown (tail) u29)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u482 : truth profile.values (Atom.cut 0 16 44) = false :=
    forceHead (sat_cut_left profile.values 0 16 44) (fun tail => stripKnown (tail) u17)
  have u486 : truth profile.values (Atom.pool 0 60) = false :=
    forceHead (sat_pool profile.values 0 60) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u479) u480) u481) u482) u483) u484) u485)
  have u2747 : truth profile.values (Atom.bad 0 36 60) = false :=
    forceHead (sat_bad_pool profile.values 0 36 60) (fun tail => stripKnown (tail) u486)
  have u445 : truth profile.values (Atom.cut 0 8 48) = false :=
    forceHead (sat_cut_left profile.values 0 8 48) (fun tail => stripKnown (tail) u9)
  have u443 : truth profile.values (Atom.cut 0 24 32) = false :=
    forceHead (sat_cut_left profile.values 0 24 32) (fun tail => stripKnown (tail) u25)
  have u444 : truth profile.values (Atom.cut 0 16 40) = false :=
    forceHead (sat_cut_left profile.values 0 16 40) (fun tail => stripKnown (tail) u17)
  have u446 : truth profile.values (Atom.pool 0 56) = false :=
    forceHead (sat_pool profile.values 0 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u443) u444) u445)
  have u2815 : truth profile.values (Atom.bad 0 32 56) = false :=
    forceHead (sat_bad_pool profile.values 0 32 56) (fun tail => stripKnown (tail) u446)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_right profile.values 0 1 24) (fun tail => stripKnown (tail) u25)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (sat_cut_left profile.values 0 8 17) (fun tail => stripKnown (tail) u9)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (sat_cut_right profile.values 0 9 16) (fun tail => stripKnown (tail) u17)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (sat_pool profile.values 0 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u257) u258) u259)
  have u3008 : truth profile.values (Atom.bad 0 0 25) = false :=
    forceHead (sat_bad_pool profile.values 0 0 25) (fun tail => stripKnown (tail) u260)
  have u324 : truth profile.values (Atom.cut 0 4 34) = false :=
    forceHead (sat_cut_left profile.values 0 4 34) (fun tail => stripKnown (tail) u5)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 34 (by decide)) inv161) (fun tail => tail)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 34 38 (by decide)) u163) (fun tail => tail)
  have u2284 : truth profile.values (Atom.bad 2 38 63) = false :=
    forceHead (sat_bad_own profile.values 2 38 63) (fun tail => stripKnown (tail) u167)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u3226 : truth profile.values (Atom.bad 2 7 31) = false :=
    forceHead (sat_bad_pool profile.values 2 7 31) (fun tail => stripKnown (tail) u1024)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u3227 : truth profile.values (Atom.bad 2 7 39) = false :=
    forceHead (sat_bad_pool profile.values 2 7 39) (fun tail => stripKnown (tail) u1050)
  have u3199 : truth profile.values (Atom.bad 2 3 39) = false :=
    forceHead (sat_bad_pool profile.values 2 3 39) (fun tail => stripKnown (tail) u1050)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) u130)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) u131)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_left profile.values 2 3 24) (fun tail => stripKnown (tail) u132)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (sat_cut_left profile.values 2 8 19) (fun tail => stripKnown (tail) u137)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (sat_cut_left profile.values 2 11 16) (fun tail => stripKnown (tail) u140)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_left profile.values 2 10 17) (fun tail => stripKnown (tail) u139)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (sat_pool profile.values 2 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u982) u983) u984) u985) u986) u987)
  have u3200 : truth profile.values (Atom.bad 2 3 27) = false :=
    forceHead (sat_bad_pool profile.values 2 3 27) (fun tail => stripKnown (tail) u988)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 25 (by decide)) inv89) (fun tail => tail)
  have u1319 : truth profile.values (Atom.bad 1 24 31) = false :=
    forceHead (sat_bad_own profile.values 1 24 31) (fun tail => stripKnown (tail) inv89)
  have u1320 : truth profile.values (Atom.bad 1 24 56) = false :=
    forceHead (sat_bad_own profile.values 1 24 56) (fun tail => stripKnown (tail) inv89)
  have u1568 : truth profile.values (Atom.bad 1 24 27) = false :=
    forceHead (sat_bad_own profile.values 1 24 27) (fun tail => stripKnown (tail) inv89)
  have u1569 : truth profile.values (Atom.bad 1 24 60) = false :=
    forceHead (sat_bad_own profile.values 1 24 60) (fun tail => stripKnown (tail) inv89)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u2814 : truth profile.values (Atom.bad 0 32 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 134) u2815) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1320) u1319) u3227) u3226)
  have u2746 : truth profile.values (Atom.bad 0 36 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 116) u2747) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1569) u1568) u3199) u3200)
  have u3009 : truth profile.values (Atom.bad 0 0 38) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 619) u3008) (fun tail => stripKnown (stripKnown (tail) u2411) u2284)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 32 39) u2814) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 39) u2746) (fun tail => tail)
  have u326 : truth profile.values (Atom.pool 0 38) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 0 38) u3009) (fun tail => tail)
  have u323 : truth profile.values (Atom.cut 0 6 32) = false :=
    forceHead (sat_cut_right profile.values 0 6 32) (fun tail => stripKnown (tail) u33)
  have u325 : truth profile.values (Atom.cut 0 2 36) = false :=
    forceHead (sat_cut_right profile.values 0 2 36) (fun tail => stripKnown (tail) u37)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 38) u326) u323) u324) u325

theorem step7281 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 32), false), ((Atom.bad 1 24 25), true), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv33 : truth profile.values (Atom.value 0 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 32), false)) (List.Mem.head _) h)
  have inv2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 24 25), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    forceHead (sat_bad_pool profile.values 2 1 39) (fun tail => stripKnown (tail) u1050)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) u130)
  have u974 : truth profile.values (Atom.cut 2 8 17) = false :=
    forceHead (sat_cut_left profile.values 2 8 17) (fun tail => stripKnown (tail) u137)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (sat_cut_left profile.values 2 9 16) (fun tail => stripKnown (tail) u138)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (sat_pool profile.values 2 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u973) u974) u975)
  have u3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    forceHead (sat_bad_pool profile.values 2 1 25) (fun tail => stripKnown (tail) u976)
  have u34 : truth profile.values (Atom.value 0 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 33 (by decide)) inv33) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 32 34 (by decide)) inv33) (fun tail => tail)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = false :=
    forceHead (sat_bad_own profile.values 0 33 63) (fun tail => stripKnown (tail) u34)
  have u39 : truth profile.values (Atom.value 0 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 34 38 (by decide)) u35) (fun tail => tail)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 120) u1821) (fun tail => stripKnown (stripKnown (tail) u1823) u1824)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_own profile.values 0 38 39) (fun tail => stripKnown (tail) u39)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = false :=
    forceHead (sat_bad_own profile.values 0 38 62) (fun tail => stripKnown (tail) u39)
  have u95 : truth profile.values (Atom.value 1 30) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 30 63) u1822) (fun tail => tail)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 110) u2455) u2454) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv2327) u3053) u3054)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (step7246 profile) u95) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 1 24 62) u2328) u876

theorem step7282 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 32), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv161 : truth profile.values (Atom.value 2 32) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 32), false)) (List.Mem.head _) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u2087 : truth profile.values (Atom.bad 2 34 47) = false :=
    forceHead (sat_bad_pool profile.values 2 34 47) (fun tail => stripKnown (tail) u1104)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_left profile.values 2 2 44) (fun tail => stripKnown (tail) u131)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (sat_cut_left profile.values 2 14 32) (fun tail => stripKnown (tail) u143)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (sat_cut_left profile.values 2 8 38) (fun tail => stripKnown (tail) u137)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_left profile.values 2 10 36) (fun tail => stripKnown (tail) u139)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (sat_cut_left profile.values 2 12 34) (fun tail => stripKnown (tail) u141)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (sat_cut_left profile.values 2 4 42) (fun tail => stripKnown (tail) u133)
  have u1088 : truth profile.values (Atom.pool 2 46) = false :=
    forceHead (sat_pool profile.values 2 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1081) u1082) u1083) u1084) u1085) u1086) u1087)
  have u2318 : truth profile.values (Atom.bad 2 38 46) = false :=
    forceHead (sat_bad_pool profile.values 2 38 46) (fun tail => stripKnown (tail) u1088)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u2329 : truth profile.values (Atom.bad 2 38 39) = false :=
    forceHead (sat_bad_pool profile.values 2 38 39) (fun tail => stripKnown (tail) u1050)
  have u2121 : truth profile.values (Atom.bad 2 34 39) = false :=
    forceHead (sat_bad_pool profile.values 2 34 39) (fun tail => stripKnown (tail) u1050)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1832 : truth profile.values (Atom.bad 2 32 33) = false :=
    forceHead (sat_bad_pool profile.values 2 32 33) (fun tail => stripKnown (tail) u1026)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) u131)
  have u1058 : truth profile.values (Atom.cut 2 8 34) = false :=
    forceHead (sat_cut_left profile.values 2 8 34) (fun tail => stripKnown (tail) u137)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (sat_cut_left profile.values 2 10 32) (fun tail => stripKnown (tail) u139)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (sat_pool profile.values 2 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1057) u1058) u1059)
  have u2110 : truth profile.values (Atom.bad 2 34 42) = false :=
    forceHead (sat_bad_pool profile.values 2 34 42) (fun tail => stripKnown (tail) u1060)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) u131)
  have u1040 : truth profile.values (Atom.cut 2 4 34) = false :=
    forceHead (sat_cut_left profile.values 2 4 34) (fun tail => stripKnown (tail) u133)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (sat_cut_left profile.values 2 6 32) (fun tail => stripKnown (tail) u135)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (sat_pool profile.values 2 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1039) u1040) u1041)
  have u2178 : truth profile.values (Atom.bad 2 34 38) = false :=
    forceHead (sat_bad_pool profile.values 2 34 38) (fun tail => stripKnown (tail) u1042)
  have u162 : truth profile.values (Atom.value 2 33) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 33 (by decide)) inv161) (fun tail => tail)
  have u163 : truth profile.values (Atom.value 2 34) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 32 34 (by decide)) inv161) (fun tail => tail)
  have u1833 : truth profile.values (Atom.bad 2 32 62) = false :=
    forceHead (sat_bad_own profile.values 2 32 62) (fun tail => stripKnown (tail) inv161)
  have u170 : truth profile.values (Atom.value 2 41) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 33 41 (by decide)) u162) (fun tail => tail)
  have u3036 : truth profile.values (Atom.bad 2 33 63) = false :=
    forceHead (sat_bad_own profile.values 2 33 63) (fun tail => stripKnown (tail) u162)
  have u167 : truth profile.values (Atom.value 2 38) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 2 34 38 (by decide)) u163) (fun tail => tail)
  have u2076 : truth profile.values (Atom.bad 2 34 63) = false :=
    forceHead (sat_bad_own profile.values 2 34 63) (fun tail => stripKnown (tail) u163)
  have u2088 : truth profile.values (Atom.bad 2 34 50) = false :=
    forceHead (sat_bad_own profile.values 2 34 50) (fun tail => stripKnown (tail) u163)
  have u2109 : truth profile.values (Atom.bad 2 34 55) = false :=
    forceHead (sat_bad_own profile.values 2 34 55) (fun tail => stripKnown (tail) u163)
  have u2122 : truth profile.values (Atom.bad 2 34 58) = false :=
    forceHead (sat_bad_own profile.values 2 34 58) (fun tail => stripKnown (tail) u163)
  have u2177 : truth profile.values (Atom.bad 2 34 59) = false :=
    forceHead (sat_bad_own profile.values 2 34 59) (fun tail => stripKnown (tail) u163)
  have u3068 : truth profile.values (Atom.bad 2 41 63) = false :=
    forceHead (sat_bad_own profile.values 2 41 63) (fun tail => stripKnown (tail) u170)
  have u2317 : truth profile.values (Atom.bad 2 38 55) = false :=
    forceHead (sat_bad_own profile.values 2 38 55) (fun tail => stripKnown (tail) u167)
  have u2330 : truth profile.values (Atom.bad 2 38 62) = false :=
    forceHead (sat_bad_own profile.values 2 38 62) (fun tail => stripKnown (tail) u167)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7277 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv144)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_right profile.values 0 3 28) (fun tail => stripKnown (tail) u29)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (stripKnown (stripKnown (step7264 profile) u29) u25) (fun tail => tail)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_right profile.values 0 11 20) (fun tail => stripKnown (tail) u21)
  have u259 : truth profile.values (Atom.cut 0 1 24) = false :=
    forceHead (sat_cut_right profile.values 0 1 24) (fun tail => stripKnown (tail) u25)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (sat_cut_right profile.values 0 7 24) (fun tail => stripKnown (tail) u25)
  have u3031 : truth profile.values (Atom.bad 0 0 30) = false :=
    forceHead (sat_bad_pool profile.values 0 0 30) (fun tail => stripKnown (tail) u292)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u258 : truth profile.values (Atom.cut 0 8 17) = false :=
    forceHead (sat_cut_left profile.values 0 8 17) (fun tail => stripKnown (tail) u9)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (sat_cut_left profile.values 0 8 23) (fun tail => stripKnown (tail) u9)
  have u257 : truth profile.values (Atom.cut 0 9 16) = false :=
    forceHead (sat_cut_right profile.values 0 9 16) (fun tail => stripKnown (tail) u17)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (sat_cut_right profile.values 0 15 16) (fun tail => stripKnown (tail) u17)
  have u260 : truth profile.values (Atom.pool 0 25) = false :=
    forceHead (sat_pool profile.values 0 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u257) u258) u259)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u1859 : truth profile.values (Atom.bad 0 17 25) = false :=
    forceHead (sat_bad_pool profile.values 0 17 25) (fun tail => stripKnown (tail) u260)
  have u1895 : truth profile.values (Atom.bad 0 1 25) = false :=
    forceHead (sat_bad_pool profile.values 0 1 25) (fun tail => stripKnown (tail) u260)
  have u1650 : truth profile.values (Atom.bad 0 13 29) = false :=
    forceHead (sat_bad_pool profile.values 0 13 29) (fun tail => stripKnown (tail) u284)
  have u1714 : truth profile.values (Atom.bad 0 21 29) = false :=
    forceHead (sat_bad_pool profile.values 0 21 29) (fun tail => stripKnown (tail) u284)
  have u1750 : truth profile.values (Atom.bad 0 5 29) = false :=
    forceHead (sat_bad_pool profile.values 0 5 29) (fun tail => stripKnown (tail) u284)
  have u1913 : truth profile.values (Atom.bad 0 25 29) = false :=
    forceHead (sat_bad_pool profile.values 0 25 29) (fun tail => stripKnown (tail) u284)
  have u2954 : truth profile.values (Atom.bad 0 0 29) = false :=
    forceHead (sat_bad_pool profile.values 0 0 29) (fun tail => stripKnown (tail) u284)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step7278 profile) (fun tail => stripKnown (stripKnown (tail) inv161) inv144)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (sat_cut_right profile.values 1 1 24) (fun tail => stripKnown (tail) u89)
  have u639 : truth profile.values (Atom.cut 1 5 24) = false :=
    forceHead (sat_cut_right profile.values 1 5 24) (fun tail => stripKnown (tail) u89)
  have u659 : truth profile.values (Atom.cut 1 7 24) = false :=
    forceHead (sat_cut_right profile.values 1 7 24) (fun tail => stripKnown (tail) u89)
  have u814 : truth profile.values (Atom.cut 1 24 34) = false :=
    forceHead (sat_cut_left profile.values 1 24 34) (fun tail => stripKnown (tail) u89)
  have u601 : truth profile.values (Atom.cut 1 6 16) = false :=
    forceHead (sat_cut_right profile.values 1 6 16) (fun tail => stripKnown (tail) u81)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  have u635 : truth profile.values (Atom.cut 1 13 16) = false :=
    forceHead (sat_cut_right profile.values 1 13 16) (fun tail => stripKnown (tail) u81)
  have u651 : truth profile.values (Atom.cut 1 15 16) = false :=
    forceHead (sat_cut_right profile.values 1 15 16) (fun tail => stripKnown (tail) u81)
  have u754 : truth profile.values (Atom.cut 1 16 34) = false :=
    forceHead (sat_cut_left profile.values 1 16 34) (fun tail => stripKnown (tail) u81)
  have u816 : truth profile.values (Atom.cut 1 16 42) = false :=
    forceHead (sat_cut_left profile.values 1 16 42) (fun tail => stripKnown (tail) u81)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u638 : truth profile.values (Atom.cut 1 8 21) = false :=
    forceHead (sat_cut_left profile.values 1 8 21) (fun tail => stripKnown (tail) u73)
  have u658 : truth profile.values (Atom.cut 1 8 23) = false :=
    forceHead (sat_cut_left profile.values 1 8 23) (fun tail => stripKnown (tail) u73)
  have u696 : truth profile.values (Atom.cut 1 8 33) = false :=
    forceHead (sat_cut_left profile.values 1 8 33) (fun tail => stripKnown (tail) u73)
  have u700 : truth profile.values (Atom.cut 1 8 34) = false :=
    forceHead (sat_cut_left profile.values 1 8 34) (fun tail => stripKnown (tail) u73)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_left profile.values 1 8 38) (fun tail => stripKnown (tail) u73)
  have u818 : truth profile.values (Atom.cut 1 8 50) = false :=
    forceHead (sat_cut_left profile.values 1 8 50) (fun tail => stripKnown (tail) u73)
  have u618 : truth profile.values (Atom.pool 1 25) = false :=
    forceHead (sat_pool profile.values 1 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u615) u616) u617)
  have u2315 : truth profile.values (Atom.bad 1 8 25) = false :=
    forceHead (sat_bad_pool profile.values 1 8 25) (fun tail => stripKnown (tail) u618)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (sat_bad_pool profile.values 1 24 25) (fun tail => stripKnown (tail) u618)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u309 : truth profile.values (Atom.cut 0 1 32) = false :=
    forceHead (sat_cut_right profile.values 0 1 32) (fun tail => stripKnown (tail) u33)
  have u311 : truth profile.values (Atom.cut 0 2 32) = false :=
    forceHead (sat_cut_right profile.values 0 2 32) (fun tail => stripKnown (tail) u33)
  have u310 : truth profile.values (Atom.pool 0 33) = false :=
    forceHead (sat_pool profile.values 0 33) (fun tail => stripKnown (tail) u309)
  have u312 : truth profile.values (Atom.pool 0 34) = false :=
    forceHead (sat_pool profile.values 0 34) (fun tail => stripKnown (tail) u311)
  have u1829 : truth profile.values (Atom.bad 0 1 33) = false :=
    forceHead (sat_bad_pool profile.values 0 1 33) (fun tail => stripKnown (tail) u310)
  have u3030 : truth profile.values (Atom.bad 0 0 33) = false :=
    forceHead (sat_bad_pool profile.values 0 0 33) (fun tail => stripKnown (tail) u310)
  have u2955 : truth profile.values (Atom.bad 0 0 34) = false :=
    forceHead (sat_bad_pool profile.values 0 0 34) (fun tail => stripKnown (tail) u312)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 608) u3031) u3030) (fun tail => stripKnown (tail) u3036)
  have u2503 : truth profile.values (Atom.bad 1 29 63) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 610) u2954) u2955) (fun tail => stripKnown (tail) u2076)
  have u95 : truth profile.values (Atom.value 1 30) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 30 63) u1822) (fun tail => tail)
  have u94 : truth profile.values (Atom.value 1 29) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 29 63) u2503) (fun tail => tail)
  have u79 : truth profile.values (Atom.value 1 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 14 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u87 : truth profile.values (Atom.value 1 22) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 22 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 26 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u93 : truth profile.values (Atom.value 1 28) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 28 30 (by decide)) (fun tail => stripKnown (tail) u95)
  have u665 : truth profile.values (Atom.cut 1 1 30) = false :=
    forceHead (sat_cut_right profile.values 1 1 30) (fun tail => stripKnown (tail) u95)
  have u876 : truth profile.values (Atom.pool 1 62) = false :=
    forceHead (stripKnown (step7246 profile) u95) (fun tail => tail)
  have u78 : truth profile.values (Atom.value 1 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 13 29 (by decide)) (fun tail => stripKnown (tail) u94)
  have u86 : truth profile.values (Atom.value 1 21) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 21 29 (by decide)) (fun tail => stripKnown (tail) u94)
  have u90 : truth profile.values (Atom.value 1 25) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 25 29 (by decide)) (fun tail => stripKnown (tail) u94)
  have u664 : truth profile.values (Atom.cut 1 2 29) = false :=
    forceHead (sat_cut_right profile.values 1 2 29) (fun tail => stripKnown (tail) u94)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) u79)
  have u652 : truth profile.values (Atom.cut 1 14 17) = false :=
    forceHead (sat_cut_left profile.values 1 14 17) (fun tail => stripKnown (tail) u79)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (sat_cut_left profile.values 1 14 32) (fun tail => stripKnown (tail) u79)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 18 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 20 22 (by decide)) (fun tail => stripKnown (tail) u87)
  have u657 : truth profile.values (Atom.cut 1 9 22) = false :=
    forceHead (sat_cut_right profile.values 1 9 22) (fun tail => stripKnown (tail) u87)
  have u661 : truth profile.values (Atom.cut 1 5 26) = false :=
    forceHead (sat_cut_right profile.values 1 5 26) (fun tail => stripKnown (tail) u91)
  have u813 : truth profile.values (Atom.cut 1 26 32) = false :=
    forceHead (sat_cut_left profile.values 1 26 32) (fun tail => stripKnown (tail) u91)
  have u641 : truth profile.values (Atom.cut 1 1 28) = false :=
    forceHead (sat_cut_right profile.values 1 1 28) (fun tail => stripKnown (tail) u93)
  have u663 : truth profile.values (Atom.cut 1 3 28) = false :=
    forceHead (sat_cut_right profile.values 1 3 28) (fun tail => stripKnown (tail) u93)
  have u1831 : truth profile.values (Atom.bad 1 30 62) = false :=
    forceHead (sat_bad_pool profile.values 1 30 62) (fun tail => stripKnown (tail) u876)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = false :=
    forceHead (sat_bad_pool profile.values 1 24 62) (fun tail => stripKnown (tail) u876)
  have u70 : truth profile.values (Atom.value 1 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 5 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u74 : truth profile.values (Atom.value 1 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 9 13 (by decide)) (fun tail => stripKnown (tail) u78)
  have u653 : truth profile.values (Atom.cut 1 13 18) = false :=
    forceHead (sat_cut_left profile.values 1 13 18) (fun tail => stripKnown (tail) u78)
  have u656 : truth profile.values (Atom.cut 1 10 21) = false :=
    forceHead (sat_cut_right profile.values 1 10 21) (fun tail => stripKnown (tail) u86)
  have u640 : truth profile.values (Atom.cut 1 4 25) = false :=
    forceHead (sat_cut_right profile.values 1 4 25) (fun tail => stripKnown (tail) u90)
  have u660 : truth profile.values (Atom.cut 1 6 25) = false :=
    forceHead (sat_cut_right profile.values 1 6 25) (fun tail => stripKnown (tail) u90)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u681 : truth profile.values (Atom.cut 1 6 32) = false :=
    forceHead (sat_cut_left profile.values 1 6 32) (fun tail => stripKnown (tail) u71)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  have u699 : truth profile.values (Atom.cut 1 10 32) = false :=
    forceHead (sat_cut_left profile.values 1 10 32) (fun tail => stripKnown (tail) u75)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_left profile.values 1 10 36) (fun tail => stripKnown (tail) u75)
  have u817 : truth profile.values (Atom.cut 1 10 48) = false :=
    forceHead (sat_cut_left profile.values 1 10 48) (fun tail => stripKnown (tail) u75)
  have u636 : truth profile.values (Atom.cut 1 12 17) = false :=
    forceHead (sat_cut_left profile.values 1 12 17) (fun tail => stripKnown (tail) u77)
  have u654 : truth profile.values (Atom.cut 1 12 19) = false :=
    forceHead (sat_cut_left profile.values 1 12 19) (fun tail => stripKnown (tail) u77)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_left profile.values 1 12 34) (fun tail => stripKnown (tail) u77)
  have u602 : truth profile.values (Atom.cut 1 4 18) = false :=
    forceHead (sat_cut_right profile.values 1 4 18) (fun tail => stripKnown (tail) u83)
  have u753 : truth profile.values (Atom.cut 1 18 32) = false :=
    forceHead (sat_cut_left profile.values 1 18 32) (fun tail => stripKnown (tail) u83)
  have u815 : truth profile.values (Atom.cut 1 18 40) = false :=
    forceHead (sat_cut_left profile.values 1 18 40) (fun tail => stripKnown (tail) u83)
  have u603 : truth profile.values (Atom.cut 1 2 20) = false :=
    forceHead (sat_cut_right profile.values 1 2 20) (fun tail => stripKnown (tail) u85)
  have u637 : truth profile.values (Atom.cut 1 9 20) = false :=
    forceHead (sat_cut_right profile.values 1 9 20) (fun tail => stripKnown (tail) u85)
  have u655 : truth profile.values (Atom.cut 1 11 20) = false :=
    forceHead (sat_cut_right profile.values 1 11 20) (fun tail => stripKnown (tail) u85)
  have u1894 : truth profile.values (Atom.bad 0 1 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 618) u1895) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2327) u2328) u2329) u2330)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 5 (by decide)) (fun tail => stripKnown (tail) u70)
  have u695 : truth profile.values (Atom.cut 1 9 32) = false :=
    forceHead (sat_cut_left profile.values 1 9 32) (fun tail => stripKnown (tail) u74)
  have u669 : truth profile.values (Atom.cut 1 2 32) = false :=
    forceHead (sat_cut_left profile.values 1 2 32) (fun tail => stripKnown (tail) u67)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (sat_cut_left profile.values 1 2 36) (fun tail => stripKnown (tail) u67)
  have u701 : truth profile.values (Atom.cut 1 2 40) = false :=
    forceHead (sat_cut_left profile.values 1 2 40) (fun tail => stripKnown (tail) u67)
  have u729 : truth profile.values (Atom.cut 1 2 44) = false :=
    forceHead (sat_cut_left profile.values 1 2 44) (fun tail => stripKnown (tail) u67)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (sat_cut_left profile.values 1 2 48) (fun tail => stripKnown (tail) u67)
  have u819 : truth profile.values (Atom.cut 1 2 56) = false :=
    forceHead (sat_cut_left profile.values 1 2 56) (fun tail => stripKnown (tail) u67)
  have u662 : truth profile.values (Atom.cut 1 4 27) = false :=
    forceHead (sat_cut_left profile.values 1 4 27) (fun tail => stripKnown (tail) u69)
  have u682 : truth profile.values (Atom.cut 1 4 34) = false :=
    forceHead (sat_cut_left profile.values 1 4 34) (fun tail => stripKnown (tail) u69)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (sat_pool profile.values 1 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u723) u724) u725) u726) u727) u728) u729)
  have u820 : truth profile.values (Atom.pool 1 58) = false :=
    forceHead (sat_pool profile.values 1 58) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u813) u814) u815) u816) u817) u818) u819)
  have u642 : truth profile.values (Atom.pool 1 29) = false :=
    forceHead (sat_pool profile.values 1 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u635) u636) u637) u638) u639) u640) u641)
  have u604 : truth profile.values (Atom.pool 1 22) = false :=
    forceHead (sat_pool profile.values 1 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u601) u602) u603)
  have u666 : truth profile.values (Atom.pool 1 31) = false :=
    forceHead (sat_pool profile.values 1 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u651) u652) u653) u654) u655) u656) u657) u658) u659) u660) u661) u662) u663) u664) u665)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 1 39) u1894) (fun tail => tail)
  have u697 : truth profile.values (Atom.cut 1 1 40) = false :=
    forceHead (sat_cut_left profile.values 1 1 40) (fun tail => stripKnown (tail) u66)
  have u698 : truth profile.values (Atom.pool 1 41) = false :=
    forceHead (sat_pool profile.values 1 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u695) u696) u697)
  have u670 : truth profile.values (Atom.pool 1 34) = false :=
    forceHead (sat_pool profile.values 1 34) (fun tail => stripKnown (tail) u669)
  have u702 : truth profile.values (Atom.pool 1 42) = false :=
    forceHead (sat_pool profile.values 1 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u699) u700) u701)
  have u756 : truth profile.values (Atom.pool 1 50) = false :=
    forceHead (sat_pool profile.values 1 50) (fun tail => stripKnown (stripKnown (stripKnown (tail) u753) u754) u755)
  have u684 : truth profile.values (Atom.pool 1 38) = false :=
    forceHead (sat_pool profile.values 1 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u681) u682) u683)
  have u2316 : truth profile.values (Atom.bad 1 8 46) = false :=
    forceHead (sat_bad_pool profile.values 1 8 46) (fun tail => stripKnown (tail) u730)
  have u2120 : truth profile.values (Atom.bad 1 24 58) = false :=
    forceHead (sat_bad_pool profile.values 1 24 58) (fun tail => stripKnown (tail) u820)
  have u2074 : truth profile.values (Atom.bad 1 0 29) = false :=
    forceHead (sat_bad_pool profile.values 1 0 29) (fun tail => stripKnown (tail) u642)
  have u2085 : truth profile.values (Atom.bad 1 16 29) = false :=
    forceHead (sat_bad_pool profile.values 1 16 29) (fun tail => stripKnown (tail) u642)
  have u2107 : truth profile.values (Atom.bad 1 8 29) = false :=
    forceHead (sat_bad_pool profile.values 1 8 29) (fun tail => stripKnown (tail) u642)
  have u2119 : truth profile.values (Atom.bad 1 24 29) = false :=
    forceHead (sat_bad_pool profile.values 1 24 29) (fun tail => stripKnown (tail) u642)
  have u2175 : truth profile.values (Atom.bad 1 4 29) = false :=
    forceHead (sat_bad_pool profile.values 1 4 29) (fun tail => stripKnown (tail) u642)
  have u2298 : truth profile.values (Atom.bad 1 0 22) = false :=
    forceHead (sat_bad_pool profile.values 1 0 22) (fun tail => stripKnown (tail) u604)
  have u1830 : truth profile.values (Atom.bad 1 30 31) = false :=
    forceHead (sat_bad_pool profile.values 1 30 31) (fun tail => stripKnown (tail) u666)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u2297 : truth profile.values (Atom.bad 1 0 41) = false :=
    forceHead (sat_bad_pool profile.values 1 0 41) (fun tail => stripKnown (tail) u698)
  have u2075 : truth profile.values (Atom.bad 1 0 34) = false :=
    forceHead (sat_bad_pool profile.values 1 0 34) (fun tail => stripKnown (tail) u670)
  have u2108 : truth profile.values (Atom.bad 1 8 42) = false :=
    forceHead (sat_bad_pool profile.values 1 8 42) (fun tail => stripKnown (tail) u702)
  have u2086 : truth profile.values (Atom.bad 1 16 50) = false :=
    forceHead (sat_bad_pool profile.values 1 16 50) (fun tail => stripKnown (tail) u756)
  have u2176 : truth profile.values (Atom.bad 1 4 38) = false :=
    forceHead (sat_bad_pool profile.values 1 4 38) (fun tail => stripKnown (tail) u684)
  have u1858 : truth profile.values (Atom.bad 0 17 55) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 537) u1859) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2315) u2316) u2317) u2318)
  have u1749 : truth profile.values (Atom.bad 0 5 39) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 600) u1750) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2119) u2120) u2121) u2122)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 492) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2074) u2075) u2076)
  have u1649 : truth profile.values (Atom.bad 0 13 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 573) u1650) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2085) u2086) u2087) u2088)
  have u1713 : truth profile.values (Atom.bad 0 21 55) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 519) u1714) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2107) u2108) u2109) u2110)
  have u1912 : truth profile.values (Atom.bad 0 25 59) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 501) u1913) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2175) u2176) u2177) u2178)
  have u2404 : truth profile.values (Atom.bad 0 22 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 542) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2298) u2297) u3068)
  have u1828 : truth profile.values (Atom.bad 0 1 31) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 606) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1829) u1830) u1831) u1832) u1833)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 17 55) u1858) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 5 39) u1749) (fun tail => tail)
  have u30 : truth profile.values (Atom.value 0 29) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 29 63) u1619) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 13 47) u1649) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 21 55) u1713) (fun tail => tail)
  have u26 : truth profile.values (Atom.value 0 25) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 25 59) u1912) (fun tail => tail)
  have u23 : truth profile.values (Atom.value 0 22) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 22 63) u2404) (fun tail => tail)
  have u308 : truth profile.values (Atom.pool 0 31) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 1 31) u1828) (fun tail => tail)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_right profile.values 0 14 17) (fun tail => stripKnown (tail) u18)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (sat_cut_left profile.values 0 5 26) (fun tail => stripKnown (tail) u6)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (sat_cut_right profile.values 0 2 29) (fun tail => stripKnown (tail) u30)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (sat_cut_left profile.values 0 13 18) (fun tail => stripKnown (tail) u14)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (sat_cut_right profile.values 0 10 21) (fun tail => stripKnown (tail) u22)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_right profile.values 0 6 25) (fun tail => stripKnown (tail) u26)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_right profile.values 0 9 22) (fun tail => stripKnown (tail) u23)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 31) u308) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307

theorem step7286 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 28), true), ((Atom.pool 0 30), false)] := by
  classical
  by_contra hfalse
  have inv29 : truth profile.values (Atom.value 0 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), true)) (List.Mem.head _) h)
  have inv292 : truth profile.values (Atom.pool 0 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 30), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) inv29)
  exact stripKnown (stripKnown (stripKnown (step7264 profile) inv29) u25) inv292

theorem step7288 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 24 25), false)] := by
  classical
  by_contra hfalse
  have inv2327 : truth profile.values (Atom.bad 1 24 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 24 25), false)) (List.Mem.head _) h)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 25) inv2327) (fun tail => tail)
  have u618 : truth profile.values (Atom.pool 1 25) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 24 25) inv2327) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (sat_cut_right profile.values 1 1 24) (fun tail => stripKnown (tail) u89)
  have u616 : truth profile.values (Atom.cut 1 8 17) = false :=
    forceHead (sat_cut_left profile.values 1 8 17) (fun tail => stripKnown (tail) u73)
  have u615 : truth profile.values (Atom.cut 1 9 16) = false :=
    forceHead (sat_cut_right profile.values 1 9 16) (fun tail => stripKnown (tail) u81)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 25) u618) u615) u616) u617

theorem step7289 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 20), true), ((Atom.value 1 24), true), ((Atom.bad 0 20 52), true), ((Atom.bad 0 44 45), true), ((Atom.bad 0 12 44), true), ((Atom.pool 1 30), false), ((Atom.cut 0 4 56), true), ((Atom.value 0 28), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv85 : truth profile.values (Atom.value 1 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 20), true)) (List.Mem.head _) h)
  have inv89 : truth profile.values (Atom.value 1 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2699 : truth profile.values (Atom.bad 0 20 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 20 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2885 : truth profile.values (Atom.bad 0 44 45) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 44 45), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2679 : truth profile.values (Atom.bad 0 12 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 12 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv650 : truth profile.values (Atom.pool 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 30), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv485 : truth profile.values (Atom.cut 0 4 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv29 : truth profile.values (Atom.value 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) u131)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (sat_cut_left profile.values 2 3 48) (fun tail => stripKnown (tail) u132)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7282 profile) (fun tail => stripKnown (tail) inv144)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (sat_cut_right profile.values 2 19 32) (fun tail => stripKnown (tail) u161)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 29 (by decide)) inv29) (fun tail => tail)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) u99)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 30 (by decide)) inv29) (fun tail => tail)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 244) u2376) (fun tail => stripKnown (stripKnown (tail) u1824) u1823)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (sat_cut_right profile.values 1 2 33) (fun tail => stripKnown (tail) u98)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) inv29)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) (fun tail => stripKnown (stripKnown (tail) u1434) u1433)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_left profile.values 1 3 32) (fun tail => stripKnown (tail) u68)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) inv89) (fun tail => tail)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) u2668) u1607) u1606) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 35 63) u3182) (fun tail => tail)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 33 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (sat_cut_right profile.values 2 16 35) (fun tail => stripKnown (tail) u164)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u3191 : truth profile.values (Atom.bad 2 19 51) = false :=
    forceHead (sat_bad_pool profile.values 2 19 51) (fun tail => stripKnown (tail) u1122)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) u81)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_right profile.values 1 14 16) (fun tail => stripKnown (tail) u81)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) inv89)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_left profile.values 1 8 36) (fun tail => stripKnown (tail) u73)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_right profile.values 1 6 24) (fun tail => stripKnown (tail) inv89)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_left profile.values 2 5 32) (fun tail => stripKnown (tail) u134)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u3082 : truth profile.values (Atom.bad 2 1 37) = false :=
    forceHead (sat_bad_pool profile.values 2 1 37) (fun tail => stripKnown (tail) u1038)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) u130)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) u131)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_left profile.values 2 3 24) (fun tail => stripKnown (tail) u132)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (sat_cut_left profile.values 2 8 19) (fun tail => stripKnown (tail) u137)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (sat_cut_left profile.values 2 11 16) (fun tail => stripKnown (tail) u140)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_left profile.values 2 10 17) (fun tail => stripKnown (tail) u139)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (sat_pool profile.values 2 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u982) u983) u984) u985) u986) u987)
  have u3081 : truth profile.values (Atom.bad 2 1 27) = false :=
    forceHead (sat_bad_pool profile.values 2 1 27) (fun tail => stripKnown (tail) u988)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (sat_cut_left profile.values 1 2 28) (fun tail => stripKnown (tail) u67)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (step7274 profile) (fun tail => stripKnown (stripKnown (tail) inv650) u649)
  have u1992 : truth profile.values (Atom.bad 1 26 27) = false :=
    forceHead (sat_bad_own profile.values 1 26 27) (fun tail => stripKnown (tail) u91)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) u33)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (sat_bad_pool profile.values 1 34 35) (fun tail => stripKnown (tail) u674)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = true :=
    forceHead (stripKnown (stripKnown (step7265 profile) inv29) u2058) (fun tail => stripKnown (tail) inv144)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 34 62) u2059) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) u1824)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_right profile.values 0 4 33) (fun tail => stripKnown (tail) u34)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2921 : truth profile.values (Atom.bad 0 36 37) = false :=
    forceHead (sat_bad_pool profile.values 0 36 37) (fun tail => stripKnown (tail) u322)
  have u1993 : truth profile.values (Atom.bad 1 26 62) = false :=
    forceHead (sat_bad_own profile.values 1 26 62) (fun tail => stripKnown (tail) u91)
  have u2922 : truth profile.values (Atom.bad 0 36 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 113) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2921) u1993) u1992) u3082) u3081)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 62) u2922) (fun tail => tail)
  have u480 : truth profile.values (Atom.cut 0 24 36) = false :=
    forceHead (sat_cut_right profile.values 0 24 36) (fun tail => stripKnown (tail) u37)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_right profile.values 0 2 33) (fun tail => stripKnown (tail) u34)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2867 : truth profile.values (Atom.bad 0 32 35) = false :=
    forceHead (sat_bad_pool profile.values 0 32 35) (fun tail => stripKnown (tail) u316)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u593 : truth profile.values (Atom.cut 1 1 18) = false :=
    forceHead (sat_cut_left profile.values 1 1 18) (fun tail => stripKnown (tail) u66)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_left profile.values 1 3 16) (fun tail => stripKnown (tail) u68)
  have u592 : truth profile.values (Atom.cut 1 2 17) = false :=
    forceHead (sat_cut_left profile.values 1 2 17) (fun tail => stripKnown (tail) u67)
  have u594 : truth profile.values (Atom.pool 1 19) = false :=
    forceHead (sat_pool profile.values 1 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u591) u592) u593)
  have u2046 : truth profile.values (Atom.bad 1 18 19) = false :=
    forceHead (sat_bad_pool profile.values 1 18 19) (fun tail => stripKnown (tail) u594)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) u66)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (sat_cut_left profile.values 1 2 49) (fun tail => stripKnown (tail) u67)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 29 31 (by decide)) u30) (fun tail => tail)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) u763)
  have u1587 : truth profile.values (Atom.bad 1 32 51) = false :=
    forceHead (sat_bad_pool profile.values 1 32 51) (fun tail => stripKnown (tail) u764)
  have u709 : truth profile.values (Atom.cut 1 1 42) = false :=
    forceHead (sat_cut_left profile.values 1 1 42) (fun tail => stripKnown (tail) u66)
  have u708 : truth profile.values (Atom.cut 1 2 41) = false :=
    forceHead (sat_cut_left profile.values 1 2 41) (fun tail => stripKnown (tail) u67)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_right profile.values 1 8 35) (fun tail => stripKnown (tail) u100)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (sat_cut_right profile.values 1 11 32) (fun tail => stripKnown (tail) u97)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (sat_pool profile.values 1 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u703) u704) u705) u706) u707) u708) u709)
  have u1541 : truth profile.values (Atom.bad 1 32 43) = false :=
    forceHead (sat_bad_pool profile.values 1 32 43) (fun tail => stripKnown (tail) u710)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (sat_cut_right profile.values 1 20 32) (fun tail => stripKnown (tail) u97)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (sat_cut_right profile.values 1 12 32) (fun tail => stripKnown (tail) u97)
  have u479 : truth profile.values (Atom.cut 0 28 32) = false :=
    forceHead (sat_cut_right profile.values 0 28 32) (fun tail => stripKnown (tail) u33)
  have u3212 : truth profile.values (Atom.bad 2 11 31) = false :=
    forceHead (sat_bad_pool profile.values 2 11 31) (fun tail => stripKnown (tail) u1024)
  have u3190 : truth profile.values (Atom.bad 2 19 31) = false :=
    forceHead (sat_bad_pool profile.values 2 19 31) (fun tail => stripKnown (tail) u1024)
  have u3180 : truth profile.values (Atom.bad 2 3 31) = false :=
    forceHead (sat_bad_pool profile.values 2 3 31) (fun tail => stripKnown (tail) u1024)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) u130)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (sat_cut_left profile.values 2 13 32) (fun tail => stripKnown (tail) u142)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u1076 : truth profile.values (Atom.cut 2 8 37) = false :=
    forceHead (sat_cut_left profile.values 2 8 37) (fun tail => stripKnown (tail) u137)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_left profile.values 2 9 36) (fun tail => stripKnown (tail) u138)
  have u1074 : truth profile.values (Atom.cut 2 12 33) = false :=
    forceHead (sat_cut_left profile.values 2 12 33) (fun tail => stripKnown (tail) u141)
  have u1078 : truth profile.values (Atom.cut 2 4 41) = false :=
    forceHead (sat_cut_left profile.values 2 4 41) (fun tail => stripKnown (tail) u133)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (sat_pool profile.values 2 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1073) u1074) u1075) u1076) u1077) u1078) u1079)
  have u3100 : truth profile.values (Atom.bad 2 1 45) = false :=
    forceHead (sat_bad_pool profile.values 2 1 45) (fun tail => stripKnown (tail) u1080)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) u130)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (sat_cut_left profile.values 2 11 32) (fun tail => stripKnown (tail) u140)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_left profile.values 2 3 40) (fun tail => stripKnown (tail) u132)
  have u1064 : truth profile.values (Atom.cut 2 8 35) = false :=
    forceHead (sat_cut_left profile.values 2 8 35) (fun tail => stripKnown (tail) u137)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_left profile.values 2 9 34) (fun tail => stripKnown (tail) u138)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_left profile.values 2 10 33) (fun tail => stripKnown (tail) u139)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) u131)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (sat_pool profile.values 2 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1061) u1062) u1063) u1064) u1065) u1066) u1067)
  have u3213 : truth profile.values (Atom.bad 2 11 43) = false :=
    forceHead (sat_bad_pool profile.values 2 11 43) (fun tail => stripKnown (tail) u1068)
  have u951 : truth profile.values (Atom.cut 2 1 18) = false :=
    forceHead (sat_cut_left profile.values 2 1 18) (fun tail => stripKnown (tail) u130)
  have u949 : truth profile.values (Atom.cut 2 3 16) = false :=
    forceHead (sat_cut_left profile.values 2 3 16) (fun tail => stripKnown (tail) u132)
  have u950 : truth profile.values (Atom.cut 2 2 17) = false :=
    forceHead (sat_cut_left profile.values 2 2 17) (fun tail => stripKnown (tail) u131)
  have u952 : truth profile.values (Atom.pool 2 19) = false :=
    forceHead (sat_pool profile.values 2 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u949) u950) u951)
  have u3099 : truth profile.values (Atom.bad 2 1 19) = false :=
    forceHead (sat_bad_pool profile.values 2 1 19) (fun tail => stripKnown (tail) u952)
  have u3181 : truth profile.values (Atom.bad 2 3 35) = false :=
    forceHead (sat_bad_pool profile.values 2 3 35) (fun tail => stripKnown (tail) u1032)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 20 (by decide)) (fun tail => stripKnown (tail) inv85)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_right profile.values 1 10 20) (fun tail => stripKnown (tail) inv85)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_left profile.values 1 4 26) (fun tail => stripKnown (tail) u69)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_left profile.values 1 4 40) (fun tail => stripKnown (tail) u69)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_left profile.values 1 4 48) (fun tail => stripKnown (tail) u69)
  have u644 : truth profile.values (Atom.cut 1 12 18) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 1 30) inv650) u643) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u645) u646) u647) u648) u649)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u765) u766) u767)
  have u77 : truth profile.values (Atom.value 1 12) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 12 18) u644) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 12 18) u644) (fun tail => tail)
  have u1588 : truth profile.values (Atom.bad 1 32 44) = false :=
    forceHead (sat_bad_pool profile.values 1 32 44) (fun tail => stripKnown (tail) u714)
  have u1542 : truth profile.values (Atom.bad 1 32 52) = false :=
    forceHead (sat_bad_pool profile.values 1 32 52) (fun tail => stripKnown (tail) u768)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 12 28 (by decide)) u77) (fun tail => tail)
  have u2047 : truth profile.values (Atom.bad 1 18 62) = false :=
    forceHead (sat_bad_own profile.values 1 18 62) (fun tail => stripKnown (tail) u83)
  have u2678 : truth profile.values (Atom.bad 0 12 31) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 413) inv2679) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1588) u1587) u3190) u3191)
  have u2698 : truth profile.values (Atom.bad 0 20 31) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 305) inv2699) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1542) u1541) u3212) u3213)
  have u1441 : truth profile.values (Atom.bad 1 28 31) = false :=
    forceHead (sat_bad_own profile.values 1 28 31) (fun tail => stripKnown (tail) u93)
  have u1442 : truth profile.values (Atom.bad 1 28 60) = false :=
    forceHead (sat_bad_own profile.values 1 28 60) (fun tail => stripKnown (tail) u93)
  have u2886 : truth profile.values (Atom.bad 0 44 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 86) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) inv2885) u2047) u2046) u3100) u3099)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 12 31) u2678) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 20 31) u2698) (fun tail => tail)
  have u2868 : truth profile.values (Atom.bad 0 32 60) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 125) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2867) u1442) u1441) u3181) u3180)
  have u45 : truth profile.values (Atom.value 0 44) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 44 62) u2886) (fun tail => tail)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u483 : truth profile.values (Atom.cut 0 12 48) = false :=
    forceHead (sat_cut_left profile.values 0 12 48) (fun tail => stripKnown (tail) u13)
  have u481 : truth profile.values (Atom.cut 0 20 40) = false :=
    forceHead (sat_cut_left profile.values 0 20 40) (fun tail => stripKnown (tail) u21)
  have u486 : truth profile.values (Atom.pool 0 60) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 32 60) u2868) (fun tail => tail)
  have u482 : truth profile.values (Atom.cut 0 16 44) = false :=
    forceHead (sat_cut_right profile.values 0 16 44) (fun tail => stripKnown (tail) u45)
  have u484 : truth profile.values (Atom.cut 0 8 52) = false :=
    forceHead (sat_cut_left profile.values 0 8 52) (fun tail => stripKnown (tail) u9)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 60) u486) u479) u480) u481) u482) u483) u484) inv485

theorem step7290 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 20), false), ((Atom.bad 0 32 52), true), ((Atom.value 0 33), true), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv85 : truth profile.values (Atom.value 1 20) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 20), false)) (List.Mem.head _) h)
  have inv2850 : truth profile.values (Atom.bad 0 32 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 32 52), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u337 : truth profile.values (Atom.cut 0 9 32) = false :=
    forceHead (sat_cut_right profile.values 0 9 32) (fun tail => stripKnown (tail) u33)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u339 : truth profile.values (Atom.cut 0 1 40) = false :=
    forceHead (sat_cut_left profile.values 0 1 40) (fun tail => stripKnown (tail) u2)
  have u338 : truth profile.values (Atom.cut 0 8 33) = false :=
    forceHead (sat_cut_right profile.values 0 8 33) (fun tail => stripKnown (tail) inv34)
  have u340 : truth profile.values (Atom.pool 0 41) = false :=
    forceHead (sat_pool profile.values 0 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u337) u338) u339)
  have u2992 : truth profile.values (Atom.bad 0 40 41) = false :=
    forceHead (sat_bad_pool profile.values 0 40 41) (fun tail => stripKnown (tail) u340)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_right profile.values 0 2 33) (fun tail => stripKnown (tail) inv34)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2654 : truth profile.values (Atom.bad 0 34 35) = false :=
    forceHead (sat_bad_pool profile.values 0 34 35) (fun tail => stripKnown (tail) u316)
  have u351 : truth profile.values (Atom.cut 0 1 42) = false :=
    forceHead (sat_cut_left profile.values 0 1 42) (fun tail => stripKnown (tail) u2)
  have u346 : truth profile.values (Atom.cut 0 10 33) = false :=
    forceHead (sat_cut_right profile.values 0 10 33) (fun tail => stripKnown (tail) inv34)
  have u345 : truth profile.values (Atom.cut 0 11 32) = false :=
    forceHead (sat_cut_right profile.values 0 11 32) (fun tail => stripKnown (tail) u33)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u3212 : truth profile.values (Atom.bad 2 11 31) = false :=
    forceHead (sat_bad_pool profile.values 2 11 31) (fun tail => stripKnown (tail) u1024)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) u130)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) u131)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (sat_cut_left profile.values 2 7 16) (fun tail => stripKnown (tail) u136)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u966 : truth profile.values (Atom.cut 2 4 19) = false :=
    forceHead (sat_cut_left profile.values 2 4 19) (fun tail => stripKnown (tail) u133)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (sat_pool profile.values 2 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u963) u964) u965) u966) u967) u968) u969)
  have u3049 : truth profile.values (Atom.bad 2 1 23) = false :=
    forceHead (sat_bad_pool profile.values 2 1 23) (fun tail => stripKnown (tail) u970)
  have u961 : truth profile.values (Atom.cut 2 2 20) = false :=
    forceHead (sat_cut_left profile.values 2 2 20) (fun tail => stripKnown (tail) u131)
  have u959 : truth profile.values (Atom.cut 2 6 16) = false :=
    forceHead (sat_cut_left profile.values 2 6 16) (fun tail => stripKnown (tail) u135)
  have u960 : truth profile.values (Atom.cut 2 4 18) = false :=
    forceHead (sat_cut_left profile.values 2 4 18) (fun tail => stripKnown (tail) u133)
  have u962 : truth profile.values (Atom.pool 2 22) = false :=
    forceHead (sat_pool profile.values 2 22) (fun tail => stripKnown (stripKnown (stripKnown (tail) u959) u960) u961)
  have u1778 : truth profile.values (Atom.bad 2 0 22) = false :=
    forceHead (sat_bad_pool profile.values 2 0 22) (fun tail => stripKnown (tail) u962)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) u130)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (sat_cut_left profile.values 2 11 32) (fun tail => stripKnown (tail) u140)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_left profile.values 2 3 40) (fun tail => stripKnown (tail) u132)
  have u1064 : truth profile.values (Atom.cut 2 8 35) = false :=
    forceHead (sat_cut_left profile.values 2 8 35) (fun tail => stripKnown (tail) u137)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_left profile.values 2 9 34) (fun tail => stripKnown (tail) u138)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_left profile.values 2 10 33) (fun tail => stripKnown (tail) u139)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) u131)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (sat_pool profile.values 2 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1061) u1062) u1063) u1064) u1065) u1066) u1067)
  have u3213 : truth profile.values (Atom.bad 2 11 43) = false :=
    forceHead (sat_bad_pool profile.values 2 11 43) (fun tail => stripKnown (tail) u1068)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u3104 : truth profile.values (Atom.bad 2 1 29) = false :=
    forceHead (sat_bad_pool profile.values 2 1 29) (fun tail => stripKnown (tail) u1000)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1055 : truth profile.values (Atom.cut 2 1 40) = false :=
    forceHead (sat_cut_left profile.values 2 1 40) (fun tail => stripKnown (tail) u130)
  have u1054 : truth profile.values (Atom.cut 2 8 33) = false :=
    forceHead (sat_cut_left profile.values 2 8 33) (fun tail => stripKnown (tail) u137)
  have u1053 : truth profile.values (Atom.cut 2 9 32) = false :=
    forceHead (sat_cut_left profile.values 2 9 32) (fun tail => stripKnown (tail) u138)
  have u1056 : truth profile.values (Atom.pool 2 41) = false :=
    forceHead (sat_pool profile.values 2 41) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1053) u1054) u1055)
  have u3050 : truth profile.values (Atom.bad 2 1 41) = false :=
    forceHead (sat_bad_pool profile.values 2 1 41) (fun tail => stripKnown (tail) u1056)
  have u1777 : truth profile.values (Atom.bad 2 0 41) = false :=
    forceHead (sat_bad_pool profile.values 2 0 41) (fun tail => stripKnown (tail) u1056)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u3103 : truth profile.values (Atom.bad 2 1 35) = false :=
    forceHead (sat_bad_pool profile.values 2 1 35) (fun tail => stripKnown (tail) u1032)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u87 : truth profile.values (Atom.value 1 22) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 20 22 (by decide)) inv85) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 20 28 (by decide)) inv85) (fun tail => tail)
  have u1395 : truth profile.values (Atom.bad 1 20 31) = false :=
    forceHead (sat_bad_own profile.values 1 20 31) (fun tail => stripKnown (tail) inv85)
  have u1396 : truth profile.values (Atom.bad 1 20 52) = false :=
    forceHead (sat_bad_own profile.values 1 20 52) (fun tail => stripKnown (tail) inv85)
  have u1776 : truth profile.values (Atom.bad 1 22 63) = false :=
    forceHead (sat_bad_own profile.values 1 22 63) (fun tail => stripKnown (tail) u87)
  have u1884 : truth profile.values (Atom.bad 1 22 23) = false :=
    forceHead (sat_bad_own profile.values 1 22 23) (fun tail => stripKnown (tail) u87)
  have u1885 : truth profile.values (Atom.bad 1 22 62) = false :=
    forceHead (sat_bad_own profile.values 1 22 62) (fun tail => stripKnown (tail) u87)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u2223 : truth profile.values (Atom.bad 1 28 29) = false :=
    forceHead (sat_bad_own profile.values 1 28 29) (fun tail => stripKnown (tail) u93)
  have u2224 : truth profile.values (Atom.bad 1 28 62) = false :=
    forceHead (sat_bad_own profile.values 1 28 62) (fun tail => stripKnown (tail) u93)
  have u2849 : truth profile.values (Atom.bad 0 32 43) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 152) inv2850) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1396) u1395) u3213) u3212)
  have u1775 : truth profile.values (Atom.bad 0 41 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 93) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1776) u1777) u1778)
  have u2993 : truth profile.values (Atom.bad 0 40 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 95) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2992) u1885) u1884) u3050) u3049)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 117) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1432) u1433) u1434)
  have u2655 : truth profile.values (Atom.bad 0 34 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 119) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2654) u2224) u2223) u3103) u3104)
  have u352 : truth profile.values (Atom.pool 0 43) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 32 43) u2849) (fun tail => tail)
  have u42 : truth profile.values (Atom.value 0 41) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 41 63) u1775) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 40 62) u2993) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 35 63) u1431) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 62) u2655) (fun tail => tail)
  have u350 : truth profile.values (Atom.cut 0 2 41) = false :=
    forceHead (sat_cut_right profile.values 0 2 41) (fun tail => stripKnown (tail) u42)
  have u349 : truth profile.values (Atom.cut 0 3 40) = false :=
    forceHead (sat_cut_right profile.values 0 3 40) (fun tail => stripKnown (tail) u41)
  have u348 : truth profile.values (Atom.cut 0 8 35) = false :=
    forceHead (sat_cut_right profile.values 0 8 35) (fun tail => stripKnown (tail) u36)
  have u347 : truth profile.values (Atom.cut 0 9 34) = false :=
    forceHead (sat_cut_right profile.values 0 9 34) (fun tail => stripKnown (tail) u35)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 43) u352) u345) u346) u347) u348) u349) u350) u351

theorem step7291 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 30), false), ((Atom.value 0 4), true), ((Atom.value 0 28), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv650 : truth profile.values (Atom.pool 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 30), false)) (List.Mem.head _) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv29 : truth profile.values (Atom.value 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u485 : truth profile.values (Atom.cut 0 4 56) = false :=
    forceHead (sat_cut_left profile.values 0 4 56) (fun tail => stripKnown (tail) inv5)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) inv5)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) inv5)
  have u362 : truth profile.values (Atom.cut 0 4 41) = false :=
    forceHead (sat_cut_left profile.values 0 4 41) (fun tail => stripKnown (tail) inv5)
  have u355 : truth profile.values (Atom.cut 0 4 40) = false :=
    forceHead (sat_cut_left profile.values 0 4 40) (fun tail => stripKnown (tail) inv5)
  have u330 : truth profile.values (Atom.cut 0 4 35) = false :=
    forceHead (sat_cut_left profile.values 0 4 35) (fun tail => stripKnown (tail) inv5)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) u33)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 29 (by decide)) inv29) (fun tail => tail)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) u99)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 30 (by decide)) inv29) (fun tail => tail)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 244) u2376) (fun tail => stripKnown (stripKnown (tail) u1824) u1823)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (sat_cut_right profile.values 1 2 33) (fun tail => stripKnown (tail) u98)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) inv29)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) (fun tail => stripKnown (stripKnown (tail) u1434) u1433)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_left profile.values 1 3 32) (fun tail => stripKnown (tail) u68)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (sat_bad_pool profile.values 1 34 35) (fun tail => stripKnown (tail) u674)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = true :=
    forceHead (stripKnown (stripKnown (step7265 profile) inv29) u2058) (fun tail => stripKnown (tail) inv144)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 34 62) u2059) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) u1824)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_right profile.values 0 4 33) (fun tail => stripKnown (tail) u34)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2921 : truth profile.values (Atom.bad 0 36 37) = false :=
    forceHead (sat_bad_pool profile.values 0 36 37) (fun tail => stripKnown (tail) u322)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u363 : truth profile.values (Atom.cut 0 1 44) = false :=
    forceHead (sat_cut_left profile.values 0 1 44) (fun tail => stripKnown (tail) u2)
  have u333 : truth profile.values (Atom.cut 0 1 38) = false :=
    forceHead (sat_cut_left profile.values 0 1 38) (fun tail => stripKnown (tail) u2)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_right profile.values 0 18 33) (fun tail => stripKnown (tail) u34)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_right profile.values 0 14 33) (fun tail => stripKnown (tail) u34)
  have u358 : truth profile.values (Atom.cut 0 12 33) = false :=
    forceHead (sat_cut_right profile.values 0 12 33) (fun tail => stripKnown (tail) u34)
  have u328 : truth profile.values (Atom.cut 0 6 33) = false :=
    forceHead (sat_cut_right profile.values 0 6 33) (fun tail => stripKnown (tail) u34)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) u66)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (sat_cut_left profile.values 1 2 49) (fun tail => stripKnown (tail) u67)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 29 31 (by decide)) u30) (fun tail => tail)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) u763)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (sat_cut_left profile.values 1 2 28) (fun tail => stripKnown (tail) u67)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_right profile.values 0 20 32) (fun tail => stripKnown (tail) u33)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) u33)
  have u357 : truth profile.values (Atom.cut 0 13 32) = false :=
    forceHead (sat_cut_right profile.values 0 13 32) (fun tail => stripKnown (tail) u33)
  have u353 : truth profile.values (Atom.cut 0 12 32) = false :=
    forceHead (sat_cut_right profile.values 0 12 32) (fun tail => stripKnown (tail) u33)
  have u327 : truth profile.values (Atom.cut 0 7 32) = false :=
    forceHead (sat_cut_right profile.values 0 7 32) (fun tail => stripKnown (tail) u33)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u1596 : truth profile.values (Atom.bad 2 12 47) = false :=
    forceHead (sat_bad_pool profile.values 2 12 47) (fun tail => stripKnown (tail) u1104)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u3153 : truth profile.values (Atom.bad 2 5 39) = false :=
    forceHead (sat_bad_pool profile.values 2 5 39) (fun tail => stripKnown (tail) u1050)
  have u3053 : truth profile.values (Atom.bad 2 1 39) = false :=
    forceHead (sat_bad_pool profile.values 2 1 39) (fun tail => stripKnown (tail) u1050)
  have u1562 : truth profile.values (Atom.bad 2 4 39) = false :=
    forceHead (sat_bad_pool profile.values 2 4 39) (fun tail => stripKnown (tail) u1050)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u3154 : truth profile.values (Atom.bad 2 5 29) = false :=
    forceHead (sat_bad_pool profile.values 2 5 29) (fun tail => stripKnown (tail) u1000)
  have u1597 : truth profile.values (Atom.bad 2 12 28) = false :=
    forceHead (sat_bad_pool profile.values 2 12 28) (fun tail => stripKnown (tail) u992)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (sat_bad_pool profile.values 2 4 28) (fun tail => stripKnown (tail) u992)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) u130)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) u131)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_left profile.values 2 3 24) (fun tail => stripKnown (tail) u132)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (sat_cut_left profile.values 2 8 19) (fun tail => stripKnown (tail) u137)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (sat_cut_left profile.values 2 11 16) (fun tail => stripKnown (tail) u140)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_left profile.values 2 10 17) (fun tail => stripKnown (tail) u139)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (sat_pool profile.values 2 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u982) u983) u984) u985) u986) u987)
  have u3081 : truth profile.values (Atom.bad 2 1 27) = false :=
    forceHead (sat_bad_pool profile.values 2 1 27) (fun tail => stripKnown (tail) u988)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) u131)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (sat_cut_left profile.values 2 8 18) (fun tail => stripKnown (tail) u137)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_left profile.values 2 10 16) (fun tail => stripKnown (tail) u139)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (sat_pool profile.values 2 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u977) u978) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) u130)
  have u974 : truth profile.values (Atom.cut 2 8 17) = false :=
    forceHead (sat_cut_left profile.values 2 8 17) (fun tail => stripKnown (tail) u137)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (sat_cut_left profile.values 2 9 16) (fun tail => stripKnown (tail) u138)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (sat_pool profile.values 2 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u973) u974) u975)
  have u3054 : truth profile.values (Atom.bad 2 1 25) = false :=
    forceHead (sat_bad_pool profile.values 2 1 25) (fun tail => stripKnown (tail) u976)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_left profile.values 2 5 32) (fun tail => stripKnown (tail) u134)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u3082 : truth profile.values (Atom.bad 2 1 37) = false :=
    forceHead (sat_bad_pool profile.values 2 1 37) (fun tail => stripKnown (tail) u1038)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (step7274 profile) (fun tail => stripKnown (stripKnown (tail) inv650) u649)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u1992 : truth profile.values (Atom.bad 1 26 27) = false :=
    forceHead (sat_bad_own profile.values 1 26 27) (fun tail => stripKnown (tail) u91)
  have u1993 : truth profile.values (Atom.bad 1 26 62) = false :=
    forceHead (sat_bad_own profile.values 1 26 62) (fun tail => stripKnown (tail) u91)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 111) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1676) u1677) u1678)
  have u2922 : truth profile.values (Atom.bad 0 36 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 113) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2921) u1993) u1992) u3082) u3081)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 63) u1675) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 62) u2922) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u332 : truth profile.values (Atom.cut 0 2 37) = false :=
    forceHead (sat_cut_right profile.values 0 2 37) (fun tail => stripKnown (tail) u38)
  have u360 : truth profile.values (Atom.cut 0 8 37) = false :=
    forceHead (sat_cut_right profile.values 0 8 37) (fun tail => stripKnown (tail) u38)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (sat_cut_right profile.values 0 10 37) (fun tail => stripKnown (tail) u38)
  have u331 : truth profile.values (Atom.cut 0 3 36) = false :=
    forceHead (sat_cut_right profile.values 0 3 36) (fun tail => stripKnown (tail) u37)
  have u354 : truth profile.values (Atom.cut 0 8 36) = false :=
    forceHead (sat_cut_right profile.values 0 8 36) (fun tail => stripKnown (tail) u37)
  have u359 : truth profile.values (Atom.cut 0 9 36) = false :=
    forceHead (sat_cut_right profile.values 0 9 36) (fun tail => stripKnown (tail) u37)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_right profile.values 0 11 36) (fun tail => stripKnown (tail) u37)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (sat_cut_right profile.values 0 16 36) (fun tail => stripKnown (tail) u37)
  have u329 : truth profile.values (Atom.cut 0 5 34) = false :=
    forceHead (sat_cut_left profile.values 0 5 34) (fun tail => stripKnown (tail) u6)
  have u361 : truth profile.values (Atom.cut 0 5 40) = false :=
    forceHead (sat_cut_left profile.values 0 5 40) (fun tail => stripKnown (tail) u6)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u356 : truth profile.values (Atom.pool 0 44) = false :=
    forceHead (sat_pool profile.values 0 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u353) u354) u355)
  have u364 : truth profile.values (Atom.pool 0 45) = false :=
    forceHead (sat_pool profile.values 0 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u357) u358) u359) u360) u361) u362) u363)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u334 : truth profile.values (Atom.pool 0 39) = false :=
    forceHead (sat_pool profile.values 0 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u327) u328) u329) u330) u331) u332) u333)
  have u2679 : truth profile.values (Atom.bad 0 12 44) = false :=
    forceHead (sat_bad_pool profile.values 0 12 44) (fun tail => stripKnown (tail) u356)
  have u2885 : truth profile.values (Atom.bad 0 44 45) = false :=
    forceHead (sat_bad_pool profile.values 0 44 45) (fun tail => stripKnown (tail) u364)
  have u2699 : truth profile.values (Atom.bad 0 20 52) = false :=
    forceHead (sat_bad_pool profile.values 0 20 52) (fun tail => stripKnown (tail) u410)
  have u2850 : truth profile.values (Atom.bad 0 32 52) = false :=
    forceHead (sat_bad_pool profile.values 0 32 52) (fun tail => stripKnown (tail) u410)
  have u1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    forceHead (sat_bad_pool profile.values 0 35 39) (fun tail => stripKnown (tail) u334)
  have u2454 : truth profile.values (Atom.bad 0 38 39) = false :=
    forceHead (sat_bad_pool profile.values 0 38 39) (fun tail => stripKnown (tail) u334)
  have u2546 : truth profile.values (Atom.bad 0 34 39) = false :=
    forceHead (sat_bad_pool profile.values 0 34 39) (fun tail => stripKnown (tail) u334)
  have u85 : truth profile.values (Atom.value 1 20) = false :=
    forceHead (step7290 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2850) u34) inv144)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 20 (by decide)) (fun tail => stripKnown (tail) u85)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 20 (by decide)) (fun tail => stripKnown (tail) u85)
  have u632 : truth profile.values (Atom.cut 1 8 20) = false :=
    forceHead (sat_cut_right profile.values 1 8 20) (fun tail => stripKnown (tail) u85)
  have u89 : truth profile.values (Atom.value 1 24) = true :=
    forceHead (stripKnown (step7289 profile) u85) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2699) u2885) u2679) inv650) u485) inv29) inv144)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_left profile.values 1 4 24) (fun tail => stripKnown (tail) u69)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) u89)
  have u1560 : truth profile.values (Atom.bad 1 24 59) = false :=
    forceHead (sat_bad_own profile.values 1 24 59) (fun tail => stripKnown (tail) u89)
  have u1561 : truth profile.values (Atom.bad 1 24 28) = false :=
    forceHead (sat_bad_own profile.values 1 24 28) (fun tail => stripKnown (tail) u89)
  have u2119 : truth profile.values (Atom.bad 1 24 29) = false :=
    forceHead (sat_bad_own profile.values 1 24 29) (fun tail => stripKnown (tail) u89)
  have u2120 : truth profile.values (Atom.bad 1 24 58) = false :=
    forceHead (sat_bad_own profile.values 1 24 58) (fun tail => stripKnown (tail) u89)
  have u2328 : truth profile.values (Atom.bad 1 24 62) = false :=
    forceHead (sat_bad_own profile.values 1 24 62) (fun tail => stripKnown (tail) u89)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (sat_pool profile.values 1 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u631) u632) u633)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 108) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1310) u1311) u1312)
  have u1500 : truth profile.values (Atom.bad 0 35 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 126) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1499) u1560) u1561) u1562) u1563)
  have u2547 : truth profile.values (Atom.bad 0 34 58) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 128) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2546) u2120) u2119) u3153) u3154)
  have u2455 : truth profile.values (Atom.bad 0 38 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 110) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2454) u2328) u2327) u3053) u3054)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u40 : truth profile.values (Atom.value 0 39) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 39 63) u1309) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 35 59) u1500) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 58) u2547) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 62) u2455) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 7 39 (by decide)) (fun tail => stripKnown (tail) u40)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (sat_cut_right profile.values 0 8 39) (fun tail => stripKnown (tail) u40)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_right profile.values 0 12 35) (fun tail => stripKnown (tail) u36)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_right profile.values 0 16 35) (fun tail => stripKnown (tail) u36)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_right profile.values 0 13 34) (fun tail => stripKnown (tail) u35)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_right profile.values 0 17 34) (fun tail => stripKnown (tail) u35)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_right profile.values 0 9 38) (fun tail => stripKnown (tail) u39)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_left profile.values 0 7 40) (fun tail => stripKnown (tail) u8)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_left profile.values 0 3 48) (fun tail => stripKnown (tail) u4)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (sat_cut_left profile.values 0 2 45) (fun tail => stripKnown (tail) u3)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_left profile.values 0 2 49) (fun tail => stripKnown (tail) u3)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) u7)
  have u406 : truth profile.values (Atom.pool 0 51) = false :=
    forceHead (sat_pool profile.values 0 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u399) u400) u401) u402) u403) u404) u405)
  have u388 : truth profile.values (Atom.pool 0 47) = false :=
    forceHead (sat_pool profile.values 0 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u373) u374) u375) u376) u377) u378) u379) u380) u381) u382) u383) u384) u385) u386) u387)
  have u1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    forceHead (sat_bad_pool profile.values 0 35 51) (fun tail => stripKnown (tail) u406)
  have u1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    forceHead (sat_bad_pool profile.values 0 35 47) (fun tail => stripKnown (tail) u388)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 153) u1446) u1445) u1594) u1595) u1596) u1597

theorem step7292 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 24), false), ((Atom.pool 0 47), false), ((Atom.cut 0 4 43), true), ((Atom.value 0 33), true), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv89 : truth profile.values (Atom.value 1 24) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 24), false)) (List.Mem.head _) h)
  have inv388 : truth profile.values (Atom.pool 0 47) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 47), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv384 : truth profile.values (Atom.cut 0 4 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 4 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u319 : truth profile.values (Atom.cut 0 5 32) = false :=
    forceHead (sat_cut_right profile.values 0 5 32) (fun tail => stripKnown (tail) u33)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u321 : truth profile.values (Atom.cut 0 1 36) = false :=
    forceHead (sat_cut_left profile.values 0 1 36) (fun tail => stripKnown (tail) u2)
  have u320 : truth profile.values (Atom.cut 0 4 33) = false :=
    forceHead (sat_cut_right profile.values 0 4 33) (fun tail => stripKnown (tail) inv34)
  have u322 : truth profile.values (Atom.pool 0 37) = false :=
    forceHead (sat_pool profile.values 0 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u319) u320) u321)
  have u2921 : truth profile.values (Atom.bad 0 36 37) = false :=
    forceHead (sat_bad_pool profile.values 0 36 37) (fun tail => stripKnown (tail) u322)
  have u315 : truth profile.values (Atom.cut 0 1 34) = false :=
    forceHead (sat_cut_left profile.values 0 1 34) (fun tail => stripKnown (tail) u2)
  have u313 : truth profile.values (Atom.cut 0 3 32) = false :=
    forceHead (sat_cut_right profile.values 0 3 32) (fun tail => stripKnown (tail) u33)
  have u314 : truth profile.values (Atom.cut 0 2 33) = false :=
    forceHead (sat_cut_right profile.values 0 2 33) (fun tail => stripKnown (tail) inv34)
  have u316 : truth profile.values (Atom.pool 0 35) = false :=
    forceHead (sat_pool profile.values 0 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u313) u314) u315)
  have u2654 : truth profile.values (Atom.bad 0 34 35) = false :=
    forceHead (sat_bad_pool profile.values 0 34 35) (fun tail => stripKnown (tail) u316)
  have u387 : truth profile.values (Atom.cut 0 1 46) = false :=
    forceHead (sat_cut_left profile.values 0 1 46) (fun tail => stripKnown (tail) u2)
  have u374 : truth profile.values (Atom.cut 0 14 33) = false :=
    forceHead (sat_cut_right profile.values 0 14 33) (fun tail => stripKnown (tail) inv34)
  have u373 : truth profile.values (Atom.cut 0 15 32) = false :=
    forceHead (sat_cut_right profile.values 0 15 32) (fun tail => stripKnown (tail) u33)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u3104 : truth profile.values (Atom.bad 2 1 29) = false :=
    forceHead (sat_bad_pool profile.values 2 1 29) (fun tail => stripKnown (tail) u1000)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) u130)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) u131)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_left profile.values 2 3 24) (fun tail => stripKnown (tail) u132)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (sat_cut_left profile.values 2 8 19) (fun tail => stripKnown (tail) u137)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (sat_cut_left profile.values 2 11 16) (fun tail => stripKnown (tail) u140)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_left profile.values 2 10 17) (fun tail => stripKnown (tail) u139)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (sat_pool profile.values 2 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u982) u983) u984) u985) u986) u987)
  have u3081 : truth profile.values (Atom.bad 2 1 27) = false :=
    forceHead (sat_bad_pool profile.values 2 1 27) (fun tail => stripKnown (tail) u988)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) u131)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (sat_cut_left profile.values 2 8 18) (fun tail => stripKnown (tail) u137)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_left profile.values 2 10 16) (fun tail => stripKnown (tail) u139)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (sat_pool profile.values 2 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u977) u978) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u975 : truth profile.values (Atom.cut 2 1 24) = false :=
    forceHead (sat_cut_left profile.values 2 1 24) (fun tail => stripKnown (tail) u130)
  have u974 : truth profile.values (Atom.cut 2 8 17) = false :=
    forceHead (sat_cut_left profile.values 2 8 17) (fun tail => stripKnown (tail) u137)
  have u973 : truth profile.values (Atom.cut 2 9 16) = false :=
    forceHead (sat_cut_left profile.values 2 9 16) (fun tail => stripKnown (tail) u138)
  have u976 : truth profile.values (Atom.pool 2 25) = false :=
    forceHead (sat_pool profile.values 2 25) (fun tail => stripKnown (stripKnown (stripKnown (tail) u973) u974) u975)
  have u1767 : truth profile.values (Atom.bad 2 0 25) = false :=
    forceHead (sat_bad_pool profile.values 2 0 25) (fun tail => stripKnown (tail) u976)
  have u1041 : truth profile.values (Atom.cut 2 2 36) = false :=
    forceHead (sat_cut_left profile.values 2 2 36) (fun tail => stripKnown (tail) u131)
  have u1040 : truth profile.values (Atom.cut 2 4 34) = false :=
    forceHead (sat_cut_left profile.values 2 4 34) (fun tail => stripKnown (tail) u133)
  have u1039 : truth profile.values (Atom.cut 2 6 32) = false :=
    forceHead (sat_cut_left profile.values 2 6 32) (fun tail => stripKnown (tail) u135)
  have u1042 : truth profile.values (Atom.pool 2 38) = false :=
    forceHead (sat_pool profile.values 2 38) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1039) u1040) u1041)
  have u1768 : truth profile.values (Atom.bad 2 0 38) = false :=
    forceHead (sat_bad_pool profile.values 2 0 38) (fun tail => stripKnown (tail) u1042)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_left profile.values 2 5 32) (fun tail => stripKnown (tail) u134)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u3082 : truth profile.values (Atom.bad 2 1 37) = false :=
    forceHead (sat_bad_pool profile.values 2 1 37) (fun tail => stripKnown (tail) u1038)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u3103 : truth profile.values (Atom.bad 2 1 35) = false :=
    forceHead (sat_bad_pool profile.values 2 1 35) (fun tail => stripKnown (tail) u1032)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u90 : truth profile.values (Atom.value 1 25) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 25 (by decide)) inv89) (fun tail => tail)
  have u91 : truth profile.values (Atom.value 1 26) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 26 (by decide)) inv89) (fun tail => tail)
  have u93 : truth profile.values (Atom.value 1 28) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 24 28 (by decide)) inv89) (fun tail => tail)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = false :=
    forceHead (sat_bad_own profile.values 1 24 63) (fun tail => stripKnown (tail) inv89)
  have u2411 : truth profile.values (Atom.bad 1 25 63) = false :=
    forceHead (sat_bad_own profile.values 1 25 63) (fun tail => stripKnown (tail) u90)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = false :=
    forceHead (sat_bad_own profile.values 1 26 63) (fun tail => stripKnown (tail) u91)
  have u1992 : truth profile.values (Atom.bad 1 26 27) = false :=
    forceHead (sat_bad_own profile.values 1 26 27) (fun tail => stripKnown (tail) u91)
  have u1993 : truth profile.values (Atom.bad 1 26 62) = false :=
    forceHead (sat_bad_own profile.values 1 26 62) (fun tail => stripKnown (tail) u91)
  have u1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    forceHead (sat_bad_own profile.values 1 28 63) (fun tail => stripKnown (tail) u93)
  have u2223 : truth profile.values (Atom.bad 1 28 29) = false :=
    forceHead (sat_bad_own profile.values 1 28 29) (fun tail => stripKnown (tail) u93)
  have u2224 : truth profile.values (Atom.bad 1 28 62) = false :=
    forceHead (sat_bad_own profile.values 1 28 62) (fun tail => stripKnown (tail) u93)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 108) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1310) u1311) u1312)
  have u2410 : truth profile.values (Atom.bad 0 38 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 109) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2411) u1768) u1767)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 111) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1676) u1677) u1678)
  have u2922 : truth profile.values (Atom.bad 0 36 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 113) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2921) u1993) u1992) u3082) u3081)
  have u1431 : truth profile.values (Atom.bad 0 35 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 117) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1432) u1433) u1434)
  have u2655 : truth profile.values (Atom.bad 0 34 62) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 119) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2654) u2224) u2223) u3103) u3104)
  have u40 : truth profile.values (Atom.value 0 39) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 39 63) u1309) (fun tail => tail)
  have u39 : truth profile.values (Atom.value 0 38) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 38 63) u2410) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 37 63) u1675) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 62) u2922) (fun tail => tail)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 35 63) u1431) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 34 62) u2655) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 7 39 (by decide)) (fun tail => stripKnown (tail) u40)
  have u380 : truth profile.values (Atom.cut 0 8 39) = false :=
    forceHead (sat_cut_right profile.values 0 8 39) (fun tail => stripKnown (tail) u40)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 38 (by decide)) (fun tail => stripKnown (tail) u39)
  have u379 : truth profile.values (Atom.cut 0 9 38) = false :=
    forceHead (sat_cut_right profile.values 0 9 38) (fun tail => stripKnown (tail) u39)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 5 37 (by decide)) (fun tail => stripKnown (tail) u38)
  have u378 : truth profile.values (Atom.cut 0 10 37) = false :=
    forceHead (sat_cut_right profile.values 0 10 37) (fun tail => stripKnown (tail) u38)
  have u377 : truth profile.values (Atom.cut 0 11 36) = false :=
    forceHead (sat_cut_right profile.values 0 11 36) (fun tail => stripKnown (tail) u37)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u376 : truth profile.values (Atom.cut 0 12 35) = false :=
    forceHead (sat_cut_right profile.values 0 12 35) (fun tail => stripKnown (tail) u36)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 34 (by decide)) (fun tail => stripKnown (tail) u35)
  have u375 : truth profile.values (Atom.cut 0 13 34) = false :=
    forceHead (sat_cut_right profile.values 0 13 34) (fun tail => stripKnown (tail) u35)
  have u381 : truth profile.values (Atom.cut 0 7 40) = false :=
    forceHead (sat_cut_left profile.values 0 7 40) (fun tail => stripKnown (tail) u8)
  have u382 : truth profile.values (Atom.cut 0 6 41) = false :=
    forceHead (sat_cut_left profile.values 0 6 41) (fun tail => stripKnown (tail) u7)
  have u383 : truth profile.values (Atom.cut 0 5 42) = false :=
    forceHead (sat_cut_left profile.values 0 5 42) (fun tail => stripKnown (tail) u6)
  have u385 : truth profile.values (Atom.cut 0 3 44) = false :=
    forceHead (sat_cut_left profile.values 0 3 44) (fun tail => stripKnown (tail) u4)
  have u386 : truth profile.values (Atom.cut 0 2 45) = false :=
    forceHead (sat_cut_left profile.values 0 2 45) (fun tail => stripKnown (tail) u3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 47) inv388) u373) u374) u375) u376) u377) u378) u379) u380) u381) u382) u383) inv384) u385) u386) u387

theorem step7294 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 12), false), ((Atom.bad 2 35 51), true), ((Atom.bad 1 16 28), true), ((Atom.bad 1 16 51), true), ((Atom.bad 2 35 47), true)] := by
  classical
  by_contra hfalse
  have inv13 : truth profile.values (Atom.value 0 12) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 12), false)) (List.Mem.head _) h)
  have inv3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 35 51), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 35 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2686 : truth profile.values (Atom.bad 0 12 47) = false :=
    forceHead (sat_bad_own profile.values 0 12 47) (fun tail => stripKnown (tail) inv13)
  have u2687 : truth profile.values (Atom.bad 0 12 28) = false :=
    forceHead (sat_bad_own profile.values 0 12 28) (fun tail => stripKnown (tail) inv13)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 575) u2687) u2686) inv1595) inv1594) inv3187) inv3188

theorem step7295 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 0 51), true), ((Atom.value 0 4), true), ((Atom.value 0 28), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv406 : truth profile.values (Atom.pool 0 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), true)) (List.Mem.head _) h)
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv29 : truth profile.values (Atom.value 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u275 : truth profile.values (Atom.cut 0 4 24) = false :=
    forceHead (sat_cut_left profile.values 0 4 24) (fun tail => stripKnown (tail) inv5)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u3187 : truth profile.values (Atom.bad 2 35 47) = false :=
    forceHead (sat_bad_pool profile.values 2 35 47) (fun tail => stripKnown (tail) u1104)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 30 (by decide)) inv29) (fun tail => tail)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 244) u2376) (fun tail => stripKnown (stripKnown (tail) u1824) u1823)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) u66)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 29 (by decide)) inv29) (fun tail => tail)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (sat_cut_left profile.values 1 2 49) (fun tail => stripKnown (tail) u67)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) inv29)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) (fun tail => stripKnown (stripKnown (tail) u1434) u1433)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 29 31 (by decide)) u30) (fun tail => tail)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) u763)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) u99)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (sat_cut_right profile.values 1 2 33) (fun tail => stripKnown (tail) u98)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_left profile.values 1 3 32) (fun tail => stripKnown (tail) u68)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (sat_bad_pool profile.values 1 34 35) (fun tail => stripKnown (tail) u674)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = true :=
    forceHead (stripKnown (stripKnown (step7265 profile) inv29) u2058) (fun tail => stripKnown (tail) inv144)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 34 62) u2059) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) u1824)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) inv5)
  have u2355 : truth profile.values (Atom.bad 2 14 47) = false :=
    forceHead (sat_bad_pool profile.values 2 14 47) (fun tail => stripKnown (tail) u1104)
  have u2356 : truth profile.values (Atom.bad 2 14 30) = false :=
    forceHead (sat_bad_pool profile.values 2 14 30) (fun tail => stripKnown (tail) u1008)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) u34)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u1835 : truth profile.values (Atom.bad 0 33 49) = false :=
    forceHead (sat_bad_pool profile.values 0 33 49) (fun tail => stripKnown (tail) u394)
  have u751 : truth profile.values (Atom.cut 1 1 48) = false :=
    forceHead (sat_cut_left profile.values 1 1 48) (fun tail => stripKnown (tail) u66)
  have u750 : truth profile.values (Atom.cut 1 16 33) = false :=
    forceHead (sat_cut_right profile.values 1 16 33) (fun tail => stripKnown (tail) u98)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_right profile.values 1 17 32) (fun tail => stripKnown (tail) u97)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (sat_pool profile.values 1 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u749) u750) u751)
  have u2353 : truth profile.values (Atom.bad 1 16 49) = false :=
    forceHead (sat_bad_pool profile.values 1 16 49) (fun tail => stripKnown (tail) u752)
  have u650 : truth profile.values (Atom.pool 1 30) = false :=
    forceHead (step7291 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv5) inv29) inv144)
  have u2354 : truth profile.values (Atom.bad 1 16 30) = false :=
    forceHead (sat_bad_pool profile.values 1 16 30) (fun tail => stripKnown (tail) u650)
  have u1834 : truth profile.values (Atom.bad 0 33 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 159) u1835) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2353) u2354) u2355) u2356)
  have u388 : truth profile.values (Atom.pool 0 47) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 33 47) u1834) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step7292 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u388) u384) u34) inv144)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u1121 : truth profile.values (Atom.cut 2 1 50) = false :=
    forceHead (sat_cut_left profile.values 2 1 50) (fun tail => stripKnown (tail) u130)
  have u1120 : truth profile.values (Atom.cut 2 2 49) = false :=
    forceHead (sat_cut_left profile.values 2 2 49) (fun tail => stripKnown (tail) u131)
  have u1119 : truth profile.values (Atom.cut 2 3 48) = false :=
    forceHead (sat_cut_left profile.values 2 3 48) (fun tail => stripKnown (tail) u132)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7282 profile) (fun tail => stripKnown (tail) inv144)
  have u1115 : truth profile.values (Atom.cut 2 19 32) = false :=
    forceHead (sat_cut_right profile.values 2 19 32) (fun tail => stripKnown (tail) u161)
  have u1606 : truth profile.values (Atom.bad 1 0 35) = false :=
    forceHead (sat_bad_pool profile.values 1 0 35) (fun tail => stripKnown (tail) u674)
  have u1607 : truth profile.values (Atom.bad 1 0 28) = false :=
    forceHead (sat_bad_pool profile.values 1 0 28) (fun tail => stripKnown (tail) u634)
  have u3182 : truth profile.values (Atom.bad 2 35 63) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 494) u2668) u1607) u1606) (fun tail => tail)
  have u164 : truth profile.values (Atom.value 2 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 35 63) u3182) (fun tail => tail)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 34 35 (by decide)) (fun tail => stripKnown (tail) u164)
  have u1117 : truth profile.values (Atom.cut 2 17 34) = false :=
    forceHead (sat_cut_right profile.values 2 17 34) (fun tail => stripKnown (tail) u163)
  have u3107 : truth profile.values (Atom.bad 2 33 35) = false :=
    forceHead (sat_bad_pool profile.values 2 33 35) (fun tail => stripKnown (tail) u1032)
  have u2876 : truth profile.values (Atom.bad 0 28 30) = false :=
    forceHead (sat_bad_own profile.values 0 28 30) (fun tail => stripKnown (tail) inv29)
  have u2052 : truth profile.values (Atom.bad 1 2 35) = false :=
    forceHead (sat_bad_pool profile.values 1 2 35) (fun tail => stripKnown (tail) u674)
  have u2875 : truth profile.values (Atom.bad 0 28 61) = false :=
    forceHead (sat_bad_own profile.values 0 28 61) (fun tail => stripKnown (tail) inv29)
  have u2053 : truth profile.values (Atom.bad 1 2 30) = false :=
    forceHead (sat_bad_pool profile.values 1 2 30) (fun tail => stripKnown (tail) u650)
  have u3108 : truth profile.values (Atom.bad 2 33 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 491) u2876) u2875) u2053) u2052) (fun tail => stripKnown (tail) u3107)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 33 61) u3108) (fun tail => tail)
  have u1116 : truth profile.values (Atom.cut 2 18 33) = false :=
    forceHead (sat_cut_right profile.values 2 18 33) (fun tail => stripKnown (tail) u162)
  have u1118 : truth profile.values (Atom.cut 2 16 35) = false :=
    forceHead (sat_cut_right profile.values 2 16 35) (fun tail => stripKnown (tail) u164)
  have u1122 : truth profile.values (Atom.pool 2 51) = false :=
    forceHead (sat_pool profile.values 2 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1115) u1116) u1117) u1118) u1119) u1120) u1121)
  have u3188 : truth profile.values (Atom.bad 2 35 51) = false :=
    forceHead (sat_bad_pool profile.values 2 35 51) (fun tail => stripKnown (tail) u1122)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (step7294 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u3188) u1595) u1594) u3187)
  have u273 : truth profile.values (Atom.cut 0 12 16) = false :=
    forceHead (sat_cut_left profile.values 0 12 16) (fun tail => stripKnown (tail) u13)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u274 : truth profile.values (Atom.cut 0 8 20) = false :=
    forceHead (sat_cut_left profile.values 0 8 20) (fun tail => stripKnown (tail) u9)
  have u276 : truth profile.values (Atom.pool 0 28) = false :=
    forceHead (sat_pool profile.values 0 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u273) u274) u275)
  have u2858 : truth profile.values (Atom.bad 0 16 28) = false :=
    forceHead (sat_bad_pool profile.values 0 16 28) (fun tail => stripKnown (tail) u276)
  have u1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    forceHead (sat_bad_pool profile.values 1 12 28) (fun tail => stripKnown (tail) u634)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u840 : truth profile.values (Atom.cut 1 16 44) = false :=
    forceHead (sat_cut_left profile.values 1 16 44) (fun tail => stripKnown (tail) u81)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 24 (by decide)) (fun tail => stripKnown (tail) u89)
  have u842 : truth profile.values (Atom.cut 1 8 52) = false :=
    forceHead (sat_cut_left profile.values 1 8 52) (fun tail => stripKnown (tail) u73)
  have u712 : truth profile.values (Atom.cut 1 8 36) = false :=
    forceHead (sat_cut_left profile.values 1 8 36) (fun tail => stripKnown (tail) u73)
  have u838 : truth profile.values (Atom.cut 1 24 36) = false :=
    forceHead (sat_cut_left profile.values 1 24 36) (fun tail => stripKnown (tail) u89)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) inv5)
  have u3181 : truth profile.values (Atom.bad 2 3 35) = false :=
    forceHead (sat_bad_pool profile.values 2 3 35) (fun tail => stripKnown (tail) u1032)
  have u2671 : truth profile.values (Atom.bad 0 28 60) = false :=
    forceHead (sat_bad_own profile.values 0 28 60) (fun tail => stripKnown (tail) inv29)
  have u2670 : truth profile.values (Atom.bad 0 28 31) = false :=
    forceHead (sat_bad_own profile.values 0 28 31) (fun tail => stripKnown (tail) inv29)
  have u3180 : truth profile.values (Atom.bad 2 3 31) = false :=
    forceHead (sat_bad_pool profile.values 2 3 31) (fun tail => stripKnown (tail) u1024)
  have u1609 : truth profile.values (Atom.bad 1 32 35) = false :=
    forceHead (sat_bad_pool profile.values 1 32 35) (fun tail => stripKnown (tail) u674)
  have u1610 : truth profile.values (Atom.bad 1 32 60) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 251) u2671) u2670) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1609) u3180) u3181)
  have u844 : truth profile.values (Atom.pool 1 60) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 32 60) u1610) (fun tail => tail)
  have u1587 : truth profile.values (Atom.bad 1 32 51) = false :=
    forceHead (sat_bad_pool profile.values 1 32 51) (fun tail => stripKnown (tail) u764)
  have u837 : truth profile.values (Atom.cut 1 28 32) = false :=
    forceHead (sat_cut_right profile.values 1 28 32) (fun tail => stripKnown (tail) u97)
  have u711 : truth profile.values (Atom.cut 1 12 32) = false :=
    forceHead (sat_cut_right profile.values 1 12 32) (fun tail => stripKnown (tail) u97)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_right profile.values 0 20 32) (fun tail => stripKnown (tail) u33)
  have u1589 : truth profile.values (Atom.bad 2 12 31) = false :=
    forceHead (sat_bad_pool profile.values 2 12 31) (fun tail => stripKnown (tail) u1024)
  have u1071 : truth profile.values (Atom.cut 2 4 40) = false :=
    forceHead (sat_cut_left profile.values 2 4 40) (fun tail => stripKnown (tail) u133)
  have u1070 : truth profile.values (Atom.cut 2 8 36) = false :=
    forceHead (sat_cut_left profile.values 2 8 36) (fun tail => stripKnown (tail) u137)
  have u1069 : truth profile.values (Atom.cut 2 12 32) = false :=
    forceHead (sat_cut_left profile.values 2 12 32) (fun tail => stripKnown (tail) u141)
  have u1072 : truth profile.values (Atom.pool 2 44) = false :=
    forceHead (sat_pool profile.values 2 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1069) u1070) u1071)
  have u1590 : truth profile.values (Atom.bad 2 12 44) = false :=
    forceHead (sat_bad_pool profile.values 2 12 44) (fun tail => stripKnown (tail) u1072)
  have u1426 : truth profile.values (Atom.bad 0 19 51) = false :=
    forceHead (sat_bad_pool profile.values 0 19 51) (fun tail => stripKnown (tail) inv406)
  have u2857 : truth profile.values (Atom.bad 0 16 51) = false :=
    forceHead (sat_bad_pool profile.values 0 16 51) (fun tail => stripKnown (tail) inv406)
  have u1447 : truth profile.values (Atom.bad 1 12 47) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 530) u2858) u2857) u1448) (fun tail => stripKnown (stripKnown (tail) u3188) u3187)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 12 47) u1447) (fun tail => tail)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 12 (by decide)) (fun tail => stripKnown (tail) u77)
  have u841 : truth profile.values (Atom.cut 1 12 48) = false :=
    forceHead (sat_cut_left profile.values 1 12 48) (fun tail => stripKnown (tail) u77)
  have u713 : truth profile.values (Atom.cut 1 4 40) = false :=
    forceHead (sat_cut_left profile.values 1 4 40) (fun tail => stripKnown (tail) u69)
  have u843 : truth profile.values (Atom.cut 1 4 56) = false :=
    forceHead (sat_cut_left profile.values 1 4 56) (fun tail => stripKnown (tail) u69)
  have u714 : truth profile.values (Atom.pool 1 44) = false :=
    forceHead (sat_pool profile.values 1 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u711) u712) u713)
  have u839 : truth profile.values (Atom.cut 1 20 40) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 60) u844) u837) u838) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u840) u841) u842) u843)
  have u1588 : truth profile.values (Atom.bad 1 32 44) = false :=
    forceHead (sat_bad_pool profile.values 1 32 44) (fun tail => stripKnown (tail) u714)
  have u85 : truth profile.values (Atom.value 1 20) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 20 40) u839) (fun tail => tail)
  have u1425 : truth profile.values (Atom.bad 0 19 31) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 315) u1426) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1587) u1588) u1589) u1590)
  have u2850 : truth profile.values (Atom.bad 0 32 52) = true :=
    forceHead (stripKnown (step7290 profile) u85) (fun tail => stripKnown (stripKnown (tail) u34) inv144)
  have u20 : truth profile.values (Atom.value 0 19) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 19 31) u1425) (fun tail => tail)
  have u410 : truth profile.values (Atom.pool 0 52) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 32 52) u2850) (fun tail => tail)
  have u18 : truth profile.values (Atom.value 0 17) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 17 19 (by decide)) (fun tail => stripKnown (tail) u20)
  have u408 : truth profile.values (Atom.cut 0 16 36) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 0 52) u410) u407) (fun tail => stripKnown (tail) u409)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 17 (by decide)) (fun tail => stripKnown (tail) u18)
  exact stripKnown (stripKnown (sat_cut_left profile.values 0 16 36) u408) u17

theorem step7296 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), true), ((Atom.value 0 34), true), ((Atom.pool 0 51), false), ((Atom.value 0 33), true), ((Atom.cut 0 19 32), true)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), true)) (List.Mem.head _) h)
  have inv35 : truth profile.values (Atom.value 0 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 34), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv406 : truth profile.values (Atom.pool 0 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 0 51), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv34 : truth profile.values (Atom.value 0 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv399 : truth profile.values (Atom.cut 0 19 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 0 19 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 34 (by decide)) (fun tail => stripKnown (tail) inv35)
  have u404 : truth profile.values (Atom.cut 0 2 49) = false :=
    forceHead (sat_cut_left profile.values 0 2 49) (fun tail => stripKnown (tail) u3)
  have u401 : truth profile.values (Atom.cut 0 17 34) = false :=
    forceHead (sat_cut_right profile.values 0 17 34) (fun tail => stripKnown (tail) inv35)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) inv34)
  have u405 : truth profile.values (Atom.cut 0 1 50) = false :=
    forceHead (sat_cut_left profile.values 0 1 50) (fun tail => stripKnown (tail) u2)
  have u400 : truth profile.values (Atom.cut 0 18 33) = false :=
    forceHead (sat_cut_right profile.values 0 18 33) (fun tail => stripKnown (tail) inv34)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 35 (by decide)) (fun tail => stripKnown (tail) inv36)
  have u402 : truth profile.values (Atom.cut 0 16 35) = false :=
    forceHead (sat_cut_right profile.values 0 16 35) (fun tail => stripKnown (tail) inv36)
  have u403 : truth profile.values (Atom.cut 0 3 48) = false :=
    forceHead (sat_cut_left profile.values 0 3 48) (fun tail => stripKnown (tail) u4)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 51) inv406) inv399) u400) u401) u402) u403) u404) u405

theorem step7297 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 35), false), ((Atom.bad 1 16 28), true), ((Atom.bad 1 16 51), true), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv36 : truth profile.values (Atom.value 0 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 35), false)) (List.Mem.head _) h)
  have inv1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u1596 : truth profile.values (Atom.bad 2 12 47) = false :=
    forceHead (sat_bad_pool profile.values 2 12 47) (fun tail => stripKnown (tail) u1104)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1597 : truth profile.values (Atom.bad 2 12 28) = false :=
    forceHead (sat_bad_pool profile.values 2 12 28) (fun tail => stripKnown (tail) u992)
  have u1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    forceHead (sat_bad_own profile.values 0 35 47) (fun tail => stripKnown (tail) inv36)
  have u1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    forceHead (sat_bad_own profile.values 0 35 51) (fun tail => stripKnown (tail) inv36)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 153) u1446) u1445) inv1594) inv1595) u1596) u1597

theorem step7298 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 4), true), ((Atom.value 0 28), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv5 : truth profile.values (Atom.value 0 4) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 4), true)) (List.Mem.head _) h)
  have inv29 : truth profile.values (Atom.value 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 29 (by decide)) inv29) (fun tail => tail)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (sat_cut_right profile.values 1 1 34) (fun tail => stripKnown (tail) u99)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 30 (by decide)) inv29) (fun tail => tail)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 244) u2376) (fun tail => stripKnown (stripKnown (tail) u1824) u1823)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (sat_cut_right profile.values 1 2 33) (fun tail => stripKnown (tail) u98)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) inv29)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) (fun tail => stripKnown (stripKnown (tail) u1434) u1433)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u671 : truth profile.values (Atom.cut 1 3 32) = false :=
    forceHead (sat_cut_left profile.values 1 3 32) (fun tail => stripKnown (tail) u68)
  have u674 : truth profile.values (Atom.pool 1 35) = false :=
    forceHead (sat_pool profile.values 1 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u671) u672) u673)
  have u2058 : truth profile.values (Atom.bad 1 34 35) = false :=
    forceHead (sat_bad_pool profile.values 1 34 35) (fun tail => stripKnown (tail) u674)
  have u2059 : truth profile.values (Atom.bad 1 34 62) = true :=
    forceHead (stripKnown (stripKnown (step7265 profile) inv29) u2058) (fun tail => stripKnown (tail) inv144)
  have u876 : truth profile.values (Atom.pool 1 62) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 34 62) u2059) (fun tail => tail)
  have u95 : truth profile.values (Atom.value 1 30) = true :=
    forceHead (step7246 profile) (fun tail => stripKnown (tail) u876)
  have u1822 : truth profile.values (Atom.bad 1 30 63) = false :=
    forceHead (sat_bad_own profile.values 1 30 63) (fun tail => stripKnown (tail) u95)
  have u1821 : truth profile.values (Atom.bad 0 33 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 120) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1822) u1823) u1824)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 63) u1821) (fun tail => tail)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 33 (by decide)) (fun tail => stripKnown (tail) u34)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_right profile.values 0 16 33) (fun tail => stripKnown (tail) u34)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u1835 : truth profile.values (Atom.bad 0 33 49) = false :=
    forceHead (sat_bad_pool profile.values 0 33 49) (fun tail => stripKnown (tail) u394)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u751 : truth profile.values (Atom.cut 1 1 48) = false :=
    forceHead (sat_cut_left profile.values 1 1 48) (fun tail => stripKnown (tail) u66)
  have u750 : truth profile.values (Atom.cut 1 16 33) = false :=
    forceHead (sat_cut_right profile.values 1 16 33) (fun tail => stripKnown (tail) u98)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 29 31 (by decide)) u30) (fun tail => tail)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_right profile.values 1 17 32) (fun tail => stripKnown (tail) u97)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (sat_pool profile.values 1 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u749) u750) u751)
  have u2353 : truth profile.values (Atom.bad 1 16 49) = false :=
    forceHead (sat_bad_pool profile.values 1 16 49) (fun tail => stripKnown (tail) u752)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) u66)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (sat_cut_left profile.values 1 2 49) (fun tail => stripKnown (tail) u67)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_right profile.values 1 16 35) (fun tail => stripKnown (tail) u100)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_left profile.values 1 3 48) (fun tail => stripKnown (tail) u68)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) u763)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u2355 : truth profile.values (Atom.bad 2 14 47) = false :=
    forceHead (sat_bad_pool profile.values 2 14 47) (fun tail => stripKnown (tail) u1104)
  have u2356 : truth profile.values (Atom.bad 2 14 30) = false :=
    forceHead (sat_bad_pool profile.values 2 14 30) (fun tail => stripKnown (tail) u1008)
  have u384 : truth profile.values (Atom.cut 0 4 43) = false :=
    forceHead (sat_cut_left profile.values 0 4 43) (fun tail => stripKnown (tail) inv5)
  have u650 : truth profile.values (Atom.pool 1 30) = false :=
    forceHead (step7291 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv5) inv29) inv144)
  have u2354 : truth profile.values (Atom.bad 1 16 30) = false :=
    forceHead (sat_bad_pool profile.values 1 16 30) (fun tail => stripKnown (tail) u650)
  have u1834 : truth profile.values (Atom.bad 0 33 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 159) u1835) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2353) u2354) u2355) u2356)
  have u388 : truth profile.values (Atom.pool 0 47) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 33 47) u1834) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (step7292 profile) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u388) u384) u34) inv144)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (step7295 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) inv5) inv29) inv144)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (step7297 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1595) u1594) inv144)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) u36)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7296 profile) u36) u35) u406) u34) u399

theorem step7299 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 28), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv29 : truth profile.values (Atom.value 0 28) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 28), false)) (List.Mem.head _) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7282 profile) (fun tail => stripKnown (tail) inv144)
  have u1105 : truth profile.values (Atom.cut 2 16 32) = false :=
    forceHead (sat_cut_right profile.values 2 16 32) (fun tail => stripKnown (tail) u161)
  have u1106 : truth profile.values (Atom.pool 2 48) = false :=
    forceHead (sat_pool profile.values 2 48) (fun tail => stripKnown (tail) u1105)
  have u1280 : truth profile.values (Atom.bad 2 0 48) = false :=
    forceHead (sat_bad_pool profile.values 2 0 48) (fun tail => stripKnown (tail) u1106)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u3183 : truth profile.values (Atom.bad 2 3 47) = false :=
    forceHead (sat_bad_pool profile.values 2 3 47) (fun tail => stripKnown (tail) u1104)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u3212 : truth profile.values (Atom.bad 2 11 31) = false :=
    forceHead (sat_bad_pool profile.values 2 11 31) (fun tail => stripKnown (tail) u1024)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u1067 : truth profile.values (Atom.cut 2 1 42) = false :=
    forceHead (sat_cut_left profile.values 2 1 42) (fun tail => stripKnown (tail) u130)
  have u1061 : truth profile.values (Atom.cut 2 11 32) = false :=
    forceHead (sat_cut_left profile.values 2 11 32) (fun tail => stripKnown (tail) u140)
  have u1065 : truth profile.values (Atom.cut 2 3 40) = false :=
    forceHead (sat_cut_left profile.values 2 3 40) (fun tail => stripKnown (tail) u132)
  have u1064 : truth profile.values (Atom.cut 2 8 35) = false :=
    forceHead (sat_cut_left profile.values 2 8 35) (fun tail => stripKnown (tail) u137)
  have u1063 : truth profile.values (Atom.cut 2 9 34) = false :=
    forceHead (sat_cut_left profile.values 2 9 34) (fun tail => stripKnown (tail) u138)
  have u1062 : truth profile.values (Atom.cut 2 10 33) = false :=
    forceHead (sat_cut_left profile.values 2 10 33) (fun tail => stripKnown (tail) u139)
  have u1066 : truth profile.values (Atom.cut 2 2 41) = false :=
    forceHead (sat_cut_left profile.values 2 2 41) (fun tail => stripKnown (tail) u131)
  have u1068 : truth profile.values (Atom.pool 2 43) = false :=
    forceHead (sat_pool profile.values 2 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1061) u1062) u1063) u1064) u1065) u1066) u1067)
  have u3213 : truth profile.values (Atom.bad 2 11 43) = false :=
    forceHead (sat_bad_pool profile.values 2 11 43) (fun tail => stripKnown (tail) u1068)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u951 : truth profile.values (Atom.cut 2 1 18) = false :=
    forceHead (sat_cut_left profile.values 2 1 18) (fun tail => stripKnown (tail) u130)
  have u949 : truth profile.values (Atom.cut 2 3 16) = false :=
    forceHead (sat_cut_left profile.values 2 3 16) (fun tail => stripKnown (tail) u132)
  have u950 : truth profile.values (Atom.cut 2 2 17) = false :=
    forceHead (sat_cut_left profile.values 2 2 17) (fun tail => stripKnown (tail) u131)
  have u952 : truth profile.values (Atom.pool 2 19) = false :=
    forceHead (sat_pool profile.values 2 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u949) u950) u951)
  have u3184 : truth profile.values (Atom.bad 2 3 19) = false :=
    forceHead (sat_bad_pool profile.values 2 3 19) (fun tail => stripKnown (tail) u952)
  have u1025 : truth profile.values (Atom.cut 2 1 32) = false :=
    forceHead (sat_cut_left profile.values 2 1 32) (fun tail => stripKnown (tail) u130)
  have u1026 : truth profile.values (Atom.pool 2 33) = false :=
    forceHead (sat_pool profile.values 2 33) (fun tail => stripKnown (tail) u1025)
  have u1823 : truth profile.values (Atom.bad 2 0 33) = false :=
    forceHead (sat_bad_pool profile.values 2 0 33) (fun tail => stripKnown (tail) u1026)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u1824 : truth profile.values (Atom.bad 2 0 30) = false :=
    forceHead (sat_bad_pool profile.values 2 0 30) (fun tail => stripKnown (tail) u1008)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u991 : truth profile.values (Atom.cut 2 4 24) = false :=
    forceHead (sat_cut_left profile.values 2 4 24) (fun tail => stripKnown (tail) u133)
  have u990 : truth profile.values (Atom.cut 2 8 20) = false :=
    forceHead (sat_cut_left profile.values 2 8 20) (fun tail => stripKnown (tail) u137)
  have u989 : truth profile.values (Atom.cut 2 12 16) = false :=
    forceHead (sat_cut_left profile.values 2 12 16) (fun tail => stripKnown (tail) u141)
  have u992 : truth profile.values (Atom.pool 2 28) = false :=
    forceHead (sat_pool profile.values 2 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u989) u990) u991)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (sat_bad_pool profile.values 2 0 28) (fun tail => stripKnown (tail) u992)
  have u1031 : truth profile.values (Atom.cut 2 1 34) = false :=
    forceHead (sat_cut_left profile.values 2 1 34) (fun tail => stripKnown (tail) u130)
  have u1030 : truth profile.values (Atom.cut 2 2 33) = false :=
    forceHead (sat_cut_left profile.values 2 2 33) (fun tail => stripKnown (tail) u131)
  have u1029 : truth profile.values (Atom.cut 2 3 32) = false :=
    forceHead (sat_cut_left profile.values 2 3 32) (fun tail => stripKnown (tail) u132)
  have u1032 : truth profile.values (Atom.pool 2 35) = false :=
    forceHead (sat_pool profile.values 2 35) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1029) u1030) u1031)
  have u1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    forceHead (sat_bad_pool profile.values 2 0 35) (fun tail => stripKnown (tail) u1032)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_right profile.values 2 1 14) (fun tail => stripKnown (tail) u143)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_right profile.values 2 2 13) (fun tail => stripKnown (tail) u142)
  have u941 : truth profile.values (Atom.cut 2 3 12) = false :=
    forceHead (sat_cut_left profile.values 2 3 12) (fun tail => stripKnown (tail) u132)
  have u937 : truth profile.values (Atom.cut 2 7 8) = false :=
    forceHead (sat_cut_left profile.values 2 7 8) (fun tail => stripKnown (tail) u136)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_left profile.values 2 5 10) (fun tail => stripKnown (tail) u134)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_left profile.values 2 6 9) (fun tail => stripKnown (tail) u135)
  have u940 : truth profile.values (Atom.cut 2 4 11) = false :=
    forceHead (sat_cut_right profile.values 2 4 11) (fun tail => stripKnown (tail) u140)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (sat_pool profile.values 2 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u937) u938) u939) u940) u941) u942) u943)
  have u1279 : truth profile.values (Atom.bad 2 0 15) = false :=
    forceHead (sat_bad_pool profile.values 2 0 15) (fun tail => stripKnown (tail) u944)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 29 (by decide)) inv29) (fun tail => tail)
  have u31 : truth profile.values (Atom.value 0 30) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 28 30 (by decide)) inv29) (fun tail => tail)
  have u2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    forceHead (sat_bad_own profile.values 0 28 63) (fun tail => stripKnown (tail) inv29)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 29 31 (by decide)) u30) (fun tail => tail)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u2376 : truth profile.values (Atom.bad 0 30 63) = false :=
    forceHead (sat_bad_own profile.values 0 30 63) (fun tail => stripKnown (tail) u31)
  have u2669 : truth profile.values (Atom.bad 1 35 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) u2668) (fun tail => stripKnown (stripKnown (tail) u1434) u1433)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u2377 : truth profile.values (Atom.bad 1 33 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 244) u2376) (fun tail => stripKnown (stripKnown (tail) u1824) u1823)
  have u100 : truth profile.values (Atom.value 1 35) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 35 63) u2669) (fun tail => tail)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 33 63) u2377) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 35 (by decide)) (fun tail => stripKnown (tail) u100)
  have u706 : truth profile.values (Atom.cut 1 8 35) = false :=
    forceHead (sat_cut_right profile.values 1 8 35) (fun tail => stripKnown (tail) u100)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u705 : truth profile.values (Atom.cut 1 9 34) = false :=
    forceHead (sat_cut_right profile.values 1 9 34) (fun tail => stripKnown (tail) u99)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u704 : truth profile.values (Atom.cut 1 10 33) = false :=
    forceHead (sat_cut_right profile.values 1 10 33) (fun tail => stripKnown (tail) u98)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_left profile.values 1 3 16) (fun tail => stripKnown (tail) u68)
  have u707 : truth profile.values (Atom.cut 1 3 40) = false :=
    forceHead (sat_cut_left profile.values 1 3 40) (fun tail => stripKnown (tail) u68)
  have u703 : truth profile.values (Atom.cut 1 11 32) = false :=
    forceHead (sat_cut_right profile.values 1 11 32) (fun tail => stripKnown (tail) u97)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (sat_cut_right profile.values 1 20 32) (fun tail => stripKnown (tail) u97)
  have u592 : truth profile.values (Atom.cut 1 2 17) = false :=
    forceHead (sat_cut_left profile.values 1 2 17) (fun tail => stripKnown (tail) u67)
  have u708 : truth profile.values (Atom.cut 1 2 41) = false :=
    forceHead (sat_cut_left profile.values 1 2 41) (fun tail => stripKnown (tail) u67)
  have u593 : truth profile.values (Atom.cut 1 1 18) = false :=
    forceHead (sat_cut_left profile.values 1 1 18) (fun tail => stripKnown (tail) u66)
  have u709 : truth profile.values (Atom.cut 1 1 42) = false :=
    forceHead (sat_cut_left profile.values 1 1 42) (fun tail => stripKnown (tail) u66)
  have u710 : truth profile.values (Atom.pool 1 43) = false :=
    forceHead (sat_pool profile.values 1 43) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u703) u704) u705) u706) u707) u708) u709)
  have u594 : truth profile.values (Atom.pool 1 19) = false :=
    forceHead (sat_pool profile.values 1 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u591) u592) u593)
  have u1541 : truth profile.values (Atom.bad 1 32 43) = false :=
    forceHead (sat_bad_pool profile.values 1 32 43) (fun tail => stripKnown (tail) u710)
  have u1602 : truth profile.values (Atom.bad 1 16 19) = false :=
    forceHead (sat_bad_pool profile.values 1 16 19) (fun tail => stripKnown (tail) u594)
  have u5 : truth profile.values (Atom.value 0 4) = true :=
    forceHead (step7298 profile) (fun tail => stripKnown (stripKnown (tail) inv29) inv144)
  have u6 : truth profile.values (Atom.value 0 5) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 5 (by decide)) u5) (fun tail => tail)
  have u13 : truth profile.values (Atom.value 0 12) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 12 (by decide)) u5) (fun tail => tail)
  have u21 : truth profile.values (Atom.value 0 20) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 4 20 (by decide)) u5) (fun tail => tail)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) u6) (fun tail => tail)
  have u45 : truth profile.values (Atom.value 0 44) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 12 44 (by decide)) u13) (fun tail => tail)
  have u2698 : truth profile.values (Atom.bad 0 20 31) = false :=
    forceHead (sat_bad_own profile.values 0 20 31) (fun tail => stripKnown (tail) u21)
  have u2699 : truth profile.values (Atom.bad 0 20 52) = false :=
    forceHead (sat_bad_own profile.values 0 20 52) (fun tail => stripKnown (tail) u21)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u2682 : truth profile.values (Atom.bad 0 44 47) = false :=
    forceHead (sat_bad_own profile.values 0 44 47) (fun tail => stripKnown (tail) u45)
  have u2683 : truth profile.values (Atom.bad 0 44 60) = false :=
    forceHead (sat_bad_own profile.values 0 44 60) (fun tail => stripKnown (tail) u45)
  have u1542 : truth profile.values (Atom.bad 1 32 52) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 305) u2699) u2698) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1541) u3212) u3213)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = false :=
    forceHead (sat_bad_own profile.values 0 15 63) (fun tail => stripKnown (tail) u16)
  have u1603 : truth profile.values (Atom.bad 1 16 60) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 89) u2683) u2682) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1602) u3183) u3184)
  have u768 : truth profile.values (Atom.pool 1 52) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 1 32 52) u1542) (fun tail => tail)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 324) u1277) (fun tail => stripKnown (stripKnown (tail) u1279) u1280)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 60) u1603) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) u81)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_right profile.values 1 4 48) (fun tail => stripKnown (tail) u113)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 52) u768) u765) u766) u767

theorem step7300 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 44), false), ((Atom.value 0 5), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv45 : truth profile.values (Atom.value 0 44) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 44), false)) (List.Mem.head _) h)
  have inv6 : truth profile.values (Atom.value 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 5), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u947 : truth profile.values (Atom.cut 2 2 16) = false :=
    forceHead (sat_cut_left profile.values 2 2 16) (fun tail => stripKnown (tail) u131)
  have u948 : truth profile.values (Atom.pool 2 18) = false :=
    forceHead (sat_pool profile.values 2 18) (fun tail => stripKnown (tail) u947)
  have u1632 : truth profile.values (Atom.bad 2 0 18) = false :=
    forceHead (sat_bad_pool profile.values 2 0 18) (fun tail => stripKnown (tail) u948)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) u130)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (sat_cut_left profile.values 2 13 32) (fun tail => stripKnown (tail) u142)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1076 : truth profile.values (Atom.cut 2 8 37) = false :=
    forceHead (sat_cut_left profile.values 2 8 37) (fun tail => stripKnown (tail) u137)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_left profile.values 2 9 36) (fun tail => stripKnown (tail) u138)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1074 : truth profile.values (Atom.cut 2 12 33) = false :=
    forceHead (sat_cut_left profile.values 2 12 33) (fun tail => stripKnown (tail) u141)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1078 : truth profile.values (Atom.cut 2 4 41) = false :=
    forceHead (sat_cut_left profile.values 2 4 41) (fun tail => stripKnown (tail) u133)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (sat_pool profile.values 2 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1073) u1074) u1075) u1076) u1077) u1078) u1079)
  have u1631 : truth profile.values (Atom.bad 2 0 45) = false :=
    forceHead (sat_bad_pool profile.values 2 0 45) (fun tail => stripKnown (tail) u1080)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 13 (by decide)) inv6) (fun tail => tail)
  have u46 : truth profile.values (Atom.value 0 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 13 45 (by decide)) u14) (fun tail => tail)
  have u1629 : truth profile.values (Atom.bad 0 45 63) = false :=
    forceHead (sat_bad_own profile.values 0 45 63) (fun tail => stripKnown (tail) u46)
  have u1630 : truth profile.values (Atom.bad 1 18 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 84) u1629) (fun tail => stripKnown (stripKnown (tail) u1631) u1632)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 18 63) u1630) (fun tail => tail)
  have u593 : truth profile.values (Atom.cut 1 1 18) = false :=
    forceHead (sat_cut_right profile.values 1 1 18) (fun tail => stripKnown (tail) u83)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u1276 : truth profile.values (Atom.bad 2 0 47) = false :=
    forceHead (sat_bad_pool profile.values 2 0 47) (fun tail => stripKnown (tail) u1104)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) inv6) (fun tail => tail)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u48 : truth profile.values (Atom.value 0 47) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 15 47 (by decide)) u16) (fun tail => tail)
  have u1274 : truth profile.values (Atom.bad 0 47 63) = false :=
    forceHead (sat_bad_own profile.values 0 47 63) (fun tail => stripKnown (tail) u48)
  have u1275 : truth profile.values (Atom.bad 1 16 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 81) u1274) (fun tail => stripKnown (tail) u1276)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 63) u1275) (fun tail => tail)
  have u591 : truth profile.values (Atom.cut 1 3 16) = false :=
    forceHead (sat_cut_right profile.values 1 3 16) (fun tail => stripKnown (tail) u81)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 13 29 (by decide)) u14) (fun tail => tail)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u592 : truth profile.values (Atom.cut 1 2 17) = false :=
    forceHead (sat_cut_left profile.values 1 2 17) (fun tail => stripKnown (tail) u67)
  have u594 : truth profile.values (Atom.pool 1 19) = false :=
    forceHead (sat_pool profile.values 1 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u591) u592) u593)
  have u2652 : truth profile.values (Atom.bad 1 17 19) = false :=
    forceHead (sat_bad_pool profile.values 1 17 19) (fun tail => stripKnown (tail) u594)
  have u2028 : truth profile.values (Atom.bad 1 2 19) = false :=
    forceHead (sat_bad_pool profile.values 1 2 19) (fun tail => stripKnown (tail) u594)
  have u729 : truth profile.values (Atom.cut 1 2 44) = false :=
    forceHead (sat_cut_left profile.values 1 2 44) (fun tail => stripKnown (tail) u67)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) u130)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) u131)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (sat_cut_left profile.values 2 7 16) (fun tail => stripKnown (tail) u136)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u966 : truth profile.values (Atom.cut 2 4 19) = false :=
    forceHead (sat_cut_left profile.values 2 4 19) (fun tail => stripKnown (tail) u133)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (sat_pool profile.values 2 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u963) u964) u965) u966) u967) u968) u969)
  have u1301 : truth profile.values (Atom.bad 2 0 23) = false :=
    forceHead (sat_bad_pool profile.values 2 0 23) (fun tail => stripKnown (tail) u970)
  have u1051 : truth profile.values (Atom.cut 2 8 32) = false :=
    forceHead (sat_cut_left profile.values 2 8 32) (fun tail => stripKnown (tail) u137)
  have u1052 : truth profile.values (Atom.pool 2 40) = false :=
    forceHead (sat_pool profile.values 2 40) (fun tail => stripKnown (tail) u1051)
  have u1302 : truth profile.values (Atom.bad 2 0 40) = false :=
    forceHead (sat_bad_pool profile.values 2 0 40) (fun tail => stripKnown (tail) u1052)
  have u24 : truth profile.values (Atom.value 0 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 23 (by decide)) u8) (fun tail => tail)
  have u1299 : truth profile.values (Atom.bad 0 23 63) = false :=
    forceHead (sat_bad_own profile.values 0 23 63) (fun tail => stripKnown (tail) u24)
  have u1300 : truth profile.values (Atom.bad 1 40 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 270) u1299) (fun tail => stripKnown (stripKnown (tail) u1301) u1302)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 40 63) u1300) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 40 (by decide)) (fun tail => stripKnown (tail) u105)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_left profile.values 1 8 38) (fun tail => stripKnown (tail) u73)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) u131)
  have u1058 : truth profile.values (Atom.cut 2 8 34) = false :=
    forceHead (sat_cut_left profile.values 2 8 34) (fun tail => stripKnown (tail) u137)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (sat_cut_left profile.values 2 10 32) (fun tail => stripKnown (tail) u139)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (sat_pool profile.values 2 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1057) u1058) u1059)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) u130)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (sat_cut_left profile.values 2 5 16) (fun tail => stripKnown (tail) u134)
  have u956 : truth profile.values (Atom.cut 2 4 17) = false :=
    forceHead (sat_cut_left profile.values 2 4 17) (fun tail => stripKnown (tail) u133)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (sat_pool profile.values 2 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u955) u956) u957)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 21 (by decide)) inv6) (fun tail => tail)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = false :=
    forceHead (sat_bad_own profile.values 0 21 63) (fun tail => stripKnown (tail) u22)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 273) u1665) (fun tail => stripKnown (stripKnown (tail) u1667) u1668)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_right profile.values 1 4 42) (fun tail => stripKnown (tail) u107)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 15 31 (by decide)) u16) (fun tail => tail)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (sat_cut_right profile.values 1 14 32) (fun tail => stripKnown (tail) u97)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_right profile.values 1 6 40) (fun tail => stripKnown (tail) u105)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_right profile.values 1 12 34) (fun tail => stripKnown (tail) u99)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_left profile.values 1 10 36) (fun tail => stripKnown (tail) u75)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (sat_pool profile.values 1 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u723) u724) u725) u726) u727) u728) u729)
  have u2029 : truth profile.values (Atom.bad 1 2 46) = false :=
    forceHead (sat_bad_pool profile.values 1 2 46) (fun tail => stripKnown (tail) u730)
  have u802 : truth profile.values (Atom.cut 1 16 40) = false :=
    forceHead (sat_cut_right profile.values 1 16 40) (fun tail => stripKnown (tail) u105)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) u1309) (fun tail => stripKnown (stripKnown (tail) u1311) u1312)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 63) u1310) (fun tail => tail)
  have u801 : truth profile.values (Atom.cut 1 24 32) = false :=
    forceHead (sat_cut_left profile.values 1 24 32) (fun tail => stripKnown (tail) u89)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_right profile.values 2 1 14) (fun tail => stripKnown (tail) u143)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_right profile.values 2 2 13) (fun tail => stripKnown (tail) u142)
  have u941 : truth profile.values (Atom.cut 2 3 12) = false :=
    forceHead (sat_cut_left profile.values 2 3 12) (fun tail => stripKnown (tail) u132)
  have u937 : truth profile.values (Atom.cut 2 7 8) = false :=
    forceHead (sat_cut_left profile.values 2 7 8) (fun tail => stripKnown (tail) u136)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_left profile.values 2 5 10) (fun tail => stripKnown (tail) u134)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_left profile.values 2 6 9) (fun tail => stripKnown (tail) u135)
  have u940 : truth profile.values (Atom.cut 2 4 11) = false :=
    forceHead (sat_cut_right profile.values 2 4 11) (fun tail => stripKnown (tail) u140)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (sat_pool profile.values 2 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u937) u938) u939) u940) u941) u942) u943)
  have u1279 : truth profile.values (Atom.bad 2 0 15) = false :=
    forceHead (sat_bad_pool profile.values 2 0 15) (fun tail => stripKnown (tail) u944)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7282 profile) (fun tail => stripKnown (tail) inv144)
  have u1105 : truth profile.values (Atom.cut 2 16 32) = false :=
    forceHead (sat_cut_right profile.values 2 16 32) (fun tail => stripKnown (tail) u161)
  have u1106 : truth profile.values (Atom.pool 2 48) = false :=
    forceHead (sat_pool profile.values 2 48) (fun tail => stripKnown (tail) u1105)
  have u1280 : truth profile.values (Atom.bad 2 0 48) = false :=
    forceHead (sat_bad_pool profile.values 2 0 48) (fun tail => stripKnown (tail) u1106)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = false :=
    forceHead (sat_bad_own profile.values 0 15 63) (fun tail => stripKnown (tail) u16)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 324) u1277) (fun tail => stripKnown (stripKnown (tail) u1279) u1280)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u803 : truth profile.values (Atom.cut 1 8 48) = false :=
    forceHead (sat_cut_right profile.values 1 8 48) (fun tail => stripKnown (tail) u113)
  have u804 : truth profile.values (Atom.pool 1 56) = false :=
    forceHead (sat_pool profile.values 1 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u801) u802) u803)
  have u1359 : truth profile.values (Atom.bad 1 16 56) = false :=
    forceHead (sat_bad_pool profile.values 1 16 56) (fun tail => stripKnown (tail) u804)
  have u610 : truth profile.values (Atom.cut 1 2 21) = false :=
    forceHead (sat_cut_left profile.values 1 2 21) (fun tail => stripKnown (tail) u67)
  have u605 : truth profile.values (Atom.cut 1 7 16) = false :=
    forceHead (sat_cut_right profile.values 1 7 16) (fun tail => stripKnown (tail) u81)
  have u607 : truth profile.values (Atom.cut 1 5 18) = false :=
    forceHead (sat_cut_right profile.values 1 5 18) (fun tail => stripKnown (tail) u83)
  have u1330 : truth profile.values (Atom.bad 0 7 23) = false :=
    forceHead (sat_bad_own profile.values 0 7 23) (fun tail => stripKnown (tail) u8)
  have u1329 : truth profile.values (Atom.bad 0 7 47) = false :=
    forceHead (sat_bad_own profile.values 0 7 47) (fun tail => stripKnown (tail) u8)
  have u1159 : truth profile.values (Atom.cut 2 24 32) = false :=
    forceHead (sat_cut_right profile.values 2 24 32) (fun tail => stripKnown (tail) u161)
  have u1360 : truth profile.values (Atom.bad 2 40 47) = false :=
    forceHead (sat_bad_pool profile.values 2 40 47) (fun tail => stripKnown (tail) u1104)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_left profile.values 2 2 44) (fun tail => stripKnown (tail) u131)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (sat_cut_left profile.values 2 14 32) (fun tail => stripKnown (tail) u143)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (sat_cut_left profile.values 2 8 38) (fun tail => stripKnown (tail) u137)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_left profile.values 2 10 36) (fun tail => stripKnown (tail) u139)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (sat_cut_left profile.values 2 12 34) (fun tail => stripKnown (tail) u141)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (sat_cut_left profile.values 2 4 42) (fun tail => stripKnown (tail) u133)
  have u1088 : truth profile.values (Atom.pool 2 46) = false :=
    forceHead (sat_pool profile.values 2 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1081) u1082) u1083) u1084) u1085) u1086) u1087)
  have u2210 : truth profile.values (Atom.bad 2 2 46) = false :=
    forceHead (sat_bad_pool profile.values 2 2 46) (fun tail => stripKnown (tail) u1088)
  have u951 : truth profile.values (Atom.cut 2 1 18) = false :=
    forceHead (sat_cut_left profile.values 2 1 18) (fun tail => stripKnown (tail) u130)
  have u949 : truth profile.values (Atom.cut 2 3 16) = false :=
    forceHead (sat_cut_left profile.values 2 3 16) (fun tail => stripKnown (tail) u132)
  have u950 : truth profile.values (Atom.cut 2 2 17) = false :=
    forceHead (sat_cut_left profile.values 2 2 17) (fun tail => stripKnown (tail) u131)
  have u952 : truth profile.values (Atom.pool 2 19) = false :=
    forceHead (sat_pool profile.values 2 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u949) u950) u951)
  have u3111 : truth profile.values (Atom.bad 2 17 19) = false :=
    forceHead (sat_bad_pool profile.values 2 17 19) (fun tail => stripKnown (tail) u952)
  have u2209 : truth profile.values (Atom.bad 2 2 19) = false :=
    forceHead (sat_bad_pool profile.values 2 2 19) (fun tail => stripKnown (tail) u952)
  have u1423 : truth profile.values (Atom.bad 2 0 19) = false :=
    forceHead (sat_bad_pool profile.values 2 0 19) (fun tail => stripKnown (tail) u952)
  have u1071 : truth profile.values (Atom.cut 2 4 40) = false :=
    forceHead (sat_cut_left profile.values 2 4 40) (fun tail => stripKnown (tail) u133)
  have u1070 : truth profile.values (Atom.cut 2 8 36) = false :=
    forceHead (sat_cut_left profile.values 2 8 36) (fun tail => stripKnown (tail) u137)
  have u1069 : truth profile.values (Atom.cut 2 12 32) = false :=
    forceHead (sat_cut_left profile.values 2 12 32) (fun tail => stripKnown (tail) u141)
  have u1072 : truth profile.values (Atom.pool 2 44) = false :=
    forceHead (sat_pool profile.values 2 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1069) u1070) u1071)
  have u1424 : truth profile.values (Atom.bad 2 0 44) = false :=
    forceHead (sat_bad_pool profile.values 2 0 44) (fun tail => stripKnown (tail) u1072)
  have u1161 : truth profile.values (Atom.cut 2 8 48) = false :=
    forceHead (sat_cut_left profile.values 2 8 48) (fun tail => stripKnown (tail) u137)
  have u2674 : truth profile.values (Atom.bad 0 44 63) = false :=
    forceHead (sat_bad_own profile.values 0 44 63) (fun tail => stripKnown (tail) inv45)
  have u2879 : truth profile.values (Atom.bad 0 44 61) = false :=
    forceHead (sat_bad_own profile.values 0 44 61) (fun tail => stripKnown (tail) inv45)
  have u2880 : truth profile.values (Atom.bad 0 44 46) = false :=
    forceHead (sat_bad_own profile.values 0 44 46) (fun tail => stripKnown (tail) inv45)
  have u2675 : truth profile.values (Atom.bad 1 19 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 85) u2674) (fun tail => stripKnown (stripKnown (tail) u1424) u1423)
  have u2653 : truth profile.values (Atom.bad 1 17 61) = true :=
    forceHead (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 88) u2879) u2880) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2652) u2210) u2209)
  have u3112 : truth profile.values (Atom.bad 2 17 61) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 167) u2880) u2879) u2029) u2028) (fun tail => stripKnown (tail) u3111)
  have u84 : truth profile.values (Atom.value 1 19) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 19 63) u2675) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 17 61) u2653) (fun tail => tail)
  have u146 : truth profile.values (Atom.value 2 17) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 17 61) u3112) (fun tail => tail)
  have u68 : truth profile.values (Atom.value 1 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 3 19 (by decide)) (fun tail => stripKnown (tail) u84)
  have u608 : truth profile.values (Atom.cut 1 4 19) = false :=
    forceHead (sat_cut_right profile.values 1 4 19) (fun tail => stripKnown (tail) u84)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 17 (by decide)) (fun tail => stripKnown (tail) u82)
  have u606 : truth profile.values (Atom.cut 1 6 17) = false :=
    forceHead (sat_cut_right profile.values 1 6 17) (fun tail => stripKnown (tail) u82)
  have u145 : truth profile.values (Atom.value 2 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 16 17 (by decide)) (fun tail => stripKnown (tail) u146)
  have u609 : truth profile.values (Atom.cut 1 3 20) = false :=
    forceHead (sat_cut_left profile.values 1 3 20) (fun tail => stripKnown (tail) u68)
  have u611 : truth profile.values (Atom.cut 1 1 22) = false :=
    forceHead (sat_cut_left profile.values 1 1 22) (fun tail => stripKnown (tail) u66)
  have u612 : truth profile.values (Atom.pool 1 23) = false :=
    forceHead (sat_pool profile.values 1 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u605) u606) u607) u608) u609) u610) u611)
  have u1160 : truth profile.values (Atom.cut 2 16 40) = false :=
    forceHead (sat_cut_left profile.values 2 16 40) (fun tail => stripKnown (tail) u145)
  have u1358 : truth profile.values (Atom.bad 1 16 23) = false :=
    forceHead (sat_bad_pool profile.values 1 16 23) (fun tail => stripKnown (tail) u612)
  have u1162 : truth profile.values (Atom.pool 2 56) = false :=
    forceHead (sat_pool profile.values 2 56) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1159) u1160) u1161)
  have u1361 : truth profile.values (Atom.bad 2 40 56) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 621) u1330) u1329) u1358) u1359) u1360) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_pool profile.values 2 40 56) u1361) u1162

theorem step7301 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 51), true), ((Atom.value 0 5), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv764 : truth profile.values (Atom.pool 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), true)) (List.Mem.head _) h)
  have inv6 : truth profile.values (Atom.value 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 5), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 13 (by decide)) inv6) (fun tail => tail)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 13 29 (by decide)) u14) (fun tail => tail)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u729 : truth profile.values (Atom.cut 1 2 44) = false :=
    forceHead (sat_cut_left profile.values 1 2 44) (fun tail => stripKnown (tail) u67)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) u130)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) u131)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (sat_cut_left profile.values 2 7 16) (fun tail => stripKnown (tail) u136)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u966 : truth profile.values (Atom.cut 2 4 19) = false :=
    forceHead (sat_cut_left profile.values 2 4 19) (fun tail => stripKnown (tail) u133)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (sat_pool profile.values 2 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u963) u964) u965) u966) u967) u968) u969)
  have u1301 : truth profile.values (Atom.bad 2 0 23) = false :=
    forceHead (sat_bad_pool profile.values 2 0 23) (fun tail => stripKnown (tail) u970)
  have u1051 : truth profile.values (Atom.cut 2 8 32) = false :=
    forceHead (sat_cut_left profile.values 2 8 32) (fun tail => stripKnown (tail) u137)
  have u1052 : truth profile.values (Atom.pool 2 40) = false :=
    forceHead (sat_pool profile.values 2 40) (fun tail => stripKnown (tail) u1051)
  have u1302 : truth profile.values (Atom.bad 2 0 40) = false :=
    forceHead (sat_bad_pool profile.values 2 0 40) (fun tail => stripKnown (tail) u1052)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) inv6) (fun tail => tail)
  have u24 : truth profile.values (Atom.value 0 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 23 (by decide)) u8) (fun tail => tail)
  have u1299 : truth profile.values (Atom.bad 0 23 63) = false :=
    forceHead (sat_bad_own profile.values 0 23 63) (fun tail => stripKnown (tail) u24)
  have u1300 : truth profile.values (Atom.bad 1 40 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 270) u1299) (fun tail => stripKnown (stripKnown (tail) u1301) u1302)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 40 63) u1300) (fun tail => tail)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 40 (by decide)) (fun tail => stripKnown (tail) u105)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_left profile.values 1 8 38) (fun tail => stripKnown (tail) u73)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) u131)
  have u1058 : truth profile.values (Atom.cut 2 8 34) = false :=
    forceHead (sat_cut_left profile.values 2 8 34) (fun tail => stripKnown (tail) u137)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (sat_cut_left profile.values 2 10 32) (fun tail => stripKnown (tail) u139)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (sat_pool profile.values 2 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1057) u1058) u1059)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) u130)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (sat_cut_left profile.values 2 5 16) (fun tail => stripKnown (tail) u134)
  have u956 : truth profile.values (Atom.cut 2 4 17) = false :=
    forceHead (sat_cut_left profile.values 2 4 17) (fun tail => stripKnown (tail) u133)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (sat_pool profile.values 2 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u955) u956) u957)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 21 (by decide)) inv6) (fun tail => tail)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = false :=
    forceHead (sat_bad_own profile.values 0 21 63) (fun tail => stripKnown (tail) u22)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 273) u1665) (fun tail => stripKnown (stripKnown (tail) u1667) u1668)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_right profile.values 1 4 42) (fun tail => stripKnown (tail) u107)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 15 31 (by decide)) u16) (fun tail => tail)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (sat_cut_right profile.values 1 14 32) (fun tail => stripKnown (tail) u97)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_right profile.values 1 6 40) (fun tail => stripKnown (tail) u105)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_right profile.values 1 12 34) (fun tail => stripKnown (tail) u99)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_left profile.values 1 10 36) (fun tail => stripKnown (tail) u75)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (sat_pool profile.values 1 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u723) u724) u725) u726) u727) u728) u729)
  have u2023 : truth profile.values (Atom.bad 1 34 46) = false :=
    forceHead (sat_bad_pool profile.values 1 34 46) (fun tail => stripKnown (tail) u730)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) u1309) (fun tail => stripKnown (stripKnown (tail) u1311) u1312)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 63) u1310) (fun tail => tail)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (stripKnown (step7276 profile) u89) (fun tail => tail)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7299 profile) (fun tail => stripKnown (tail) inv144)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2021 : truth profile.values (Atom.bad 0 17 29) = false :=
    forceHead (sat_bad_pool profile.values 0 17 29) (fun tail => stripKnown (tail) u284)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_left profile.values 2 2 44) (fun tail => stripKnown (tail) u131)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (sat_cut_left profile.values 2 14 32) (fun tail => stripKnown (tail) u143)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (sat_cut_left profile.values 2 8 38) (fun tail => stripKnown (tail) u137)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_left profile.values 2 10 36) (fun tail => stripKnown (tail) u139)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (sat_cut_left profile.values 2 12 34) (fun tail => stripKnown (tail) u141)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (sat_cut_left profile.values 2 4 42) (fun tail => stripKnown (tail) u133)
  have u1088 : truth profile.values (Atom.pool 2 46) = false :=
    forceHead (sat_pool profile.values 2 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1081) u1082) u1083) u1084) u1085) u1086) u1087)
  have u2025 : truth profile.values (Atom.bad 2 12 46) = false :=
    forceHead (sat_bad_pool profile.values 2 12 46) (fun tail => stripKnown (tail) u1088)
  have u2024 : truth profile.values (Atom.bad 2 12 29) = false :=
    forceHead (sat_bad_pool profile.values 2 12 29) (fun tail => stripKnown (tail) u1000)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) inv764)
  have u2022 : truth profile.values (Atom.bad 1 34 51) = false :=
    forceHead (sat_bad_pool profile.values 1 34 51) (fun tail => stripKnown (tail) inv764)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (step7297 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1595) u1594) inv144)
  have u2020 : truth profile.values (Atom.bad 0 17 51) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 318) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2021) u2022) u2023) u2024) u2025)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 33 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 17 51) u2020) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7296 profile) u36) u35) u406) u34) u399

theorem step7302 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 0 5), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv6 : truth profile.values (Atom.value 0 5) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 0 5), false)) (List.Mem.head _) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7299 profile) (fun tail => stripKnown (tail) inv144)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u409 : truth profile.values (Atom.cut 0 4 48) = false :=
    forceHead (sat_cut_left profile.values 0 4 48) (fun tail => stripKnown (tail) u5)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u407 : truth profile.values (Atom.cut 0 20 32) = false :=
    forceHead (sat_cut_right profile.values 0 20 32) (fun tail => stripKnown (tail) u33)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u408 : truth profile.values (Atom.cut 0 16 36) = false :=
    forceHead (sat_cut_left profile.values 0 16 36) (fun tail => stripKnown (tail) u17)
  have u410 : truth profile.values (Atom.pool 0 52) = false :=
    forceHead (sat_pool profile.values 0 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u407) u408) u409)
  have u2711 : truth profile.values (Atom.bad 0 36 52) = false :=
    forceHead (sat_bad_pool profile.values 0 36 52) (fun tail => stripKnown (tail) u410)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2883 : truth profile.values (Atom.bad 0 12 29) = false :=
    forceHead (sat_bad_pool profile.values 0 12 29) (fun tail => stripKnown (tail) u284)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (sat_cut_left profile.values 0 8 38) (fun tail => stripKnown (tail) u9)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) u33)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7282 profile) (fun tail => stripKnown (tail) inv144)
  have u1105 : truth profile.values (Atom.cut 2 16 32) = false :=
    forceHead (sat_cut_right profile.values 2 16 32) (fun tail => stripKnown (tail) u161)
  have u1106 : truth profile.values (Atom.pool 2 48) = false :=
    forceHead (sat_pool profile.values 2 48) (fun tail => stripKnown (tail) u1105)
  have u1280 : truth profile.values (Atom.bad 2 0 48) = false :=
    forceHead (sat_bad_pool profile.values 2 0 48) (fun tail => stripKnown (tail) u1106)
  have u1111 : truth profile.values (Atom.cut 2 18 32) = false :=
    forceHead (sat_cut_right profile.values 2 18 32) (fun tail => stripKnown (tail) u161)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u3215 : truth profile.values (Atom.bad 2 11 47) = false :=
    forceHead (sat_bad_pool profile.values 2 11 47) (fun tail => stripKnown (tail) u1104)
  have u1276 : truth profile.values (Atom.bad 2 0 47) = false :=
    forceHead (sat_bad_pool profile.values 2 0 47) (fun tail => stripKnown (tail) u1104)
  have u1051 : truth profile.values (Atom.cut 2 8 32) = false :=
    forceHead (sat_cut_left profile.values 2 8 32) (fun tail => stripKnown (tail) u137)
  have u1052 : truth profile.values (Atom.pool 2 40) = false :=
    forceHead (sat_pool profile.values 2 40) (fun tail => stripKnown (tail) u1051)
  have u1302 : truth profile.values (Atom.bad 2 0 40) = false :=
    forceHead (sat_bad_pool profile.values 2 0 40) (fun tail => stripKnown (tail) u1052)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u1271 : truth profile.values (Atom.bad 2 0 31) = false :=
    forceHead (sat_bad_pool profile.values 2 0 31) (fun tail => stripKnown (tail) u1024)
  have u971 : truth profile.values (Atom.cut 2 8 16) = false :=
    forceHead (sat_cut_left profile.values 2 8 16) (fun tail => stripKnown (tail) u137)
  have u972 : truth profile.values (Atom.pool 2 24) = false :=
    forceHead (sat_pool profile.values 2 24) (fun tail => stripKnown (tail) u971)
  have u1312 : truth profile.values (Atom.bad 2 0 24) = false :=
    forceHead (sat_bad_pool profile.values 2 0 24) (fun tail => stripKnown (tail) u972)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_left profile.values 2 2 44) (fun tail => stripKnown (tail) u131)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (sat_cut_left profile.values 2 14 32) (fun tail => stripKnown (tail) u143)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (sat_cut_left profile.values 2 8 38) (fun tail => stripKnown (tail) u137)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_left profile.values 2 10 36) (fun tail => stripKnown (tail) u139)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (sat_cut_left profile.values 2 12 34) (fun tail => stripKnown (tail) u141)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (sat_cut_left profile.values 2 4 42) (fun tail => stripKnown (tail) u133)
  have u1088 : truth profile.values (Atom.pool 2 46) = false :=
    forceHead (sat_pool profile.values 2 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1081) u1082) u1083) u1084) u1085) u1086) u1087)
  have u2214 : truth profile.values (Atom.bad 2 34 46) = false :=
    forceHead (sat_bad_pool profile.values 2 34 46) (fun tail => stripKnown (tail) u1088)
  have u1079 : truth profile.values (Atom.cut 2 1 44) = false :=
    forceHead (sat_cut_left profile.values 2 1 44) (fun tail => stripKnown (tail) u130)
  have u1073 : truth profile.values (Atom.cut 2 13 32) = false :=
    forceHead (sat_cut_left profile.values 2 13 32) (fun tail => stripKnown (tail) u142)
  have u1077 : truth profile.values (Atom.cut 2 5 40) = false :=
    forceHead (sat_cut_left profile.values 2 5 40) (fun tail => stripKnown (tail) u134)
  have u1076 : truth profile.values (Atom.cut 2 8 37) = false :=
    forceHead (sat_cut_left profile.values 2 8 37) (fun tail => stripKnown (tail) u137)
  have u1075 : truth profile.values (Atom.cut 2 9 36) = false :=
    forceHead (sat_cut_left profile.values 2 9 36) (fun tail => stripKnown (tail) u138)
  have u1074 : truth profile.values (Atom.cut 2 12 33) = false :=
    forceHead (sat_cut_left profile.values 2 12 33) (fun tail => stripKnown (tail) u141)
  have u1078 : truth profile.values (Atom.cut 2 4 41) = false :=
    forceHead (sat_cut_left profile.values 2 4 41) (fun tail => stripKnown (tail) u133)
  have u1080 : truth profile.values (Atom.pool 2 45) = false :=
    forceHead (sat_pool profile.values 2 45) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1073) u1074) u1075) u1076) u1077) u1078) u1079)
  have u1631 : truth profile.values (Atom.bad 2 0 45) = false :=
    forceHead (sat_bad_pool profile.values 2 0 45) (fun tail => stripKnown (tail) u1080)
  have u1049 : truth profile.values (Atom.cut 2 1 38) = false :=
    forceHead (sat_cut_left profile.values 2 1 38) (fun tail => stripKnown (tail) u130)
  have u1048 : truth profile.values (Atom.cut 2 2 37) = false :=
    forceHead (sat_cut_left profile.values 2 2 37) (fun tail => stripKnown (tail) u131)
  have u1047 : truth profile.values (Atom.cut 2 3 36) = false :=
    forceHead (sat_cut_left profile.values 2 3 36) (fun tail => stripKnown (tail) u132)
  have u1043 : truth profile.values (Atom.cut 2 7 32) = false :=
    forceHead (sat_cut_left profile.values 2 7 32) (fun tail => stripKnown (tail) u136)
  have u1045 : truth profile.values (Atom.cut 2 5 34) = false :=
    forceHead (sat_cut_left profile.values 2 5 34) (fun tail => stripKnown (tail) u134)
  have u1044 : truth profile.values (Atom.cut 2 6 33) = false :=
    forceHead (sat_cut_left profile.values 2 6 33) (fun tail => stripKnown (tail) u135)
  have u1046 : truth profile.values (Atom.cut 2 4 35) = false :=
    forceHead (sat_cut_left profile.values 2 4 35) (fun tail => stripKnown (tail) u133)
  have u1050 : truth profile.values (Atom.pool 2 39) = false :=
    forceHead (sat_pool profile.values 2 39) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1043) u1044) u1045) u1046) u1047) u1048) u1049)
  have u1311 : truth profile.values (Atom.bad 2 0 39) = false :=
    forceHead (sat_bad_pool profile.values 2 0 39) (fun tail => stripKnown (tail) u1050)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) u130)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) u131)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (sat_cut_left profile.values 2 7 16) (fun tail => stripKnown (tail) u136)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u966 : truth profile.values (Atom.cut 2 4 19) = false :=
    forceHead (sat_cut_left profile.values 2 4 19) (fun tail => stripKnown (tail) u133)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (sat_pool profile.values 2 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u963) u964) u965) u966) u967) u968) u969)
  have u1301 : truth profile.values (Atom.bad 2 0 23) = false :=
    forceHead (sat_bad_pool profile.values 2 0 23) (fun tail => stripKnown (tail) u970)
  have u957 : truth profile.values (Atom.cut 2 1 20) = false :=
    forceHead (sat_cut_left profile.values 2 1 20) (fun tail => stripKnown (tail) u130)
  have u955 : truth profile.values (Atom.cut 2 5 16) = false :=
    forceHead (sat_cut_left profile.values 2 5 16) (fun tail => stripKnown (tail) u134)
  have u956 : truth profile.values (Atom.cut 2 4 17) = false :=
    forceHead (sat_cut_left profile.values 2 4 17) (fun tail => stripKnown (tail) u133)
  have u958 : truth profile.values (Atom.pool 2 21) = false :=
    forceHead (sat_pool profile.values 2 21) (fun tail => stripKnown (stripKnown (stripKnown (tail) u955) u956) u957)
  have u1667 : truth profile.values (Atom.bad 2 0 21) = false :=
    forceHead (sat_bad_pool profile.values 2 0 21) (fun tail => stripKnown (tail) u958)
  have u1027 : truth profile.values (Atom.cut 2 2 32) = false :=
    forceHead (sat_cut_left profile.values 2 2 32) (fun tail => stripKnown (tail) u131)
  have u1028 : truth profile.values (Atom.pool 2 34) = false :=
    forceHead (sat_pool profile.values 2 34) (fun tail => stripKnown (tail) u1027)
  have u1622 : truth profile.values (Atom.bad 2 0 34) = false :=
    forceHead (sat_bad_pool profile.values 2 0 34) (fun tail => stripKnown (tail) u1028)
  have u947 : truth profile.values (Atom.cut 2 2 16) = false :=
    forceHead (sat_cut_left profile.values 2 2 16) (fun tail => stripKnown (tail) u131)
  have u948 : truth profile.values (Atom.pool 2 18) = false :=
    forceHead (sat_pool profile.values 2 18) (fun tail => stripKnown (tail) u947)
  have u1632 : truth profile.values (Atom.bad 2 0 18) = false :=
    forceHead (sat_bad_pool profile.values 2 0 18) (fun tail => stripKnown (tail) u948)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u1621 : truth profile.values (Atom.bad 2 0 29) = false :=
    forceHead (sat_bad_pool profile.values 2 0 29) (fun tail => stripKnown (tail) u1000)
  have u1059 : truth profile.values (Atom.cut 2 2 40) = false :=
    forceHead (sat_cut_left profile.values 2 2 40) (fun tail => stripKnown (tail) u131)
  have u1058 : truth profile.values (Atom.cut 2 8 34) = false :=
    forceHead (sat_cut_left profile.values 2 8 34) (fun tail => stripKnown (tail) u137)
  have u1057 : truth profile.values (Atom.cut 2 10 32) = false :=
    forceHead (sat_cut_left profile.values 2 10 32) (fun tail => stripKnown (tail) u139)
  have u1060 : truth profile.values (Atom.pool 2 42) = false :=
    forceHead (sat_pool profile.values 2 42) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1057) u1058) u1059)
  have u1668 : truth profile.values (Atom.bad 2 0 42) = false :=
    forceHead (sat_bad_pool profile.values 2 0 42) (fun tail => stripKnown (tail) u1060)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) u130)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) u131)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_left profile.values 2 3 24) (fun tail => stripKnown (tail) u132)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (sat_cut_left profile.values 2 8 19) (fun tail => stripKnown (tail) u137)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (sat_cut_left profile.values 2 11 16) (fun tail => stripKnown (tail) u140)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_left profile.values 2 10 17) (fun tail => stripKnown (tail) u139)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (sat_pool profile.values 2 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u982) u983) u984) u985) u986) u987)
  have u3216 : truth profile.values (Atom.bad 2 11 27) = false :=
    forceHead (sat_bad_pool profile.values 2 11 27) (fun tail => stripKnown (tail) u988)
  have u979 : truth profile.values (Atom.cut 2 2 24) = false :=
    forceHead (sat_cut_left profile.values 2 2 24) (fun tail => stripKnown (tail) u131)
  have u978 : truth profile.values (Atom.cut 2 8 18) = false :=
    forceHead (sat_cut_left profile.values 2 8 18) (fun tail => stripKnown (tail) u137)
  have u977 : truth profile.values (Atom.cut 2 10 16) = false :=
    forceHead (sat_cut_left profile.values 2 10 16) (fun tail => stripKnown (tail) u139)
  have u980 : truth profile.values (Atom.pool 2 26) = false :=
    forceHead (sat_pool profile.values 2 26) (fun tail => stripKnown (stripKnown (stripKnown (tail) u977) u978) u979)
  have u1678 : truth profile.values (Atom.bad 2 0 26) = false :=
    forceHead (sat_bad_pool profile.values 2 0 26) (fun tail => stripKnown (tail) u980)
  have u931 : truth profile.values (Atom.cut 2 1 12) = false :=
    forceHead (sat_cut_right profile.values 2 1 12) (fun tail => stripKnown (tail) u141)
  have u929 : truth profile.values (Atom.cut 2 5 8) = false :=
    forceHead (sat_cut_left profile.values 2 5 8) (fun tail => stripKnown (tail) u134)
  have u930 : truth profile.values (Atom.cut 2 4 9) = false :=
    forceHead (sat_cut_right profile.values 2 4 9) (fun tail => stripKnown (tail) u138)
  have u932 : truth profile.values (Atom.pool 2 13) = false :=
    forceHead (sat_pool profile.values 2 13) (fun tail => stripKnown (stripKnown (stripKnown (tail) u929) u930) u931)
  have u1635 : truth profile.values (Atom.bad 2 0 13) = false :=
    forceHead (sat_bad_pool profile.values 2 0 13) (fun tail => stripKnown (tail) u932)
  have u1037 : truth profile.values (Atom.cut 2 1 36) = false :=
    forceHead (sat_cut_left profile.values 2 1 36) (fun tail => stripKnown (tail) u130)
  have u1036 : truth profile.values (Atom.cut 2 4 33) = false :=
    forceHead (sat_cut_left profile.values 2 4 33) (fun tail => stripKnown (tail) u133)
  have u1035 : truth profile.values (Atom.cut 2 5 32) = false :=
    forceHead (sat_cut_left profile.values 2 5 32) (fun tail => stripKnown (tail) u134)
  have u1038 : truth profile.values (Atom.pool 2 37) = false :=
    forceHead (sat_pool profile.values 2 37) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1035) u1036) u1037)
  have u1677 : truth profile.values (Atom.bad 2 0 37) = false :=
    forceHead (sat_bad_pool profile.values 2 0 37) (fun tail => stripKnown (tail) u1038)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_right profile.values 2 1 14) (fun tail => stripKnown (tail) u143)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_right profile.values 2 2 13) (fun tail => stripKnown (tail) u142)
  have u941 : truth profile.values (Atom.cut 2 3 12) = false :=
    forceHead (sat_cut_left profile.values 2 3 12) (fun tail => stripKnown (tail) u132)
  have u937 : truth profile.values (Atom.cut 2 7 8) = false :=
    forceHead (sat_cut_left profile.values 2 7 8) (fun tail => stripKnown (tail) u136)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_left profile.values 2 5 10) (fun tail => stripKnown (tail) u134)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_left profile.values 2 6 9) (fun tail => stripKnown (tail) u135)
  have u940 : truth profile.values (Atom.cut 2 4 11) = false :=
    forceHead (sat_cut_right profile.values 2 4 11) (fun tail => stripKnown (tail) u140)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (sat_pool profile.values 2 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u937) u938) u939) u940) u941) u942) u943)
  have u1279 : truth profile.values (Atom.bad 2 0 15) = false :=
    forceHead (sat_bad_pool profile.values 2 0 15) (fun tail => stripKnown (tail) u944)
  have u1113 : truth profile.values (Atom.cut 2 2 48) = false :=
    forceHead (sat_cut_left profile.values 2 2 48) (fun tail => stripKnown (tail) u131)
  have u8 : truth profile.values (Atom.value 0 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 7 (by decide)) inv6) (fun tail => tail)
  have u14 : truth profile.values (Atom.value 0 13) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 13 (by decide)) inv6) (fun tail => tail)
  have u22 : truth profile.values (Atom.value 0 21) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 21 (by decide)) inv6) (fun tail => tail)
  have u38 : truth profile.values (Atom.value 0 37) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 5 37 (by decide)) inv6) (fun tail => tail)
  have u16 : truth profile.values (Atom.value 0 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 15 (by decide)) u8) (fun tail => tail)
  have u24 : truth profile.values (Atom.value 0 23) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 23 (by decide)) u8) (fun tail => tail)
  have u40 : truth profile.values (Atom.value 0 39) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 7 39 (by decide)) u8) (fun tail => tail)
  have u30 : truth profile.values (Atom.value 0 29) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 13 29 (by decide)) u14) (fun tail => tail)
  have u46 : truth profile.values (Atom.value 0 45) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 13 45 (by decide)) u14) (fun tail => tail)
  have u1633 : truth profile.values (Atom.bad 0 13 63) = false :=
    forceHead (sat_bad_own profile.values 0 13 63) (fun tail => stripKnown (tail) u14)
  have u1665 : truth profile.values (Atom.bad 0 21 63) = false :=
    forceHead (sat_bad_own profile.values 0 21 63) (fun tail => stripKnown (tail) u22)
  have u1675 : truth profile.values (Atom.bad 0 37 63) = false :=
    forceHead (sat_bad_own profile.values 0 37 63) (fun tail => stripKnown (tail) u38)
  have u32 : truth profile.values (Atom.value 0 31) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 15 31 (by decide)) u16) (fun tail => tail)
  have u48 : truth profile.values (Atom.value 0 47) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 0 15 47 (by decide)) u16) (fun tail => tail)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = false :=
    forceHead (sat_bad_own profile.values 0 15 63) (fun tail => stripKnown (tail) u16)
  have u1299 : truth profile.values (Atom.bad 0 23 63) = false :=
    forceHead (sat_bad_own profile.values 0 23 63) (fun tail => stripKnown (tail) u24)
  have u1309 : truth profile.values (Atom.bad 0 39 63) = false :=
    forceHead (sat_bad_own profile.values 0 39 63) (fun tail => stripKnown (tail) u40)
  have u1619 : truth profile.values (Atom.bad 0 29 63) = false :=
    forceHead (sat_bad_own profile.values 0 29 63) (fun tail => stripKnown (tail) u30)
  have u1629 : truth profile.values (Atom.bad 0 45 63) = false :=
    forceHead (sat_bad_own profile.values 0 45 63) (fun tail => stripKnown (tail) u46)
  have u1666 : truth profile.values (Atom.bad 1 42 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 273) u1665) (fun tail => stripKnown (stripKnown (tail) u1667) u1668)
  have u1676 : truth profile.values (Atom.bad 1 26 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 111) u1675) (fun tail => stripKnown (stripKnown (tail) u1677) u1678)
  have u1269 : truth profile.values (Atom.bad 0 31 63) = false :=
    forceHead (sat_bad_own profile.values 0 31 63) (fun tail => stripKnown (tail) u32)
  have u1274 : truth profile.values (Atom.bad 0 47 63) = false :=
    forceHead (sat_bad_own profile.values 0 47 63) (fun tail => stripKnown (tail) u48)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 324) u1277) (fun tail => stripKnown (stripKnown (tail) u1279) u1280)
  have u1300 : truth profile.values (Atom.bad 1 40 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 270) u1299) (fun tail => stripKnown (stripKnown (tail) u1301) u1302)
  have u1310 : truth profile.values (Atom.bad 1 24 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 108) u1309) (fun tail => stripKnown (stripKnown (tail) u1311) u1312)
  have u1620 : truth profile.values (Atom.bad 1 34 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 246) u1619) (fun tail => stripKnown (stripKnown (tail) u1621) u1622)
  have u1630 : truth profile.values (Atom.bad 1 18 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 84) u1629) (fun tail => stripKnown (stripKnown (tail) u1631) u1632)
  have u107 : truth profile.values (Atom.value 1 42) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 42 63) u1666) (fun tail => tail)
  have u91 : truth profile.values (Atom.value 1 26) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 26 63) u1676) (fun tail => tail)
  have u1270 : truth profile.values (Atom.bad 1 32 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 243) u1269) (fun tail => stripKnown (tail) u1271)
  have u1275 : truth profile.values (Atom.bad 1 16 63) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 81) u1274) (fun tail => stripKnown (tail) u1276)
  have u113 : truth profile.values (Atom.value 1 48) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 48 63) u1278) (fun tail => tail)
  have u105 : truth profile.values (Atom.value 1 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 40 63) u1300) (fun tail => tail)
  have u89 : truth profile.values (Atom.value 1 24) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 24 63) u1310) (fun tail => tail)
  have u99 : truth profile.values (Atom.value 1 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 34 63) u1620) (fun tail => tail)
  have u83 : truth profile.values (Atom.value 1 18) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 18 63) u1630) (fun tail => tail)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 42 (by decide)) (fun tail => stripKnown (tail) u107)
  have u629 : truth profile.values (Atom.cut 1 1 26) = false :=
    forceHead (sat_cut_right profile.values 1 1 26) (fun tail => stripKnown (tail) u91)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 32 63) u1270) (fun tail => tail)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 1 16 63) u1275) (fun tail => tail)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (sat_cut_right profile.values 1 3 48) (fun tail => stripKnown (tail) u113)
  have u767 : truth profile.values (Atom.cut 1 4 48) = false :=
    forceHead (sat_cut_right profile.values 1 4 48) (fun tail => stripKnown (tail) u113)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 40 (by decide)) (fun tail => stripKnown (tail) u105)
  have u627 : truth profile.values (Atom.cut 1 3 24) = false :=
    forceHead (sat_cut_right profile.values 1 3 24) (fun tail => stripKnown (tail) u89)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 34 (by decide)) (fun tail => stripKnown (tail) u99)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_right profile.values 1 17 34) (fun tail => stripKnown (tail) u99)
  have u625 : truth profile.values (Atom.cut 1 9 18) = false :=
    forceHead (sat_cut_right profile.values 1 9 18) (fun tail => stripKnown (tail) u83)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_left profile.values 1 18 33) (fun tail => stripKnown (tail) u83)
  have u624 : truth profile.values (Atom.cut 1 10 17) = false :=
    forceHead (sat_cut_left profile.values 1 10 17) (fun tail => stripKnown (tail) u75)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u765 : truth profile.values (Atom.cut 1 20 32) = false :=
    forceHead (sat_cut_right profile.values 1 20 32) (fun tail => stripKnown (tail) u97)
  have u623 : truth profile.values (Atom.cut 1 11 16) = false :=
    forceHead (sat_cut_right profile.values 1 11 16) (fun tail => stripKnown (tail) u81)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_left profile.values 1 16 35) (fun tail => stripKnown (tail) u81)
  have u766 : truth profile.values (Atom.cut 1 16 36) = false :=
    forceHead (sat_cut_left profile.values 1 16 36) (fun tail => stripKnown (tail) u81)
  have u626 : truth profile.values (Atom.cut 1 8 19) = false :=
    forceHead (sat_cut_left profile.values 1 8 19) (fun tail => stripKnown (tail) u73)
  have u628 : truth profile.values (Atom.cut 1 2 25) = false :=
    forceHead (sat_cut_left profile.values 1 2 25) (fun tail => stripKnown (tail) u67)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (sat_cut_left profile.values 1 2 49) (fun tail => stripKnown (tail) u67)
  have u630 : truth profile.values (Atom.pool 1 27) = false :=
    forceHead (sat_pool profile.values 1 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u623) u624) u625) u626) u627) u628) u629)
  have u768 : truth profile.values (Atom.pool 1 52) = false :=
    forceHead (sat_pool profile.values 1 52) (fun tail => stripKnown (stripKnown (stripKnown (tail) u765) u766) u767)
  have u1534 : truth profile.values (Atom.bad 1 16 27) = false :=
    forceHead (sat_bad_pool profile.values 1 16 27) (fun tail => stripKnown (tail) u630)
  have u1535 : truth profile.values (Atom.bad 1 16 52) = false :=
    forceHead (sat_bad_pool profile.values 1 16 52) (fun tail => stripKnown (tail) u768)
  have u2710 : truth profile.values (Atom.bad 0 36 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 143) u2711) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u1535) u1534) u3215) u3216)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 47) u2710) (fun tail => tail)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (sat_cut_right profile.values 0 10 36) (fun tail => stripKnown (tail) u37)
  have u45 : truth profile.values (Atom.value 0 44) = false :=
    forceHead (step7300 profile) (fun tail => stripKnown (stripKnown (tail) inv6) inv144)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 40 44 (by decide)) (fun tail => stripKnown (tail) u45)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (sat_cut_right profile.values 0 2 44) (fun tail => stripKnown (tail) u45)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_right profile.values 0 6 40) (fun tail => stripKnown (tail) u41)
  have u372 : truth profile.values (Atom.pool 0 46) = false :=
    forceHead (sat_pool profile.values 0 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u365) u366) u367) u368) u369) u370) u371)
  have u2884 : truth profile.values (Atom.bad 0 12 46) = false :=
    forceHead (sat_bad_pool profile.values 0 12 46) (fun tail => stripKnown (tail) u372)
  have u764 : truth profile.values (Atom.pool 1 51) = true :=
    forceHead (step7301 profile) (fun tail => stripKnown (stripKnown (tail) inv6) inv144)
  have u763 : truth profile.values (Atom.cut 1 1 50) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 51) u764) u757) u758) u759) u760) u761) u762) (fun tail => tail)
  have u66 : truth profile.values (Atom.value 1 1) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 1 50) u763) (fun tail => tail)
  have u115 : truth profile.values (Atom.value 1 50) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 1 50) u763) (fun tail => tail)
  have u82 : truth profile.values (Atom.value 1 17) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 1 17 (by decide)) u66) (fun tail => tail)
  have u1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    forceHead (sat_bad_own profile.values 1 50 63) (fun tail => stripKnown (tail) u115)
  have u2644 : truth profile.values (Atom.bad 1 17 51) = false :=
    forceHead (sat_bad_own profile.values 1 17 51) (fun tail => stripKnown (tail) u82)
  have u2645 : truth profile.values (Atom.bad 1 17 29) = false :=
    forceHead (sat_bad_own profile.values 1 17 29) (fun tail => stripKnown (tail) u82)
  have u1636 : truth profile.values (Atom.bad 2 0 50) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 327) u1633) u1634) u1635) (fun tail => tail)
  have u2213 : truth profile.values (Atom.bad 2 34 51) = true :=
    forceHead (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 574) u2883) u2884) u2645) u2644) u2214) (fun tail => tail)
  have u1114 : truth profile.values (Atom.pool 2 50) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 0 50) u1636) (fun tail => tail)
  have u163 : truth profile.values (Atom.value 2 34) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 34 51) u2213) (fun tail => tail)
  have u1112 : truth profile.values (Atom.cut 2 16 34) = true :=
    forceHead (stripKnown (stripKnown (sat_pool profile.values 2 50) u1114) u1111) (fun tail => stripKnown (tail) u1113)
  exact stripKnown (stripKnown (sat_cut_right profile.values 2 16 34) u1112) u163

theorem step7303 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 33), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv98 : truth profile.values (Atom.value 1 33) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 33), false)) (List.Mem.head _) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7299 profile) (fun tail => stripKnown (tail) inv144)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_left profile.values 0 16 33) (fun tail => stripKnown (tail) u17)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7302 profile) (fun tail => stripKnown (tail) inv144)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3018 : truth profile.values (Atom.bad 0 16 49) = false :=
    forceHead (sat_bad_pool profile.values 0 16 49) (fun tail => stripKnown (tail) u394)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (stripKnown (step7286 profile) u29) (fun tail => tail)
  have u3019 : truth profile.values (Atom.bad 0 16 30) = false :=
    forceHead (sat_bad_pool profile.values 0 16 30) (fun tail => stripKnown (tail) u292)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u2355 : truth profile.values (Atom.bad 2 14 47) = false :=
    forceHead (sat_bad_pool profile.values 2 14 47) (fun tail => stripKnown (tail) u1104)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u2356 : truth profile.values (Atom.bad 2 14 30) = false :=
    forceHead (sat_bad_pool profile.values 2 14 30) (fun tail => stripKnown (tail) u1008)
  have u2396 : truth profile.values (Atom.bad 1 33 47) = false :=
    forceHead (sat_bad_own profile.values 1 33 47) (fun tail => stripKnown (tail) inv98)
  have u2397 : truth profile.values (Atom.bad 1 33 49) = false :=
    forceHead (sat_bad_own profile.values 1 33 49) (fun tail => stripKnown (tail) inv98)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 322) u3018) u3019) u2397) u2396) u2356) u2355

theorem step7304 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 17), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv82 : truth profile.values (Atom.value 1 17) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 17), false)) (List.Mem.head _) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (step7303 profile) (fun tail => stripKnown (tail) inv144)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u751 : truth profile.values (Atom.cut 1 1 48) = false :=
    forceHead (sat_cut_left profile.values 1 1 48) (fun tail => stripKnown (tail) u66)
  have u750 : truth profile.values (Atom.cut 1 16 33) = false :=
    forceHead (sat_cut_right profile.values 1 16 33) (fun tail => stripKnown (tail) u98)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_right profile.values 1 17 32) (fun tail => stripKnown (tail) u97)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (sat_pool profile.values 1 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u749) u750) u751)
  have u2389 : truth profile.values (Atom.bad 1 17 49) = false :=
    forceHead (sat_bad_pool profile.values 1 17 49) (fun tail => stripKnown (tail) u752)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7299 profile) (fun tail => stripKnown (tail) inv144)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_left profile.values 0 16 33) (fun tail => stripKnown (tail) u17)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7302 profile) (fun tail => stripKnown (tail) inv144)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3022 : truth profile.values (Atom.bad 0 32 49) = false :=
    forceHead (sat_bad_pool profile.values 0 32 49) (fun tail => stripKnown (tail) u394)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u355 : truth profile.values (Atom.cut 0 4 40) = false :=
    forceHead (sat_cut_left profile.values 0 4 40) (fun tail => stripKnown (tail) u5)
  have u353 : truth profile.values (Atom.cut 0 12 32) = false :=
    forceHead (sat_cut_right profile.values 0 12 32) (fun tail => stripKnown (tail) u33)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u354 : truth profile.values (Atom.cut 0 8 36) = false :=
    forceHead (sat_cut_left profile.values 0 8 36) (fun tail => stripKnown (tail) u9)
  have u356 : truth profile.values (Atom.pool 0 44) = false :=
    forceHead (sat_pool profile.values 0 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u353) u354) u355)
  have u2827 : truth profile.values (Atom.bad 0 40 44) = false :=
    forceHead (sat_bad_pool profile.values 0 40 44) (fun tail => stripKnown (tail) u356)
  have u2735 : truth profile.values (Atom.bad 0 36 44) = false :=
    forceHead (sat_bad_pool profile.values 0 36 44) (fun tail => stripKnown (tail) u356)
  have u368 : truth profile.values (Atom.cut 0 8 38) = false :=
    forceHead (sat_cut_left profile.values 0 8 38) (fun tail => stripKnown (tail) u9)
  have u370 : truth profile.values (Atom.cut 0 4 42) = false :=
    forceHead (sat_cut_left profile.values 0 4 42) (fun tail => stripKnown (tail) u5)
  have u366 : truth profile.values (Atom.cut 0 12 34) = false :=
    forceHead (sat_cut_left profile.values 0 12 34) (fun tail => stripKnown (tail) u13)
  have u365 : truth profile.values (Atom.cut 0 14 32) = false :=
    forceHead (sat_cut_right profile.values 0 14 32) (fun tail => stripKnown (tail) u33)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1023 : truth profile.values (Atom.cut 2 1 30) = false :=
    forceHead (sat_cut_left profile.values 2 1 30) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1022 : truth profile.values (Atom.cut 2 2 29) = false :=
    forceHead (sat_cut_left profile.values 2 2 29) (fun tail => stripKnown (tail) u131)
  have u1021 : truth profile.values (Atom.cut 2 3 28) = false :=
    forceHead (sat_cut_left profile.values 2 3 28) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1020 : truth profile.values (Atom.cut 2 4 27) = false :=
    forceHead (sat_cut_left profile.values 2 4 27) (fun tail => stripKnown (tail) u133)
  have u1019 : truth profile.values (Atom.cut 2 5 26) = false :=
    forceHead (sat_cut_left profile.values 2 5 26) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1018 : truth profile.values (Atom.cut 2 6 25) = false :=
    forceHead (sat_cut_left profile.values 2 6 25) (fun tail => stripKnown (tail) u135)
  have u1017 : truth profile.values (Atom.cut 2 7 24) = false :=
    forceHead (sat_cut_left profile.values 2 7 24) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1010 : truth profile.values (Atom.cut 2 14 17) = false :=
    forceHead (sat_cut_left profile.values 2 14 17) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1015 : truth profile.values (Atom.cut 2 9 22) = false :=
    forceHead (sat_cut_left profile.values 2 9 22) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1014 : truth profile.values (Atom.cut 2 10 21) = false :=
    forceHead (sat_cut_left profile.values 2 10 21) (fun tail => stripKnown (tail) u139)
  have u1013 : truth profile.values (Atom.cut 2 11 20) = false :=
    forceHead (sat_cut_left profile.values 2 11 20) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1012 : truth profile.values (Atom.cut 2 12 19) = false :=
    forceHead (sat_cut_left profile.values 2 12 19) (fun tail => stripKnown (tail) u141)
  have u1011 : truth profile.values (Atom.cut 2 13 18) = false :=
    forceHead (sat_cut_left profile.values 2 13 18) (fun tail => stripKnown (tail) u142)
  have u1009 : truth profile.values (Atom.cut 2 15 16) = false :=
    forceHead (sat_cut_left profile.values 2 15 16) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1016 : truth profile.values (Atom.cut 2 8 23) = false :=
    forceHead (sat_cut_left profile.values 2 8 23) (fun tail => stripKnown (tail) u137)
  have u1024 : truth profile.values (Atom.pool 2 31) = false :=
    forceHead (sat_pool profile.values 2 31) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1009) u1010) u1011) u1012) u1013) u1014) u1015) u1016) u1017) u1018) u1019) u1020) u1021) u1022) u1023)
  have u2348 : truth profile.values (Atom.bad 2 14 31) = false :=
    forceHead (sat_bad_pool profile.values 2 14 31) (fun tail => stripKnown (tail) u1024)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_left profile.values 2 2 44) (fun tail => stripKnown (tail) u131)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (sat_cut_left profile.values 2 14 32) (fun tail => stripKnown (tail) u143)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (sat_cut_left profile.values 2 8 38) (fun tail => stripKnown (tail) u137)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_left profile.values 2 10 36) (fun tail => stripKnown (tail) u139)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (sat_cut_left profile.values 2 12 34) (fun tail => stripKnown (tail) u141)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (sat_cut_left profile.values 2 4 42) (fun tail => stripKnown (tail) u133)
  have u1088 : truth profile.values (Atom.pool 2 46) = false :=
    forceHead (sat_pool profile.values 2 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1081) u1082) u1083) u1084) u1085) u1086) u1087)
  have u2349 : truth profile.values (Atom.bad 2 14 46) = false :=
    forceHead (sat_bad_pool profile.values 2 14 46) (fun tail => stripKnown (tail) u1088)
  have u969 : truth profile.values (Atom.cut 2 1 22) = false :=
    forceHead (sat_cut_left profile.values 2 1 22) (fun tail => stripKnown (tail) u130)
  have u968 : truth profile.values (Atom.cut 2 2 21) = false :=
    forceHead (sat_cut_left profile.values 2 2 21) (fun tail => stripKnown (tail) u131)
  have u967 : truth profile.values (Atom.cut 2 3 20) = false :=
    forceHead (sat_cut_left profile.values 2 3 20) (fun tail => stripKnown (tail) u132)
  have u963 : truth profile.values (Atom.cut 2 7 16) = false :=
    forceHead (sat_cut_left profile.values 2 7 16) (fun tail => stripKnown (tail) u136)
  have u965 : truth profile.values (Atom.cut 2 5 18) = false :=
    forceHead (sat_cut_left profile.values 2 5 18) (fun tail => stripKnown (tail) u134)
  have u964 : truth profile.values (Atom.cut 2 6 17) = false :=
    forceHead (sat_cut_left profile.values 2 6 17) (fun tail => stripKnown (tail) u135)
  have u966 : truth profile.values (Atom.cut 2 4 19) = false :=
    forceHead (sat_cut_left profile.values 2 4 19) (fun tail => stripKnown (tail) u133)
  have u970 : truth profile.values (Atom.pool 2 23) = false :=
    forceHead (sat_pool profile.values 2 23) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u963) u964) u965) u966) u967) u968) u969)
  have u1554 : truth profile.values (Atom.bad 2 4 23) = false :=
    forceHead (sat_bad_pool profile.values 2 4 23) (fun tail => stripKnown (tail) u970)
  have u951 : truth profile.values (Atom.cut 2 1 18) = false :=
    forceHead (sat_cut_left profile.values 2 1 18) (fun tail => stripKnown (tail) u130)
  have u949 : truth profile.values (Atom.cut 2 3 16) = false :=
    forceHead (sat_cut_left profile.values 2 3 16) (fun tail => stripKnown (tail) u132)
  have u950 : truth profile.values (Atom.cut 2 2 17) = false :=
    forceHead (sat_cut_left profile.values 2 2 17) (fun tail => stripKnown (tail) u131)
  have u952 : truth profile.values (Atom.pool 2 19) = false :=
    forceHead (sat_pool profile.values 2 19) (fun tail => stripKnown (stripKnown (stripKnown (tail) u949) u950) u951)
  have u1423 : truth profile.values (Atom.bad 2 0 19) = false :=
    forceHead (sat_bad_pool profile.values 2 0 19) (fun tail => stripKnown (tail) u952)
  have u1071 : truth profile.values (Atom.cut 2 4 40) = false :=
    forceHead (sat_cut_left profile.values 2 4 40) (fun tail => stripKnown (tail) u133)
  have u1070 : truth profile.values (Atom.cut 2 8 36) = false :=
    forceHead (sat_cut_left profile.values 2 8 36) (fun tail => stripKnown (tail) u137)
  have u1069 : truth profile.values (Atom.cut 2 12 32) = false :=
    forceHead (sat_cut_left profile.values 2 12 32) (fun tail => stripKnown (tail) u141)
  have u1072 : truth profile.values (Atom.pool 2 44) = false :=
    forceHead (sat_pool profile.values 2 44) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1069) u1070) u1071)
  have u1555 : truth profile.values (Atom.bad 2 4 44) = false :=
    forceHead (sat_bad_pool profile.values 2 4 44) (fun tail => stripKnown (tail) u1072)
  have u1474 : truth profile.values (Atom.bad 2 8 44) = false :=
    forceHead (sat_bad_pool profile.values 2 8 44) (fun tail => stripKnown (tail) u1072)
  have u1424 : truth profile.values (Atom.bad 2 0 44) = false :=
    forceHead (sat_bad_pool profile.values 2 0 44) (fun tail => stripKnown (tail) u1072)
  have u987 : truth profile.values (Atom.cut 2 1 26) = false :=
    forceHead (sat_cut_left profile.values 2 1 26) (fun tail => stripKnown (tail) u130)
  have u986 : truth profile.values (Atom.cut 2 2 25) = false :=
    forceHead (sat_cut_left profile.values 2 2 25) (fun tail => stripKnown (tail) u131)
  have u985 : truth profile.values (Atom.cut 2 3 24) = false :=
    forceHead (sat_cut_left profile.values 2 3 24) (fun tail => stripKnown (tail) u132)
  have u984 : truth profile.values (Atom.cut 2 8 19) = false :=
    forceHead (sat_cut_left profile.values 2 8 19) (fun tail => stripKnown (tail) u137)
  have u983 : truth profile.values (Atom.cut 2 9 18) = false :=
    forceHead (sat_cut_left profile.values 2 9 18) (fun tail => stripKnown (tail) u138)
  have u981 : truth profile.values (Atom.cut 2 11 16) = false :=
    forceHead (sat_cut_left profile.values 2 11 16) (fun tail => stripKnown (tail) u140)
  have u982 : truth profile.values (Atom.cut 2 10 17) = false :=
    forceHead (sat_cut_left profile.values 2 10 17) (fun tail => stripKnown (tail) u139)
  have u988 : truth profile.values (Atom.pool 2 27) = false :=
    forceHead (sat_pool profile.values 2 27) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u981) u982) u983) u984) u985) u986) u987)
  have u1473 : truth profile.values (Atom.bad 2 8 27) = false :=
    forceHead (sat_bad_pool profile.values 2 8 27) (fun tail => stripKnown (tail) u988)
  have u84 : truth profile.values (Atom.value 1 19) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 17 19 (by decide)) inv82) (fun tail => tail)
  have u2388 : truth profile.values (Atom.bad 1 17 31) = false :=
    forceHead (sat_bad_own profile.values 1 17 31) (fun tail => stripKnown (tail) inv82)
  have u2675 : truth profile.values (Atom.bad 1 19 63) = false :=
    forceHead (sat_bad_own profile.values 1 19 63) (fun tail => stripKnown (tail) u84)
  have u2736 : truth profile.values (Atom.bad 1 19 55) = false :=
    forceHead (sat_bad_own profile.values 1 19 55) (fun tail => stripKnown (tail) u84)
  have u2737 : truth profile.values (Atom.bad 1 19 27) = false :=
    forceHead (sat_bad_own profile.values 1 19 27) (fun tail => stripKnown (tail) u84)
  have u2744 : truth profile.values (Atom.bad 1 19 23) = false :=
    forceHead (sat_bad_own profile.values 1 19 23) (fun tail => stripKnown (tail) u84)
  have u2745 : truth profile.values (Atom.bad 1 19 59) = false :=
    forceHead (sat_bad_own profile.values 1 19 59) (fun tail => stripKnown (tail) u84)
  have u3023 : truth profile.values (Atom.bad 0 32 46) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 160) u3022) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2389) u2388) u2349) u2348)
  have u2674 : truth profile.values (Atom.bad 0 44 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 85) (fun tail => stripKnown (stripKnown (stripKnown (tail) u2675) u1424) u1423)
  have u2734 : truth profile.values (Atom.bad 0 36 55) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 139) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2735) u2736) u2737) u1474) u1473)
  have u2826 : truth profile.values (Atom.bad 0 40 59) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 103) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2827) u2745) u2744) u1555) u1554)
  have u372 : truth profile.values (Atom.pool 0 46) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 32 46) u3023) (fun tail => tail)
  have u45 : truth profile.values (Atom.value 0 44) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 44 63) u2674) (fun tail => tail)
  have u37 : truth profile.values (Atom.value 0 36) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 36 55) u2734) (fun tail => tail)
  have u41 : truth profile.values (Atom.value 0 40) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 40 59) u2826) (fun tail => tail)
  have u371 : truth profile.values (Atom.cut 0 2 44) = false :=
    forceHead (sat_cut_right profile.values 0 2 44) (fun tail => stripKnown (tail) u45)
  have u367 : truth profile.values (Atom.cut 0 10 36) = false :=
    forceHead (sat_cut_right profile.values 0 10 36) (fun tail => stripKnown (tail) u37)
  have u369 : truth profile.values (Atom.cut 0 6 40) = false :=
    forceHead (sat_cut_right profile.values 0 6 40) (fun tail => stripKnown (tail) u41)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 46) u372) u365) u366) u367) u368) u369) u370) u371

theorem step7305 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 3 48), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv761 : truth profile.values (Atom.cut 1 3 48) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 48), false)) (List.Mem.head _) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7302 profile) (fun tail => stripKnown (tail) inv144)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u307 : truth profile.values (Atom.cut 0 1 30) = false :=
    forceHead (sat_cut_left profile.values 0 1 30) (fun tail => stripKnown (tail) u2)
  have u303 : truth profile.values (Atom.cut 0 5 26) = false :=
    forceHead (sat_cut_left profile.values 0 5 26) (fun tail => stripKnown (tail) u6)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7299 profile) (fun tail => stripKnown (tail) inv144)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u293 : truth profile.values (Atom.cut 0 15 16) = false :=
    forceHead (sat_cut_right profile.values 0 15 16) (fun tail => stripKnown (tail) u17)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u300 : truth profile.values (Atom.cut 0 8 23) = false :=
    forceHead (sat_cut_left profile.values 0 8 23) (fun tail => stripKnown (tail) u9)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u304 : truth profile.values (Atom.cut 0 4 27) = false :=
    forceHead (sat_cut_left profile.values 0 4 27) (fun tail => stripKnown (tail) u5)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u301 : truth profile.values (Atom.cut 0 7 24) = false :=
    forceHead (sat_cut_right profile.values 0 7 24) (fun tail => stripKnown (tail) u25)
  have u297 : truth profile.values (Atom.cut 0 11 20) = false :=
    forceHead (sat_cut_right profile.values 0 11 20) (fun tail => stripKnown (tail) u21)
  have u296 : truth profile.values (Atom.cut 0 12 19) = false :=
    forceHead (sat_cut_left profile.values 0 12 19) (fun tail => stripKnown (tail) u13)
  have u305 : truth profile.values (Atom.cut 0 3 28) = false :=
    forceHead (sat_cut_right profile.values 0 3 28) (fun tail => stripKnown (tail) u29)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u389 : truth profile.values (Atom.cut 0 16 32) = false :=
    forceHead (sat_cut_right profile.values 0 16 32) (fun tail => stripKnown (tail) u33)
  have u390 : truth profile.values (Atom.pool 0 48) = false :=
    forceHead (sat_pool profile.values 0 48) (fun tail => stripKnown (tail) u389)
  have u2791 : truth profile.values (Atom.bad 0 16 48) = false :=
    forceHead (sat_bad_pool profile.values 0 16 48) (fun tail => stripKnown (tail) u390)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7282 profile) (fun tail => stripKnown (tail) inv144)
  have u1105 : truth profile.values (Atom.cut 2 16 32) = false :=
    forceHead (sat_cut_right profile.values 2 16 32) (fun tail => stripKnown (tail) u161)
  have u1106 : truth profile.values (Atom.pool 2 48) = false :=
    forceHead (sat_pool profile.values 2 48) (fun tail => stripKnown (tail) u1105)
  have u1286 : truth profile.values (Atom.bad 2 32 48) = false :=
    forceHead (sat_bad_pool profile.values 2 32 48) (fun tail => stripKnown (tail) u1106)
  have u1280 : truth profile.values (Atom.bad 2 0 48) = false :=
    forceHead (sat_bad_pool profile.values 2 0 48) (fun tail => stripKnown (tail) u1106)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u1285 : truth profile.values (Atom.bad 2 32 47) = false :=
    forceHead (sat_bad_pool profile.values 2 32 47) (fun tail => stripKnown (tail) u1104)
  have u943 : truth profile.values (Atom.cut 2 1 14) = false :=
    forceHead (sat_cut_right profile.values 2 1 14) (fun tail => stripKnown (tail) u143)
  have u942 : truth profile.values (Atom.cut 2 2 13) = false :=
    forceHead (sat_cut_right profile.values 2 2 13) (fun tail => stripKnown (tail) u142)
  have u941 : truth profile.values (Atom.cut 2 3 12) = false :=
    forceHead (sat_cut_left profile.values 2 3 12) (fun tail => stripKnown (tail) u132)
  have u937 : truth profile.values (Atom.cut 2 7 8) = false :=
    forceHead (sat_cut_left profile.values 2 7 8) (fun tail => stripKnown (tail) u136)
  have u939 : truth profile.values (Atom.cut 2 5 10) = false :=
    forceHead (sat_cut_left profile.values 2 5 10) (fun tail => stripKnown (tail) u134)
  have u938 : truth profile.values (Atom.cut 2 6 9) = false :=
    forceHead (sat_cut_left profile.values 2 6 9) (fun tail => stripKnown (tail) u135)
  have u940 : truth profile.values (Atom.cut 2 4 11) = false :=
    forceHead (sat_cut_right profile.values 2 4 11) (fun tail => stripKnown (tail) u140)
  have u944 : truth profile.values (Atom.pool 2 15) = false :=
    forceHead (sat_pool profile.values 2 15) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u937) u938) u939) u940) u941) u942) u943)
  have u1279 : truth profile.values (Atom.bad 2 0 15) = false :=
    forceHead (sat_bad_pool profile.values 2 0 15) (fun tail => stripKnown (tail) u944)
  have u68 : truth profile.values (Atom.value 1 3) = true :=
    forceHead (stripKnown (sat_cut_left profile.values 1 3 48) inv761) (fun tail => tail)
  have u113 : truth profile.values (Atom.value 1 48) = true :=
    forceHead (stripKnown (sat_cut_right profile.values 1 3 48) inv761) (fun tail => tail)
  have u72 : truth profile.values (Atom.value 1 7) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 3 7 (by decide)) u68) (fun tail => tail)
  have u1278 : truth profile.values (Atom.bad 1 48 63) = false :=
    forceHead (sat_bad_own profile.values 1 48 63) (fun tail => stripKnown (tail) u113)
  have u80 : truth profile.values (Atom.value 1 15) = true :=
    forceHead (stripKnown (sat_mono profile.values profile.monotone 1 7 15 (by decide)) u72) (fun tail => tail)
  have u1277 : truth profile.values (Atom.bad 0 15 63) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 324) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1278) u1279) u1280)
  have u2792 : truth profile.values (Atom.bad 1 15 31) = false :=
    forceHead (sat_bad_own profile.values 1 15 31) (fun tail => stripKnown (tail) u80)
  have u2793 : truth profile.values (Atom.bad 1 15 47) = false :=
    forceHead (sat_bad_own profile.values 1 15 47) (fun tail => stripKnown (tail) u80)
  have u16 : truth profile.values (Atom.value 0 15) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 15 63) u1277) (fun tail => tail)
  have u2790 : truth profile.values (Atom.bad 0 16 31) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 526) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2791) u2792) u2793) u1286) u1285)
  have u8 : truth profile.values (Atom.value 0 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 7 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u12 : truth profile.values (Atom.value 0 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 11 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u14 : truth profile.values (Atom.value 0 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 13 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u15 : truth profile.values (Atom.value 0 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 14 15 (by decide)) (fun tail => stripKnown (tail) u16)
  have u308 : truth profile.values (Atom.pool 0 31) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 16 31) u2790) (fun tail => tail)
  have u4 : truth profile.values (Atom.value 0 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 3 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u7 : truth profile.values (Atom.value 0 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 6 7 (by decide)) (fun tail => stripKnown (tail) u8)
  have u10 : truth profile.values (Atom.value 0 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 9 11 (by decide)) (fun tail => stripKnown (tail) u12)
  have u11 : truth profile.values (Atom.value 0 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 10 11 (by decide)) (fun tail => stripKnown (tail) u12)
  have u295 : truth profile.values (Atom.cut 0 13 18) = false :=
    forceHead (sat_cut_left profile.values 0 13 18) (fun tail => stripKnown (tail) u14)
  have u294 : truth profile.values (Atom.cut 0 14 17) = false :=
    forceHead (sat_cut_left profile.values 0 14 17) (fun tail => stripKnown (tail) u15)
  have u3 : truth profile.values (Atom.value 0 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 2 3 (by decide)) (fun tail => stripKnown (tail) u4)
  have u302 : truth profile.values (Atom.cut 0 6 25) = false :=
    forceHead (sat_cut_left profile.values 0 6 25) (fun tail => stripKnown (tail) u7)
  have u299 : truth profile.values (Atom.cut 0 9 22) = false :=
    forceHead (sat_cut_left profile.values 0 9 22) (fun tail => stripKnown (tail) u10)
  have u298 : truth profile.values (Atom.cut 0 10 21) = false :=
    forceHead (sat_cut_left profile.values 0 10 21) (fun tail => stripKnown (tail) u11)
  have u306 : truth profile.values (Atom.cut 0 2 29) = false :=
    forceHead (sat_cut_left profile.values 0 2 29) (fun tail => stripKnown (tail) u3)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 0 31) u308) u293) u294) u295) u296) u297) u298) u299) u300) u301) u302) u303) u304) u305) u306) u307

theorem step7306 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 33 49), false), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv3042 : truth profile.values (Atom.bad 2 33 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 33 49), false)) (List.Mem.head _) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u161 : truth profile.values (Atom.value 2 32) = false :=
    forceHead (step7282 profile) (fun tail => stripKnown (tail) inv144)
  have u1107 : truth profile.values (Atom.cut 2 17 32) = false :=
    forceHead (sat_cut_right profile.values 2 17 32) (fun tail => stripKnown (tail) u161)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1109 : truth profile.values (Atom.cut 2 1 48) = false :=
    forceHead (sat_cut_left profile.values 2 1 48) (fun tail => stripKnown (tail) u130)
  have u162 : truth profile.values (Atom.value 2 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 2 33 49) inv3042) (fun tail => tail)
  have u1110 : truth profile.values (Atom.pool 2 49) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 2 33 49) inv3042) (fun tail => tail)
  have u1108 : truth profile.values (Atom.cut 2 16 33) = false :=
    forceHead (sat_cut_right profile.values 2 16 33) (fun tail => stripKnown (tail) u162)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 49) u1110) u1107) u1108) u1109

theorem step7307 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 1 14), true), ((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv79 : truth profile.values (Atom.value 1 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 1 14), true)) (List.Mem.head _) h)
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u761 : truth profile.values (Atom.cut 1 3 48) = false :=
    forceHead (step7305 profile) (fun tail => stripKnown (tail) inv144)
  have u82 : truth profile.values (Atom.value 1 17) = false :=
    forceHead (step7304 profile) (fun tail => stripKnown (tail) inv144)
  have u81 : truth profile.values (Atom.value 1 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 16 17 (by decide)) (fun tail => stripKnown (tail) u82)
  have u760 : truth profile.values (Atom.cut 1 16 35) = false :=
    forceHead (sat_cut_left profile.values 1 16 35) (fun tail => stripKnown (tail) u81)
  have u643 : truth profile.values (Atom.cut 1 14 16) = false :=
    forceHead (sat_cut_right profile.values 1 14 16) (fun tail => stripKnown (tail) u81)
  have u631 : truth profile.values (Atom.cut 1 12 16) = false :=
    forceHead (sat_cut_right profile.values 1 12 16) (fun tail => stripKnown (tail) u81)
  have u759 : truth profile.values (Atom.cut 1 17 34) = false :=
    forceHead (sat_cut_left profile.values 1 17 34) (fun tail => stripKnown (tail) u82)
  have u98 : truth profile.values (Atom.value 1 33) = false :=
    forceHead (step7303 profile) (fun tail => stripKnown (tail) inv144)
  have u66 : truth profile.values (Atom.value 1 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 1 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u751 : truth profile.values (Atom.cut 1 1 48) = false :=
    forceHead (sat_cut_left profile.values 1 1 48) (fun tail => stripKnown (tail) u66)
  have u750 : truth profile.values (Atom.cut 1 16 33) = false :=
    forceHead (sat_cut_right profile.values 1 16 33) (fun tail => stripKnown (tail) u98)
  have u97 : truth profile.values (Atom.value 1 32) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 32 33 (by decide)) (fun tail => stripKnown (tail) u98)
  have u749 : truth profile.values (Atom.cut 1 17 32) = false :=
    forceHead (sat_cut_right profile.values 1 17 32) (fun tail => stripKnown (tail) u97)
  have u752 : truth profile.values (Atom.pool 1 49) = false :=
    forceHead (sat_pool profile.values 1 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u749) u750) u751)
  have u2353 : truth profile.values (Atom.bad 1 16 49) = false :=
    forceHead (sat_bad_pool profile.values 1 16 49) (fun tail => stripKnown (tail) u752)
  have u757 : truth profile.values (Atom.cut 1 19 32) = false :=
    forceHead (sat_cut_right profile.values 1 19 32) (fun tail => stripKnown (tail) u97)
  have u723 : truth profile.values (Atom.cut 1 14 32) = false :=
    forceHead (sat_cut_right profile.values 1 14 32) (fun tail => stripKnown (tail) u97)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (sat_cut_left profile.values 1 1 50) (fun tail => stripKnown (tail) u66)
  have u758 : truth profile.values (Atom.cut 1 18 33) = false :=
    forceHead (sat_cut_right profile.values 1 18 33) (fun tail => stripKnown (tail) u98)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7299 profile) (fun tail => stripKnown (tail) inv144)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_left profile.values 0 16 33) (fun tail => stripKnown (tail) u17)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7302 profile) (fun tail => stripKnown (tail) inv144)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u1835 : truth profile.values (Atom.bad 0 33 49) = false :=
    forceHead (sat_bad_pool profile.values 0 33 49) (fun tail => stripKnown (tail) u394)
  have u283 : truth profile.values (Atom.cut 0 1 28) = false :=
    forceHead (sat_cut_right profile.values 0 1 28) (fun tail => stripKnown (tail) u29)
  have u13 : truth profile.values (Atom.value 0 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 12 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u5 : truth profile.values (Atom.value 0 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 4 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u282 : truth profile.values (Atom.cut 0 4 25) = false :=
    forceHead (sat_cut_left profile.values 0 4 25) (fun tail => stripKnown (tail) u5)
  have u25 : truth profile.values (Atom.value 0 24) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 24 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u281 : truth profile.values (Atom.cut 0 5 24) = false :=
    forceHead (sat_cut_right profile.values 0 5 24) (fun tail => stripKnown (tail) u25)
  have u9 : truth profile.values (Atom.value 0 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 8 12 (by decide)) (fun tail => stripKnown (tail) u13)
  have u280 : truth profile.values (Atom.cut 0 8 21) = false :=
    forceHead (sat_cut_left profile.values 0 8 21) (fun tail => stripKnown (tail) u9)
  have u278 : truth profile.values (Atom.cut 0 12 17) = false :=
    forceHead (sat_cut_left profile.values 0 12 17) (fun tail => stripKnown (tail) u13)
  have u279 : truth profile.values (Atom.cut 0 9 20) = false :=
    forceHead (sat_cut_right profile.values 0 9 20) (fun tail => stripKnown (tail) u21)
  have u277 : truth profile.values (Atom.cut 0 13 16) = false :=
    forceHead (sat_cut_right profile.values 0 13 16) (fun tail => stripKnown (tail) u17)
  have u284 : truth profile.values (Atom.pool 0 29) = false :=
    forceHead (sat_pool profile.values 0 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u277) u278) u279) u280) u281) u282) u283)
  have u2021 : truth profile.values (Atom.bad 0 17 29) = false :=
    forceHead (sat_bad_pool profile.values 0 17 29) (fun tail => stripKnown (tail) u284)
  have u399 : truth profile.values (Atom.cut 0 19 32) = false :=
    forceHead (sat_cut_right profile.values 0 19 32) (fun tail => stripKnown (tail) u33)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u2355 : truth profile.values (Atom.bad 2 14 47) = false :=
    forceHead (sat_bad_pool profile.values 2 14 47) (fun tail => stripKnown (tail) u1104)
  have u1087 : truth profile.values (Atom.cut 2 2 44) = false :=
    forceHead (sat_cut_left profile.values 2 2 44) (fun tail => stripKnown (tail) u131)
  have u1081 : truth profile.values (Atom.cut 2 14 32) = false :=
    forceHead (sat_cut_left profile.values 2 14 32) (fun tail => stripKnown (tail) u143)
  have u1085 : truth profile.values (Atom.cut 2 6 40) = false :=
    forceHead (sat_cut_left profile.values 2 6 40) (fun tail => stripKnown (tail) u135)
  have u1084 : truth profile.values (Atom.cut 2 8 38) = false :=
    forceHead (sat_cut_left profile.values 2 8 38) (fun tail => stripKnown (tail) u137)
  have u1083 : truth profile.values (Atom.cut 2 10 36) = false :=
    forceHead (sat_cut_left profile.values 2 10 36) (fun tail => stripKnown (tail) u139)
  have u1082 : truth profile.values (Atom.cut 2 12 34) = false :=
    forceHead (sat_cut_left profile.values 2 12 34) (fun tail => stripKnown (tail) u141)
  have u1086 : truth profile.values (Atom.cut 2 4 42) = false :=
    forceHead (sat_cut_left profile.values 2 4 42) (fun tail => stripKnown (tail) u133)
  have u1088 : truth profile.values (Atom.pool 2 46) = false :=
    forceHead (sat_pool profile.values 2 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1081) u1082) u1083) u1084) u1085) u1086) u1087)
  have u2025 : truth profile.values (Atom.bad 2 12 46) = false :=
    forceHead (sat_bad_pool profile.values 2 12 46) (fun tail => stripKnown (tail) u1088)
  have u1007 : truth profile.values (Atom.cut 2 2 28) = false :=
    forceHead (sat_cut_left profile.values 2 2 28) (fun tail => stripKnown (tail) u131)
  have u1006 : truth profile.values (Atom.cut 2 4 26) = false :=
    forceHead (sat_cut_left profile.values 2 4 26) (fun tail => stripKnown (tail) u133)
  have u1005 : truth profile.values (Atom.cut 2 6 24) = false :=
    forceHead (sat_cut_left profile.values 2 6 24) (fun tail => stripKnown (tail) u135)
  have u1004 : truth profile.values (Atom.cut 2 8 22) = false :=
    forceHead (sat_cut_left profile.values 2 8 22) (fun tail => stripKnown (tail) u137)
  have u1003 : truth profile.values (Atom.cut 2 10 20) = false :=
    forceHead (sat_cut_left profile.values 2 10 20) (fun tail => stripKnown (tail) u139)
  have u1001 : truth profile.values (Atom.cut 2 14 16) = false :=
    forceHead (sat_cut_left profile.values 2 14 16) (fun tail => stripKnown (tail) u143)
  have u1002 : truth profile.values (Atom.cut 2 12 18) = false :=
    forceHead (sat_cut_left profile.values 2 12 18) (fun tail => stripKnown (tail) u141)
  have u1008 : truth profile.values (Atom.pool 2 30) = false :=
    forceHead (sat_pool profile.values 2 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1001) u1002) u1003) u1004) u1005) u1006) u1007)
  have u2356 : truth profile.values (Atom.bad 2 14 30) = false :=
    forceHead (sat_bad_pool profile.values 2 14 30) (fun tail => stripKnown (tail) u1008)
  have u999 : truth profile.values (Atom.cut 2 1 28) = false :=
    forceHead (sat_cut_left profile.values 2 1 28) (fun tail => stripKnown (tail) u130)
  have u998 : truth profile.values (Atom.cut 2 4 25) = false :=
    forceHead (sat_cut_left profile.values 2 4 25) (fun tail => stripKnown (tail) u133)
  have u997 : truth profile.values (Atom.cut 2 5 24) = false :=
    forceHead (sat_cut_left profile.values 2 5 24) (fun tail => stripKnown (tail) u134)
  have u996 : truth profile.values (Atom.cut 2 8 21) = false :=
    forceHead (sat_cut_left profile.values 2 8 21) (fun tail => stripKnown (tail) u137)
  have u995 : truth profile.values (Atom.cut 2 9 20) = false :=
    forceHead (sat_cut_left profile.values 2 9 20) (fun tail => stripKnown (tail) u138)
  have u993 : truth profile.values (Atom.cut 2 13 16) = false :=
    forceHead (sat_cut_left profile.values 2 13 16) (fun tail => stripKnown (tail) u142)
  have u994 : truth profile.values (Atom.cut 2 12 17) = false :=
    forceHead (sat_cut_left profile.values 2 12 17) (fun tail => stripKnown (tail) u141)
  have u1000 : truth profile.values (Atom.pool 2 29) = false :=
    forceHead (sat_pool profile.values 2 29) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u993) u994) u995) u996) u997) u998) u999)
  have u2024 : truth profile.values (Atom.bad 2 12 29) = false :=
    forceHead (sat_bad_pool profile.values 2 12 29) (fun tail => stripKnown (tail) u1000)
  have u71 : truth profile.values (Atom.value 1 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 6 14 (by decide)) (fun tail => stripKnown (tail) inv79)
  have u75 : truth profile.values (Atom.value 1 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 10 14 (by decide)) (fun tail => stripKnown (tail) inv79)
  have u77 : truth profile.values (Atom.value 1 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 12 14 (by decide)) (fun tail => stripKnown (tail) inv79)
  have u67 : truth profile.values (Atom.value 1 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 2 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u69 : truth profile.values (Atom.value 1 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 4 6 (by decide)) (fun tail => stripKnown (tail) u71)
  have u647 : truth profile.values (Atom.cut 1 6 24) = false :=
    forceHead (sat_cut_left profile.values 1 6 24) (fun tail => stripKnown (tail) u71)
  have u727 : truth profile.values (Atom.cut 1 6 40) = false :=
    forceHead (sat_cut_left profile.values 1 6 40) (fun tail => stripKnown (tail) u71)
  have u73 : truth profile.values (Atom.value 1 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 1 8 10 (by decide)) (fun tail => stripKnown (tail) u75)
  have u645 : truth profile.values (Atom.cut 1 10 20) = false :=
    forceHead (sat_cut_left profile.values 1 10 20) (fun tail => stripKnown (tail) u75)
  have u725 : truth profile.values (Atom.cut 1 10 36) = false :=
    forceHead (sat_cut_left profile.values 1 10 36) (fun tail => stripKnown (tail) u75)
  have u644 : truth profile.values (Atom.cut 1 12 18) = false :=
    forceHead (sat_cut_left profile.values 1 12 18) (fun tail => stripKnown (tail) u77)
  have u724 : truth profile.values (Atom.cut 1 12 34) = false :=
    forceHead (sat_cut_left profile.values 1 12 34) (fun tail => stripKnown (tail) u77)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (sat_cut_left profile.values 1 2 28) (fun tail => stripKnown (tail) u67)
  have u729 : truth profile.values (Atom.cut 1 2 44) = false :=
    forceHead (sat_cut_left profile.values 1 2 44) (fun tail => stripKnown (tail) u67)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (sat_cut_left profile.values 1 2 49) (fun tail => stripKnown (tail) u67)
  have u633 : truth profile.values (Atom.cut 1 4 24) = false :=
    forceHead (sat_cut_left profile.values 1 4 24) (fun tail => stripKnown (tail) u69)
  have u648 : truth profile.values (Atom.cut 1 4 26) = false :=
    forceHead (sat_cut_left profile.values 1 4 26) (fun tail => stripKnown (tail) u69)
  have u728 : truth profile.values (Atom.cut 1 4 42) = false :=
    forceHead (sat_cut_left profile.values 1 4 42) (fun tail => stripKnown (tail) u69)
  have u632 : truth profile.values (Atom.cut 1 8 20) = false :=
    forceHead (sat_cut_left profile.values 1 8 20) (fun tail => stripKnown (tail) u73)
  have u646 : truth profile.values (Atom.cut 1 8 22) = false :=
    forceHead (sat_cut_left profile.values 1 8 22) (fun tail => stripKnown (tail) u73)
  have u726 : truth profile.values (Atom.cut 1 8 38) = false :=
    forceHead (sat_cut_left profile.values 1 8 38) (fun tail => stripKnown (tail) u73)
  have u730 : truth profile.values (Atom.pool 1 46) = false :=
    forceHead (sat_pool profile.values 1 46) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u723) u724) u725) u726) u727) u728) u729)
  have u650 : truth profile.values (Atom.pool 1 30) = false :=
    forceHead (sat_pool profile.values 1 30) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u643) u644) u645) u646) u647) u648) u649)
  have u764 : truth profile.values (Atom.pool 1 51) = false :=
    forceHead (sat_pool profile.values 1 51) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u757) u758) u759) u760) u761) u762) u763)
  have u634 : truth profile.values (Atom.pool 1 28) = false :=
    forceHead (sat_pool profile.values 1 28) (fun tail => stripKnown (stripKnown (stripKnown (tail) u631) u632) u633)
  have u2023 : truth profile.values (Atom.bad 1 34 46) = false :=
    forceHead (sat_bad_pool profile.values 1 34 46) (fun tail => stripKnown (tail) u730)
  have u2354 : truth profile.values (Atom.bad 1 16 30) = false :=
    forceHead (sat_bad_pool profile.values 1 16 30) (fun tail => stripKnown (tail) u650)
  have u1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    forceHead (sat_bad_pool profile.values 1 16 51) (fun tail => stripKnown (tail) u764)
  have u2022 : truth profile.values (Atom.bad 1 34 51) = false :=
    forceHead (sat_bad_pool profile.values 1 34 51) (fun tail => stripKnown (tail) u764)
  have u1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    forceHead (sat_bad_pool profile.values 1 16 28) (fun tail => stripKnown (tail) u634)
  have u1834 : truth profile.values (Atom.bad 0 33 47) = true :=
    forceHead (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 159) u1835) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (tail) u2353) u2354) u2355) u2356)
  have u36 : truth profile.values (Atom.value 0 35) = false :=
    forceHead (step7297 profile) (fun tail => stripKnown (stripKnown (stripKnown (tail) u1595) u1594) inv144)
  have u2020 : truth profile.values (Atom.bad 0 17 51) = true :=
    forceHead (sat_allocation_clause profile.values profile.monotone profile.fails 318) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u2021) u2022) u2023) u2024) u2025)
  have u34 : truth profile.values (Atom.value 0 33) = false :=
    forceHead (stripKnown (sat_bad_own profile.values 0 33 47) u1834) (fun tail => tail)
  have u35 : truth profile.values (Atom.value 0 34) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 34 35 (by decide)) (fun tail => stripKnown (tail) u36)
  have u406 : truth profile.values (Atom.pool 0 51) = true :=
    forceHead (stripKnown (sat_bad_pool profile.values 0 17 51) u2020) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (step7296 profile) u36) u35) u406) u34) u399

theorem step7308 (profile : BadProfile) : Sat (truth profile.values) [((Atom.value 2 15), true)] := by
  classical
  by_contra hfalse
  have inv144 : truth profile.values (Atom.value 2 15) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.value 2 15), true)) (List.Mem.head _) h)
  have u2327 : truth profile.values (Atom.bad 1 24 25) = false :=
    forceHead (step7288 profile) (fun tail => tail)
  have u136 : truth profile.values (Atom.value 2 7) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 7 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u140 : truth profile.values (Atom.value 2 11) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 11 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u142 : truth profile.values (Atom.value 2 13) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 13 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u143 : truth profile.values (Atom.value 2 14) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 14 15 (by decide)) (fun tail => stripKnown (tail) inv144)
  have u1089 : truth profile.values (Atom.cut 2 15 32) = false :=
    forceHead (sat_cut_left profile.values 2 15 32) (fun tail => stripKnown (tail) inv144)
  have u132 : truth profile.values (Atom.value 2 3) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 3 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u134 : truth profile.values (Atom.value 2 5) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 5 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u135 : truth profile.values (Atom.value 2 6) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 6 7 (by decide)) (fun tail => stripKnown (tail) u136)
  have u1097 : truth profile.values (Atom.cut 2 7 40) = false :=
    forceHead (sat_cut_left profile.values 2 7 40) (fun tail => stripKnown (tail) u136)
  have u138 : truth profile.values (Atom.value 2 9) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 9 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u139 : truth profile.values (Atom.value 2 10) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 10 11 (by decide)) (fun tail => stripKnown (tail) u140)
  have u1093 : truth profile.values (Atom.cut 2 11 36) = false :=
    forceHead (sat_cut_left profile.values 2 11 36) (fun tail => stripKnown (tail) u140)
  have u141 : truth profile.values (Atom.value 2 12) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 12 13 (by decide)) (fun tail => stripKnown (tail) u142)
  have u1091 : truth profile.values (Atom.cut 2 13 34) = false :=
    forceHead (sat_cut_left profile.values 2 13 34) (fun tail => stripKnown (tail) u142)
  have u1090 : truth profile.values (Atom.cut 2 14 33) = false :=
    forceHead (sat_cut_left profile.values 2 14 33) (fun tail => stripKnown (tail) u143)
  have u130 : truth profile.values (Atom.value 2 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 1 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u131 : truth profile.values (Atom.value 2 2) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 2 3 (by decide)) (fun tail => stripKnown (tail) u132)
  have u1101 : truth profile.values (Atom.cut 2 3 44) = false :=
    forceHead (sat_cut_left profile.values 2 3 44) (fun tail => stripKnown (tail) u132)
  have u133 : truth profile.values (Atom.value 2 4) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 4 5 (by decide)) (fun tail => stripKnown (tail) u134)
  have u1099 : truth profile.values (Atom.cut 2 5 42) = false :=
    forceHead (sat_cut_left profile.values 2 5 42) (fun tail => stripKnown (tail) u134)
  have u1098 : truth profile.values (Atom.cut 2 6 41) = false :=
    forceHead (sat_cut_left profile.values 2 6 41) (fun tail => stripKnown (tail) u135)
  have u137 : truth profile.values (Atom.value 2 8) = false :=
    forceHead (sat_mono profile.values profile.monotone 2 8 9 (by decide)) (fun tail => stripKnown (tail) u138)
  have u1095 : truth profile.values (Atom.cut 2 9 38) = false :=
    forceHead (sat_cut_left profile.values 2 9 38) (fun tail => stripKnown (tail) u138)
  have u1094 : truth profile.values (Atom.cut 2 10 37) = false :=
    forceHead (sat_cut_left profile.values 2 10 37) (fun tail => stripKnown (tail) u139)
  have u1092 : truth profile.values (Atom.cut 2 12 35) = false :=
    forceHead (sat_cut_left profile.values 2 12 35) (fun tail => stripKnown (tail) u141)
  have u1103 : truth profile.values (Atom.cut 2 1 46) = false :=
    forceHead (sat_cut_left profile.values 2 1 46) (fun tail => stripKnown (tail) u130)
  have u1102 : truth profile.values (Atom.cut 2 2 45) = false :=
    forceHead (sat_cut_left profile.values 2 2 45) (fun tail => stripKnown (tail) u131)
  have u1100 : truth profile.values (Atom.cut 2 4 43) = false :=
    forceHead (sat_cut_left profile.values 2 4 43) (fun tail => stripKnown (tail) u133)
  have u1096 : truth profile.values (Atom.cut 2 8 39) = false :=
    forceHead (sat_cut_left profile.values 2 8 39) (fun tail => stripKnown (tail) u137)
  have u1104 : truth profile.values (Atom.pool 2 47) = false :=
    forceHead (sat_pool profile.values 2 47) (fun tail => stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (tail) u1089) u1090) u1091) u1092) u1093) u1094) u1095) u1096) u1097) u1098) u1099) u1100) u1101) u1102) u1103)
  have u3041 : truth profile.values (Atom.bad 2 33 47) = false :=
    forceHead (sat_bad_pool profile.values 2 33 47) (fun tail => stripKnown (tail) u1104)
  have u33 : truth profile.values (Atom.value 0 32) = false :=
    forceHead (step7281 profile) (fun tail => stripKnown (stripKnown (tail) u2327) inv144)
  have u391 : truth profile.values (Atom.cut 0 17 32) = false :=
    forceHead (sat_cut_right profile.values 0 17 32) (fun tail => stripKnown (tail) u33)
  have u29 : truth profile.values (Atom.value 0 28) = false :=
    forceHead (step7299 profile) (fun tail => stripKnown (tail) inv144)
  have u21 : truth profile.values (Atom.value 0 20) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 20 28 (by decide)) (fun tail => stripKnown (tail) u29)
  have u292 : truth profile.values (Atom.pool 0 30) = false :=
    forceHead (stripKnown (step7286 profile) u29) (fun tail => tail)
  have u17 : truth profile.values (Atom.value 0 16) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 16 20 (by decide)) (fun tail => stripKnown (tail) u21)
  have u3019 : truth profile.values (Atom.bad 0 16 30) = false :=
    forceHead (sat_bad_pool profile.values 0 16 30) (fun tail => stripKnown (tail) u292)
  have u392 : truth profile.values (Atom.cut 0 16 33) = false :=
    forceHead (sat_cut_left profile.values 0 16 33) (fun tail => stripKnown (tail) u17)
  have u6 : truth profile.values (Atom.value 0 5) = false :=
    forceHead (step7302 profile) (fun tail => stripKnown (tail) inv144)
  have u2 : truth profile.values (Atom.value 0 1) = false :=
    forceHead (sat_mono profile.values profile.monotone 0 1 5 (by decide)) (fun tail => stripKnown (tail) u6)
  have u393 : truth profile.values (Atom.cut 0 1 48) = false :=
    forceHead (sat_cut_left profile.values 0 1 48) (fun tail => stripKnown (tail) u2)
  have u394 : truth profile.values (Atom.pool 0 49) = false :=
    forceHead (sat_pool profile.values 0 49) (fun tail => stripKnown (stripKnown (stripKnown (tail) u391) u392) u393)
  have u3018 : truth profile.values (Atom.bad 0 16 49) = false :=
    forceHead (sat_bad_pool profile.values 0 16 49) (fun tail => stripKnown (tail) u394)
  have u3042 : truth profile.values (Atom.bad 2 33 49) = false :=
    forceHead (step7306 profile) (fun tail => stripKnown (tail) inv144)
  have u79 : truth profile.values (Atom.value 1 14) = true :=
    forceHead (step7307 profile) (fun tail => stripKnown (tail) inv144)
  have u1836 : truth profile.values (Atom.bad 1 14 47) = false :=
    forceHead (sat_bad_own profile.values 1 14 47) (fun tail => stripKnown (tail) u79)
  have u1837 : truth profile.values (Atom.bad 1 14 30) = false :=
    forceHead (sat_bad_own profile.values 1 14 30) (fun tail => stripKnown (tail) u79)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 527) u3019) u3018) u1837) u1836) u3042) u3041

theorem step7311 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 15 63), false)] := by
  classical
  by_contra hfalse
  have inv3239 : truth profile.values (Atom.bad 2 15 63) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 15 63), false)) (List.Mem.head _) h)
  have u144 : truth profile.values (Atom.value 2 15) = true :=
    forceHead (step7308 profile) (fun tail => tail)
  exact stripKnown (stripKnown (sat_bad_own profile.values 2 15 63) inv3239) u144

end BinaryPMMS
