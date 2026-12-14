import PMMS.Allocation
import PMMS.Proof04
import PMMS.Proof10
import PMMS.Proof11
import PMMS.Proof12

namespace BinaryPMMS

theorem step7845 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 8 47), true), ((Atom.bad 2 16 55), true), ((Atom.bad 0 39 55), true), ((Atom.bad 1 8 24), true), ((Atom.bad 0 39 47), true)] := by
  classical
  by_contra hfalse
  have inv1325 : truth profile.values (Atom.bad 1 8 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 47), true)) (List.Mem.head _) h)
  have inv1327 : truth profile.values (Atom.bad 2 16 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 55), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1324 : truth profile.values (Atom.bad 0 39 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 39 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1326 : truth profile.values (Atom.bad 1 8 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 24), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1323 : truth profile.values (Atom.bad 0 39 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 39 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1328 : truth profile.values (Atom.bad 2 16 24) = false :=
    forceHead (step7698 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 189) inv1323) inv1324) inv1325) inv1326) inv1327) u1328

theorem step7853 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 19), true), ((Atom.bad 1 44 63), true), ((Atom.bad 0 19 63), true)] := by
  classical
  by_contra hfalse
  have inv1423 : truth profile.values (Atom.bad 2 0 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 19), true)) (List.Mem.head _) h)
  have inv1422 : truth profile.values (Atom.bad 1 44 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 44 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1421 : truth profile.values (Atom.bad 0 19 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1424 : truth profile.values (Atom.bad 2 0 44) = false :=
    forceHead (step7684 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 279) inv1421) inv1422) inv1423) u1424

theorem step7855 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 35), true), ((Atom.bad 1 28 63), true), ((Atom.bad 0 35 63), true)] := by
  classical
  by_contra hfalse
  have inv1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 35), true)) (List.Mem.head _) h)
  have inv1432 : truth profile.values (Atom.bad 1 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1431 : truth profile.values (Atom.bad 0 35 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (step7648 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 117) inv1431) inv1432) inv1433) u1434

theorem step7856 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 16 51), true), ((Atom.bad 0 35 47), true), ((Atom.bad 0 35 51), true), ((Atom.bad 1 12 28), true), ((Atom.bad 1 12 47), true)] := by
  classical
  by_contra hfalse
  have inv1449 : truth profile.values (Atom.bad 2 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 16 51), true)) (List.Mem.head _) h)
  have inv1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 47), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1448 : truth profile.values (Atom.bad 1 12 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 12 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1447 : truth profile.values (Atom.bad 1 12 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 12 47), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1450 : truth profile.values (Atom.bad 2 16 28) = false :=
    forceHead (step7649 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 198) inv1445) inv1446) inv1447) inv1448) inv1449) u1450

theorem step7860 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 8 43), true), ((Atom.bad 0 35 55), true), ((Atom.bad 1 20 55), true), ((Atom.bad 0 35 43), true), ((Atom.bad 1 20 28), true)] := by
  classical
  by_contra hfalse
  have inv1485 : truth profile.values (Atom.bad 2 8 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 8 43), true)) (List.Mem.head _) h)
  have inv1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 55), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1483 : truth profile.values (Atom.bad 1 20 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 20 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1484 : truth profile.values (Atom.bad 1 20 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 20 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1486 : truth profile.values (Atom.bad 2 8 28) = false :=
    forceHead (step7650 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 144) inv1481) inv1482) inv1483) inv1484) inv1485) u1486

theorem step7861 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 4 39), true), ((Atom.bad 1 4 28), true), ((Atom.bad 0 35 39), true), ((Atom.bad 2 24 59), true), ((Atom.bad 0 35 59), true)] := by
  classical
  by_contra hfalse
  have inv1501 : truth profile.values (Atom.bad 1 4 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 39), true)) (List.Mem.head _) h)
  have inv1502 : truth profile.values (Atom.bad 1 4 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 28), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1499 : truth profile.values (Atom.bad 0 35 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1503 : truth profile.values (Atom.bad 2 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 24 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1500 : truth profile.values (Atom.bad 0 35 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1504 : truth profile.values (Atom.bad 2 24 28) = false :=
    forceHead (step7651 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 225) inv1499) inv1500) inv1501) inv1502) inv1503) u1504

theorem step7868 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 20 55), true), ((Atom.bad 0 35 55), true), ((Atom.bad 1 8 28), true), ((Atom.bad 1 8 43), true), ((Atom.bad 0 35 43), true)] := by
  classical
  by_contra hfalse
  have inv1574 : truth profile.values (Atom.bad 2 20 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 20 55), true)) (List.Mem.head _) h)
  have inv1481 : truth profile.values (Atom.bad 0 35 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 55), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1573 : truth profile.values (Atom.bad 1 8 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1572 : truth profile.values (Atom.bad 1 8 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1482 : truth profile.values (Atom.bad 0 35 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1575 : truth profile.values (Atom.bad 2 20 28) = false :=
    forceHead (step7653 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 207) inv1482) inv1481) inv1572) inv1573) inv1574) u1575

theorem step7869 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 12 31), true), ((Atom.bad 0 19 31), true), ((Atom.bad 1 32 44), true), ((Atom.bad 1 32 51), true), ((Atom.bad 0 19 51), true)] := by
  classical
  by_contra hfalse
  have inv1589 : truth profile.values (Atom.bad 2 12 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 12 31), true)) (List.Mem.head _) h)
  have inv1425 : truth profile.values (Atom.bad 0 19 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 31), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1588 : truth profile.values (Atom.bad 1 32 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 32 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1587 : truth profile.values (Atom.bad 1 32 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 32 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1426 : truth profile.values (Atom.bad 0 19 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 19 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1590 : truth profile.values (Atom.bad 2 12 44) = false :=
    forceHead (step7690 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 315) inv1426) inv1425) inv1587) inv1588) inv1589) u1590

theorem step7870 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 12 47), true), ((Atom.bad 0 35 47), true), ((Atom.bad 1 16 28), true), ((Atom.bad 1 16 51), true), ((Atom.bad 0 35 51), true)] := by
  classical
  by_contra hfalse
  have inv1596 : truth profile.values (Atom.bad 2 12 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 12 47), true)) (List.Mem.head _) h)
  have inv1445 : truth profile.values (Atom.bad 0 35 47) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 47), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1595 : truth profile.values (Atom.bad 1 16 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1594 : truth profile.values (Atom.bad 1 16 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 16 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1446 : truth profile.values (Atom.bad 0 35 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 35 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1597 : truth profile.values (Atom.bad 2 12 28) = false :=
    forceHead (step7654 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 153) inv1446) inv1445) inv1594) inv1595) inv1596) u1597

theorem step7871 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 3 63), true), ((Atom.bad 1 0 60), true), ((Atom.bad 2 60 63), true)] := by
  classical
  by_contra hfalse
  have inv1435 : truth profile.values (Atom.bad 0 3 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 3 63), true)) (List.Mem.head _) h)
  have inv1614 : truth profile.values (Atom.bad 1 0 60) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 60), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1615 : truth profile.values (Atom.bad 2 60 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 60 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1613 : truth profile.values (Atom.bad 1 0 3) = false :=
    forceHead (step7421 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 720) inv1435) u1613) inv1614) inv1615

theorem step7873 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 13 63), true), ((Atom.bad 2 0 50), true), ((Atom.bad 1 50 63), true)] := by
  classical
  by_contra hfalse
  have inv1633 : truth profile.values (Atom.bad 0 13 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 13 63), true)) (List.Mem.head _) h)
  have inv1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 50), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1634 : truth profile.values (Atom.bad 1 50 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1635 : truth profile.values (Atom.bad 2 0 13) = false :=
    forceHead (step7664 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 327) inv1633) inv1634) u1635) inv1636

theorem step7875 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 53), true), ((Atom.bad 1 10 63), true), ((Atom.bad 0 53 63), true)] := by
  classical
  by_contra hfalse
  have inv1663 : truth profile.values (Atom.bad 2 0 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 53), true)) (List.Mem.head _) h)
  have inv1662 : truth profile.values (Atom.bad 1 10 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 10 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1661 : truth profile.values (Atom.bad 0 53 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 53 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1664 : truth profile.values (Atom.bad 2 0 10) = false :=
    forceHead (step7694 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 30) inv1661) inv1662) inv1663) u1664

theorem step7881 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 49), true), ((Atom.bad 1 14 63), true), ((Atom.bad 0 49 63), true)] := by
  classical
  by_contra hfalse
  have inv1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 49), true)) (List.Mem.head _) h)
  have inv1808 : truth profile.values (Atom.bad 1 14 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 14 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1807 : truth profile.values (Atom.bad 0 49 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    forceHead (step7671 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 39) inv1807) inv1808) inv1809) u1810

theorem step7885 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 4 54), true), ((Atom.bad 1 50 59), true), ((Atom.bad 1 50 54), true), ((Atom.bad 0 9 13), true), ((Atom.bad 0 9 59), true)] := by
  classical
  by_contra hfalse
  have inv1935 : truth profile.values (Atom.bad 2 4 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 54), true)) (List.Mem.head _) h)
  have inv1932 : truth profile.values (Atom.bad 1 50 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 59), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1933 : truth profile.values (Atom.bad 1 50 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1931 : truth profile.values (Atom.bad 0 9 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 9 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv1930 : truth profile.values (Atom.bad 0 9 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 9 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1934 : truth profile.values (Atom.bad 2 4 13) = false :=
    forceHead (step7666 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 345) inv1930) inv1931) inv1932) inv1933) u1934) inv1935

theorem step7889 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 12 62), true), ((Atom.bad 1 50 62), true), ((Atom.bad 1 50 51), true), ((Atom.bad 0 1 51), true), ((Atom.bad 0 1 13), true)] := by
  classical
  by_contra hfalse
  have inv2043 : truth profile.values (Atom.bad 2 12 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 12 62), true)) (List.Mem.head _) h)
  have inv2041 : truth profile.values (Atom.bad 1 50 62) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 62), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2040 : truth profile.values (Atom.bad 1 50 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 50 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2038 : truth profile.values (Atom.bad 0 1 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 1 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2039 : truth profile.values (Atom.bad 0 1 13) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 1 13), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2042 : truth profile.values (Atom.bad 2 12 13) = false :=
    forceHead (step7667 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 399) inv2038) inv2039) inv2040) inv2041) u2042) inv2043

theorem step7895 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 8 61), true), ((Atom.bad 2 2 55), true), ((Atom.bad 0 53 55), true), ((Atom.bad 0 53 61), true)] := by
  classical
  by_contra hfalse
  have inv2099 : truth profile.values (Atom.bad 1 8 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 8 61), true)) (List.Mem.head _) h)
  have inv2101 : truth profile.values (Atom.bad 2 2 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 55), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1707 : truth profile.values (Atom.bad 0 53 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 53 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1708 : truth profile.values (Atom.bad 0 53 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 53 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2100 : truth profile.values (Atom.bad 1 8 10) = false :=
    forceHead (step7428 profile) (fun tail => tail)
  have u2102 : truth profile.values (Atom.bad 2 2 10) = false :=
    forceHead (step7696 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 33) inv1708) inv1707) inv2099) u2100) inv2101) u2102

theorem step7897 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 58), true), ((Atom.bad 0 5 63), true), ((Atom.bad 2 58 63), true)] := by
  classical
  by_contra hfalse
  have inv2165 : truth profile.values (Atom.bad 1 0 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 58), true)) (List.Mem.head _) h)
  have inv1679 : truth profile.values (Atom.bad 0 5 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 5 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2166 : truth profile.values (Atom.bad 2 58 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 58 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2164 : truth profile.values (Atom.bad 1 0 5) = false :=
    forceHead (step7743 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 708) inv1679) u2164) inv2165) inv2166

theorem step7898 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 4 61), true), ((Atom.bad 2 2 59), true), ((Atom.bad 0 57 61), true), ((Atom.bad 0 57 59), true)] := by
  classical
  by_contra hfalse
  have inv2167 : truth profile.values (Atom.bad 1 4 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 4 61), true)) (List.Mem.head _) h)
  have inv2169 : truth profile.values (Atom.bad 2 2 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 59), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1907 : truth profile.values (Atom.bad 0 57 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 57 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv1906 : truth profile.values (Atom.bad 0 57 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 57 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have u2170 : truth profile.values (Atom.bad 2 2 6) = false :=
    forceHead (step7660 profile) (fun tail => tail)
  have u2168 : truth profile.values (Atom.bad 1 4 6) = false :=
    forceHead (step7425 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 15) inv1907) inv1906) inv2167) u2168) inv2169) u2170

theorem step7899 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 12 61), true), ((Atom.bad 2 2 51), true), ((Atom.bad 1 12 14), true), ((Atom.bad 0 49 51), true), ((Atom.bad 0 49 61), true)] := by
  classical
  by_contra hfalse
  have inv2203 : truth profile.values (Atom.bad 1 12 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 12 61), true)) (List.Mem.head _) h)
  have inv2205 : truth profile.values (Atom.bad 2 2 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 2 51), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2204 : truth profile.values (Atom.bad 1 12 14) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 12 14), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2014 : truth profile.values (Atom.bad 0 49 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2015 : truth profile.values (Atom.bad 0 49 61) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 49 61), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u2206 : truth profile.values (Atom.bad 2 2 14) = false :=
    forceHead (step7675 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 42) inv2015) inv2014) inv2203) inv2204) inv2205) u2206

theorem step7902 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 6 63), true), ((Atom.bad 0 57 63), true), ((Atom.bad 1 0 57), true)] := by
  classical
  by_contra hfalse
  have inv2277 : truth profile.values (Atom.bad 2 6 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 6 63), true)) (List.Mem.head _) h)
  have inv1761 : truth profile.values (Atom.bad 0 57 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 57 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2275 : truth profile.values (Atom.bad 1 0 57) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 57), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2276 : truth profile.values (Atom.bad 1 0 6) = false :=
    forceHead (step7426 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 24) inv1761) inv2275) u2276) inv2277

theorem step7903 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 1 0 54), true), ((Atom.bad 0 9 63), true), ((Atom.bad 2 54 63), true)] := by
  classical
  by_contra hfalse
  have inv2305 : truth profile.values (Atom.bad 1 0 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 54), true)) (List.Mem.head _) h)
  have inv1779 : truth profile.values (Atom.bad 0 9 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 9 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2306 : truth profile.values (Atom.bad 2 54 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 54 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2304 : truth profile.values (Atom.bad 1 0 9) = false :=
    forceHead (step7746 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 672) inv1779) u2304) inv2305) inv2306

theorem step7907 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 46 63), true), ((Atom.bad 1 0 46), true), ((Atom.bad 0 17 63), true)] := by
  classical
  by_contra hfalse
  have inv2352 : truth profile.values (Atom.bad 2 46 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 46 63), true)) (List.Mem.head _) h)
  have inv2351 : truth profile.values (Atom.bad 1 0 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 0 46), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv1811 : truth profile.values (Atom.bad 0 17 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 17 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u2350 : truth profile.values (Atom.bad 1 0 17) = false :=
    forceHead (step7749 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 564) inv1811) u2350) inv2351) inv2352

theorem step7912 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 49), true), ((Atom.bad 1 49 63), true), ((Atom.bad 0 14 63), true)] := by
  classical
  by_contra hfalse
  have inv1809 : truth profile.values (Atom.bad 2 0 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 49), true)) (List.Mem.head _) h)
  have inv2385 : truth profile.values (Atom.bad 1 49 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 49 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2384 : truth profile.values (Atom.bad 0 14 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 14 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1810 : truth profile.values (Atom.bad 2 0 14) = false :=
    forceHead (step7671 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 325) inv2384) inv2385) u1810) inv1809

theorem step7914 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 54), true), ((Atom.bad 0 54 63), true), ((Atom.bad 1 9 63), true)] := by
  classical
  by_contra hfalse
  have inv1782 : truth profile.values (Atom.bad 2 0 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 54), true)) (List.Mem.head _) h)
  have inv2402 : truth profile.values (Atom.bad 0 54 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 54 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2403 : truth profile.values (Atom.bad 1 9 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 9 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1781 : truth profile.values (Atom.bad 2 0 9) = false :=
    forceHead (step7691 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 28) inv2402) inv2403) inv1782) u1781

theorem step7915 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 57), true), ((Atom.bad 0 6 63), true), ((Atom.bad 1 57 63), true)] := by
  classical
  by_contra hfalse
  have inv1763 : truth profile.values (Atom.bad 2 0 57) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 57), true)) (List.Mem.head _) h)
  have inv2412 : truth profile.values (Atom.bad 0 6 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 6 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2413 : truth profile.values (Atom.bad 1 57 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 57 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1764 : truth profile.values (Atom.bad 2 0 6) = false :=
    forceHead (step7658 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 352) inv2412) inv2413) u1764) inv1763

theorem step7918 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 58), true), ((Atom.bad 1 5 63), true), ((Atom.bad 0 58 63), true)] := by
  classical
  by_contra hfalse
  have inv1682 : truth profile.values (Atom.bad 2 0 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 58), true)) (List.Mem.head _) h)
  have inv2467 : truth profile.values (Atom.bad 1 5 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 5 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2466 : truth profile.values (Atom.bad 0 58 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 58 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1681 : truth profile.values (Atom.bad 2 0 5) = false :=
    forceHead (step7655 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 10) inv2466) inv2467) inv1682) u1681

theorem step7920 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 0 50 63), true), ((Atom.bad 2 0 50), true), ((Atom.bad 1 13 63), true)] := by
  classical
  by_contra hfalse
  have inv2494 : truth profile.values (Atom.bad 0 50 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 50 63), true)) (List.Mem.head _) h)
  have inv1636 : truth profile.values (Atom.bad 2 0 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 50), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2495 : truth profile.values (Atom.bad 1 13 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 13 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1635 : truth profile.values (Atom.bad 2 0 13) = false :=
    forceHead (step7664 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 37) inv2494) inv2495) inv1636) u1635

theorem step7930 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 35), true), ((Atom.bad 0 28 63), true), ((Atom.bad 1 35 63), true)] := by
  classical
  by_contra hfalse
  have inv1433 : truth profile.values (Atom.bad 2 0 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 35), true)) (List.Mem.head _) h)
  have inv2668 : truth profile.values (Atom.bad 0 28 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 28 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2669 : truth profile.values (Atom.bad 1 35 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1434 : truth profile.values (Atom.bad 2 0 28) = false :=
    forceHead (step7648 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 247) inv2668) inv2669) u1434) inv1433

theorem step7931 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 19), true), ((Atom.bad 0 44 63), true), ((Atom.bad 1 19 63), true)] := by
  classical
  by_contra hfalse
  have inv1423 : truth profile.values (Atom.bad 2 0 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 19), true)) (List.Mem.head _) h)
  have inv2674 : truth profile.values (Atom.bad 0 44 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 44 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2675 : truth profile.values (Atom.bad 1 19 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 19 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1424 : truth profile.values (Atom.bad 2 0 44) = false :=
    forceHead (step7684 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 85) inv2674) inv2675) u1424) inv1423

theorem step7932 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 0 51), true), ((Atom.bad 0 12 63), true), ((Atom.bad 1 51 63), true)] := by
  classical
  by_contra hfalse
  have inv1419 : truth profile.values (Atom.bad 2 0 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 0 51), true)) (List.Mem.head _) h)
  have inv2676 : truth profile.values (Atom.bad 0 12 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 12 63), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2677 : truth profile.values (Atom.bad 1 51 63) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 51 63), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u1420 : truth profile.values (Atom.bad 2 0 12) = false :=
    forceHead (step7661 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 328) inv2676) inv2677) u1420) inv1419

theorem step7946 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 32 55), true), ((Atom.bad 0 8 31), true), ((Atom.bad 1 23 31), true), ((Atom.bad 0 8 40), true), ((Atom.bad 1 23 55), true)] := by
  classical
  by_contra hfalse
  have inv1307 : truth profile.values (Atom.bad 2 32 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 32 55), true)) (List.Mem.head _) h)
  have inv2770 : truth profile.values (Atom.bad 0 8 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 31), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2772 : truth profile.values (Atom.bad 1 23 31) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 23 31), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2771 : truth profile.values (Atom.bad 0 8 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 8 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2773 : truth profile.values (Atom.bad 1 23 55) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 23 55), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1308 : truth profile.values (Atom.bad 2 32 40) = false :=
    forceHead (step7701 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 580) inv2770) inv2771) inv2772) inv2773) u1308) inv1307

theorem step7950 (profile : BadProfile) : Sat (truth profile.values) [((Atom.bad 2 4 39), true), ((Atom.bad 0 24 59), true), ((Atom.bad 0 24 28), true), ((Atom.bad 1 35 59), true), ((Atom.bad 1 35 39), true)] := by
  classical
  by_contra hfalse
  have inv1562 : truth profile.values (Atom.bad 2 4 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 2 4 39), true)) (List.Mem.head _) h)
  have inv2822 : truth profile.values (Atom.bad 0 24 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 24 59), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv2823 : truth profile.values (Atom.bad 0 24 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 0 24 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv2753 : truth profile.values (Atom.bad 1 35 59) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 59), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv2752 : truth profile.values (Atom.bad 1 35 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.bad 1 35 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have u1563 : truth profile.values (Atom.bad 2 4 28) = false :=
    forceHead (step7652 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_allocation_clause profile.values profile.monotone profile.fails 265) inv2822) inv2823) inv2753) inv2752) u1563) inv1562

end BinaryPMMS
