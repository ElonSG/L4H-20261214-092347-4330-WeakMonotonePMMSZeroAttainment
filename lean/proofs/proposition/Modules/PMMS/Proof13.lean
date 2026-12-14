import PMMS.Allocation
import PMMS.Proof03
import PMMS.Proof04
import PMMS.Proof08
import PMMS.Proof11
import PMMS.Proof12

namespace BinaryPMMS

theorem step7777 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 19), false), ((Atom.cut 1 3 16), true)] := by
  classical
  by_contra hfalse
  have inv594 : truth profile.values (Atom.pool 1 19) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 19), false)) (List.Mem.head _) h)
  have inv591 : truth profile.values (Atom.cut 1 3 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u592 : truth profile.values (Atom.cut 1 2 17) = false :=
    forceHead (step7393 profile) (fun tail => tail)
  have u593 : truth profile.values (Atom.cut 1 1 18) = false :=
    forceHead (step7716 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 19) inv594) inv591) u592) u593

theorem step7778 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 5 16), true), ((Atom.pool 1 21), false), ((Atom.cut 1 4 17), true)] := by
  classical
  by_contra hfalse
  have inv597 : truth profile.values (Atom.cut 1 5 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 16), true)) (List.Mem.head _) h)
  have inv600 : truth profile.values (Atom.pool 1 21) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 21), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv598 : truth profile.values (Atom.cut 1 4 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u599 : truth profile.values (Atom.cut 1 1 20) = false :=
    forceHead (step7717 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 21) inv600) inv597) inv598) u599

theorem step7779 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 22), false), ((Atom.cut 1 4 18), true), ((Atom.cut 1 6 16), true)] := by
  classical
  by_contra hfalse
  have inv604 : truth profile.values (Atom.pool 1 22) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 22), false)) (List.Mem.head _) h)
  have inv602 : truth profile.values (Atom.cut 1 4 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 18), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv601 : truth profile.values (Atom.cut 1 6 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u603 : truth profile.values (Atom.cut 1 2 20) = false :=
    forceHead (step7394 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 22) inv604) inv601) inv602) u603

theorem step7780 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 23), false), ((Atom.cut 1 3 20), true), ((Atom.cut 1 5 18), true), ((Atom.cut 1 4 19), true), ((Atom.cut 1 7 16), true), ((Atom.cut 1 6 17), true)] := by
  classical
  by_contra hfalse
  have inv612 : truth profile.values (Atom.pool 1 23) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 23), false)) (List.Mem.head _) h)
  have inv609 : truth profile.values (Atom.cut 1 3 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 20), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv607 : truth profile.values (Atom.cut 1 5 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv608 : truth profile.values (Atom.cut 1 4 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 19), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv605 : truth profile.values (Atom.cut 1 7 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv606 : truth profile.values (Atom.cut 1 6 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u610 : truth profile.values (Atom.cut 1 2 21) = false :=
    forceHead (step7395 profile) (fun tail => tail)
  have u611 : truth profile.values (Atom.cut 1 1 22) = false :=
    forceHead (step7718 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 23) inv612) inv605) inv606) inv607) inv608) inv609) u610) u611

theorem step7781 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 25), false), ((Atom.cut 1 9 16), true), ((Atom.cut 1 8 17), true)] := by
  classical
  by_contra hfalse
  have inv618 : truth profile.values (Atom.pool 1 25) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 25), false)) (List.Mem.head _) h)
  have inv615 : truth profile.values (Atom.cut 1 9 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv616 : truth profile.values (Atom.cut 1 8 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u617 : truth profile.values (Atom.cut 1 1 24) = false :=
    forceHead (step7719 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 25) inv618) inv615) inv616) u617

theorem step7782 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 26), false), ((Atom.cut 1 10 16), true), ((Atom.cut 1 8 18), true)] := by
  classical
  by_contra hfalse
  have inv622 : truth profile.values (Atom.pool 1 26) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 26), false)) (List.Mem.head _) h)
  have inv619 : truth profile.values (Atom.cut 1 10 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 16), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv620 : truth profile.values (Atom.cut 1 8 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u621 : truth profile.values (Atom.cut 1 2 24) = false :=
    forceHead (step7396 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 26) inv622) inv619) inv620) u621

theorem step7783 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 27), false), ((Atom.cut 1 3 24), true), ((Atom.cut 1 9 18), true), ((Atom.cut 1 10 17), true), ((Atom.cut 1 8 19), true), ((Atom.cut 1 11 16), true)] := by
  classical
  by_contra hfalse
  have inv630 : truth profile.values (Atom.pool 1 27) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 27), false)) (List.Mem.head _) h)
  have inv627 : truth profile.values (Atom.cut 1 3 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv625 : truth profile.values (Atom.cut 1 9 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv624 : truth profile.values (Atom.cut 1 10 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv626 : truth profile.values (Atom.cut 1 8 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 19), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv623 : truth profile.values (Atom.cut 1 11 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 11 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u628 : truth profile.values (Atom.cut 1 2 25) = false :=
    forceHead (step7397 profile) (fun tail => tail)
  have u629 : truth profile.values (Atom.cut 1 1 26) = false :=
    forceHead (step7720 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 27) inv630) inv623) inv624) inv625) inv626) inv627) u628) u629

theorem step7784 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 5 24), true), ((Atom.pool 1 29), false), ((Atom.cut 1 13 16), true), ((Atom.cut 1 8 21), true), ((Atom.cut 1 9 20), true), ((Atom.cut 1 12 17), true), ((Atom.cut 1 4 25), true)] := by
  classical
  by_contra hfalse
  have inv639 : truth profile.values (Atom.cut 1 5 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 24), true)) (List.Mem.head _) h)
  have inv642 : truth profile.values (Atom.pool 1 29) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 29), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv635 : truth profile.values (Atom.cut 1 13 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv638 : truth profile.values (Atom.cut 1 8 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv637 : truth profile.values (Atom.cut 1 9 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv636 : truth profile.values (Atom.cut 1 12 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv640 : truth profile.values (Atom.cut 1 4 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 25), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u641 : truth profile.values (Atom.cut 1 1 28) = false :=
    forceHead (step7721 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 29) inv642) inv635) inv636) inv637) inv638) inv639) inv640) u641

theorem step7785 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 30), false), ((Atom.cut 1 6 24), true), ((Atom.cut 1 4 26), true), ((Atom.cut 1 8 22), true), ((Atom.cut 1 10 20), true), ((Atom.cut 1 12 18), true), ((Atom.cut 1 14 16), true)] := by
  classical
  by_contra hfalse
  have inv650 : truth profile.values (Atom.pool 1 30) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 30), false)) (List.Mem.head _) h)
  have inv647 : truth profile.values (Atom.cut 1 6 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 24), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv648 : truth profile.values (Atom.cut 1 4 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv646 : truth profile.values (Atom.cut 1 8 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv645 : truth profile.values (Atom.cut 1 10 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv644 : truth profile.values (Atom.cut 1 12 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv643 : truth profile.values (Atom.cut 1 14 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 14 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u649 : truth profile.values (Atom.cut 1 2 28) = false :=
    forceHead (step7398 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 30) inv650) inv643) inv644) inv645) inv646) inv647) inv648) u649

theorem step7786 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 7 24), true), ((Atom.cut 1 6 25), true), ((Atom.cut 1 9 22), true), ((Atom.cut 1 15 16), true), ((Atom.cut 1 12 19), true), ((Atom.cut 1 10 21), true), ((Atom.cut 1 14 17), true), ((Atom.cut 1 13 18), true), ((Atom.cut 1 8 23), true), ((Atom.pool 1 31), false), ((Atom.cut 1 11 20), true), ((Atom.cut 1 3 28), true), ((Atom.cut 1 4 27), true), ((Atom.cut 1 5 26), true)] := by
  classical
  by_contra hfalse
  have inv659 : truth profile.values (Atom.cut 1 7 24) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 24), true)) (List.Mem.head _) h)
  have inv660 : truth profile.values (Atom.cut 1 6 25) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 25), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv657 : truth profile.values (Atom.cut 1 9 22) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 22), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv651 : truth profile.values (Atom.cut 1 15 16) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 15 16), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv654 : truth profile.values (Atom.cut 1 12 19) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 19), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv656 : truth profile.values (Atom.cut 1 10 21) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 21), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv652 : truth profile.values (Atom.cut 1 14 17) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 14 17), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv653 : truth profile.values (Atom.cut 1 13 18) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 18), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv658 : truth profile.values (Atom.cut 1 8 23) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 23), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv666 : truth profile.values (Atom.pool 1 31) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 31), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv655 : truth profile.values (Atom.cut 1 11 20) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 11 20), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv663 : truth profile.values (Atom.cut 1 3 28) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 28), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv662 : truth profile.values (Atom.cut 1 4 27) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 27), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv661 : truth profile.values (Atom.cut 1 5 26) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 26), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have u665 : truth profile.values (Atom.cut 1 1 30) = false :=
    forceHead (step7722 profile) (fun tail => tail)
  have u664 : truth profile.values (Atom.cut 1 2 29) = false :=
    forceHead (step7399 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 31) inv666) inv651) inv652) inv653) inv654) inv655) inv656) inv657) inv658) inv659) inv660) inv661) inv662) inv663) u664) u665

theorem step7787 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 35), false), ((Atom.cut 1 3 32), true)] := by
  classical
  by_contra hfalse
  have inv674 : truth profile.values (Atom.pool 1 35) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 35), false)) (List.Mem.head _) h)
  have inv671 : truth profile.values (Atom.cut 1 3 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have u672 : truth profile.values (Atom.cut 1 2 33) = false :=
    forceHead (step7401 profile) (fun tail => tail)
  have u673 : truth profile.values (Atom.cut 1 1 34) = false :=
    forceHead (step7724 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 35) inv674) inv671) u672) u673

theorem step7788 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 37), false), ((Atom.cut 1 4 33), true), ((Atom.cut 1 5 32), true)] := by
  classical
  by_contra hfalse
  have inv680 : truth profile.values (Atom.pool 1 37) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 37), false)) (List.Mem.head _) h)
  have inv678 : truth profile.values (Atom.cut 1 4 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 33), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv677 : truth profile.values (Atom.cut 1 5 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u679 : truth profile.values (Atom.cut 1 1 36) = false :=
    forceHead (step7725 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 37) inv680) inv677) inv678) u679

theorem step7789 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 38), false), ((Atom.cut 1 6 32), true), ((Atom.cut 1 4 34), true)] := by
  classical
  by_contra hfalse
  have inv684 : truth profile.values (Atom.pool 1 38) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 38), false)) (List.Mem.head _) h)
  have inv681 : truth profile.values (Atom.cut 1 6 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv682 : truth profile.values (Atom.cut 1 4 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u683 : truth profile.values (Atom.cut 1 2 36) = false :=
    forceHead (step7402 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 38) inv684) inv681) inv682) u683

theorem step7790 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 3 36), true), ((Atom.pool 1 39), false), ((Atom.cut 1 4 35), true), ((Atom.cut 1 7 32), true), ((Atom.cut 1 5 34), true), ((Atom.cut 1 6 33), true)] := by
  classical
  by_contra hfalse
  have inv689 : truth profile.values (Atom.cut 1 3 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 36), true)) (List.Mem.head _) h)
  have inv692 : truth profile.values (Atom.pool 1 39) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 39), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv688 : truth profile.values (Atom.cut 1 4 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv685 : truth profile.values (Atom.cut 1 7 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv687 : truth profile.values (Atom.cut 1 5 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv686 : truth profile.values (Atom.cut 1 6 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u690 : truth profile.values (Atom.cut 1 2 37) = false :=
    forceHead (step7403 profile) (fun tail => tail)
  have u691 : truth profile.values (Atom.cut 1 1 38) = false :=
    forceHead (step7726 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 39) inv692) inv685) inv686) inv687) inv688) inv689) u690) u691

theorem step7791 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 41), false), ((Atom.cut 1 9 32), true), ((Atom.cut 1 8 33), true)] := by
  classical
  by_contra hfalse
  have inv698 : truth profile.values (Atom.pool 1 41) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 41), false)) (List.Mem.head _) h)
  have inv695 : truth profile.values (Atom.cut 1 9 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv696 : truth profile.values (Atom.cut 1 8 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u697 : truth profile.values (Atom.cut 1 1 40) = false :=
    forceHead (step7727 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 41) inv698) inv695) inv696) u697

theorem step7792 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 42), false), ((Atom.cut 1 10 32), true), ((Atom.cut 1 8 34), true)] := by
  classical
  by_contra hfalse
  have inv702 : truth profile.values (Atom.pool 1 42) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 42), false)) (List.Mem.head _) h)
  have inv699 : truth profile.values (Atom.cut 1 10 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv700 : truth profile.values (Atom.cut 1 8 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u701 : truth profile.values (Atom.cut 1 2 40) = false :=
    forceHead (step7404 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 42) inv702) inv699) inv700) u701

theorem step7793 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 43), false), ((Atom.cut 1 3 40), true), ((Atom.cut 1 8 35), true), ((Atom.cut 1 11 32), true), ((Atom.cut 1 10 33), true), ((Atom.cut 1 9 34), true)] := by
  classical
  by_contra hfalse
  have inv710 : truth profile.values (Atom.pool 1 43) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 43), false)) (List.Mem.head _) h)
  have inv707 : truth profile.values (Atom.cut 1 3 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 40), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv706 : truth profile.values (Atom.cut 1 8 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv703 : truth profile.values (Atom.cut 1 11 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 11 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv704 : truth profile.values (Atom.cut 1 10 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv705 : truth profile.values (Atom.cut 1 9 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u708 : truth profile.values (Atom.cut 1 2 41) = false :=
    forceHead (step7405 profile) (fun tail => tail)
  have u709 : truth profile.values (Atom.cut 1 1 42) = false :=
    forceHead (step7728 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 43) inv710) inv703) inv704) inv705) inv706) inv707) u708) u709

theorem step7794 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 45), false), ((Atom.cut 1 4 41), true), ((Atom.cut 1 13 32), true), ((Atom.cut 1 12 33), true), ((Atom.cut 1 8 37), true), ((Atom.cut 1 9 36), true), ((Atom.cut 1 5 40), true)] := by
  classical
  by_contra hfalse
  have inv722 : truth profile.values (Atom.pool 1 45) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 45), false)) (List.Mem.head _) h)
  have inv720 : truth profile.values (Atom.cut 1 4 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 41), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv715 : truth profile.values (Atom.cut 1 13 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv716 : truth profile.values (Atom.cut 1 12 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv718 : truth profile.values (Atom.cut 1 8 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv717 : truth profile.values (Atom.cut 1 9 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv719 : truth profile.values (Atom.cut 1 5 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u721 : truth profile.values (Atom.cut 1 1 44) = false :=
    forceHead (step7729 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 45) inv722) inv715) inv716) inv717) inv718) inv719) inv720) u721

theorem step7795 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 6 40), true), ((Atom.pool 1 46), false), ((Atom.cut 1 4 42), true), ((Atom.cut 1 12 34), true), ((Atom.cut 1 14 32), true), ((Atom.cut 1 8 38), true), ((Atom.cut 1 10 36), true)] := by
  classical
  by_contra hfalse
  have inv727 : truth profile.values (Atom.cut 1 6 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 40), true)) (List.Mem.head _) h)
  have inv730 : truth profile.values (Atom.pool 1 46) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 46), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv728 : truth profile.values (Atom.cut 1 4 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv724 : truth profile.values (Atom.cut 1 12 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv723 : truth profile.values (Atom.cut 1 14 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 14 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv726 : truth profile.values (Atom.cut 1 8 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv725 : truth profile.values (Atom.cut 1 10 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u729 : truth profile.values (Atom.cut 1 2 44) = false :=
    forceHead (step7406 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 46) inv730) inv723) inv724) inv725) inv726) inv727) inv728) u729

theorem step7796 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 11 36), true), ((Atom.cut 1 6 41), true), ((Atom.cut 1 15 32), true), ((Atom.cut 1 13 34), true), ((Atom.cut 1 12 35), true), ((Atom.cut 1 14 33), true), ((Atom.cut 1 4 43), true), ((Atom.cut 1 10 37), true), ((Atom.cut 1 8 39), true), ((Atom.cut 1 9 38), true), ((Atom.cut 1 7 40), true), ((Atom.cut 1 5 42), true), ((Atom.pool 1 47), false), ((Atom.cut 1 3 44), true)] := by
  classical
  by_contra hfalse
  have inv735 : truth profile.values (Atom.cut 1 11 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 11 36), true)) (List.Mem.head _) h)
  have inv740 : truth profile.values (Atom.cut 1 6 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 41), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv731 : truth profile.values (Atom.cut 1 15 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 15 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv733 : truth profile.values (Atom.cut 1 13 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv734 : truth profile.values (Atom.cut 1 12 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv732 : truth profile.values (Atom.cut 1 14 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 14 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv742 : truth profile.values (Atom.cut 1 4 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv736 : truth profile.values (Atom.cut 1 10 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv738 : truth profile.values (Atom.cut 1 8 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv737 : truth profile.values (Atom.cut 1 9 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv739 : truth profile.values (Atom.cut 1 7 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv741 : truth profile.values (Atom.cut 1 5 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv746 : truth profile.values (Atom.pool 1 47) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 47), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv743 : truth profile.values (Atom.cut 1 3 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have u744 : truth profile.values (Atom.cut 1 2 45) = false :=
    forceHead (step7407 profile) (fun tail => tail)
  have u745 : truth profile.values (Atom.cut 1 1 46) = false :=
    forceHead (step7730 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 47) inv746) inv731) inv732) inv733) inv734) inv735) inv736) inv737) inv738) inv739) inv740) inv741) inv742) inv743) u744) u745

theorem step7797 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 49), false), ((Atom.cut 1 16 33), true), ((Atom.cut 1 17 32), true)] := by
  classical
  by_contra hfalse
  have inv752 : truth profile.values (Atom.pool 1 49) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 49), false)) (List.Mem.head _) h)
  have inv750 : truth profile.values (Atom.cut 1 16 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 33), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv749 : truth profile.values (Atom.cut 1 17 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u751 : truth profile.values (Atom.cut 1 1 48) = false :=
    forceHead (step7731 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 49) inv752) inv749) inv750) u751

theorem step7798 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 50), false), ((Atom.cut 1 18 32), true), ((Atom.cut 1 16 34), true)] := by
  classical
  by_contra hfalse
  have inv756 : truth profile.values (Atom.pool 1 50) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 50), false)) (List.Mem.head _) h)
  have inv753 : truth profile.values (Atom.cut 1 18 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 18 32), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv754 : truth profile.values (Atom.cut 1 16 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u755 : truth profile.values (Atom.cut 1 2 48) = false :=
    forceHead (step7408 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 50) inv756) inv753) inv754) u755

theorem step7799 (profile : BadProfile) : Sat (truth profile.values) [((Atom.pool 1 51), false), ((Atom.cut 1 3 48), true), ((Atom.cut 1 17 34), true), ((Atom.cut 1 19 32), true), ((Atom.cut 1 18 33), true), ((Atom.cut 1 16 35), true)] := by
  classical
  by_contra hfalse
  have inv764 : truth profile.values (Atom.pool 1 51) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 51), false)) (List.Mem.head _) h)
  have inv761 : truth profile.values (Atom.cut 1 3 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 48), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv759 : truth profile.values (Atom.cut 1 17 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv757 : truth profile.values (Atom.cut 1 19 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 19 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv758 : truth profile.values (Atom.cut 1 18 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 18 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv760 : truth profile.values (Atom.cut 1 16 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have u763 : truth profile.values (Atom.cut 1 1 50) = false :=
    forceHead (step7732 profile) (fun tail => tail)
  have u762 : truth profile.values (Atom.cut 1 2 49) = false :=
    forceHead (step7409 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 51) inv764) inv757) inv758) inv759) inv760) inv761) u762) u763

theorem step7800 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 20 33), true), ((Atom.pool 1 53), false), ((Atom.cut 1 17 36), true), ((Atom.cut 1 5 48), true), ((Atom.cut 1 4 49), true), ((Atom.cut 1 21 32), true), ((Atom.cut 1 16 37), true)] := by
  classical
  by_contra hfalse
  have inv770 : truth profile.values (Atom.cut 1 20 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 33), true)) (List.Mem.head _) h)
  have inv776 : truth profile.values (Atom.pool 1 53) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 53), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv771 : truth profile.values (Atom.cut 1 17 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv773 : truth profile.values (Atom.cut 1 5 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv774 : truth profile.values (Atom.cut 1 4 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv769 : truth profile.values (Atom.cut 1 21 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 21 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv772 : truth profile.values (Atom.cut 1 16 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 37), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u775 : truth profile.values (Atom.cut 1 1 52) = false :=
    forceHead (step7733 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 53) inv776) inv769) inv770) inv771) inv772) inv773) inv774) u775

theorem step7801 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 18 36), true), ((Atom.cut 1 6 48), true), ((Atom.cut 1 4 50), true), ((Atom.cut 1 20 34), true), ((Atom.cut 1 22 32), true), ((Atom.pool 1 54), false), ((Atom.cut 1 16 38), true)] := by
  classical
  by_contra hfalse
  have inv779 : truth profile.values (Atom.cut 1 18 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 18 36), true)) (List.Mem.head _) h)
  have inv781 : truth profile.values (Atom.cut 1 6 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 48), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv782 : truth profile.values (Atom.cut 1 4 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv778 : truth profile.values (Atom.cut 1 20 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv777 : truth profile.values (Atom.cut 1 22 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 22 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv784 : truth profile.values (Atom.pool 1 54) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 54), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv780 : truth profile.values (Atom.cut 1 16 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u783 : truth profile.values (Atom.cut 1 2 52) = false :=
    forceHead (step7410 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 54) inv784) inv777) inv778) inv779) inv780) inv781) inv782) u783

theorem step7802 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 3 52), true), ((Atom.cut 1 18 37), true), ((Atom.cut 1 23 32), true), ((Atom.cut 1 19 36), true), ((Atom.cut 1 21 34), true), ((Atom.pool 1 55), false), ((Atom.cut 1 17 38), true), ((Atom.cut 1 20 35), true), ((Atom.cut 1 5 50), true), ((Atom.cut 1 7 48), true), ((Atom.cut 1 22 33), true), ((Atom.cut 1 4 51), true), ((Atom.cut 1 6 49), true), ((Atom.cut 1 16 39), true)] := by
  classical
  by_contra hfalse
  have inv797 : truth profile.values (Atom.cut 1 3 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 52), true)) (List.Mem.head _) h)
  have inv790 : truth profile.values (Atom.cut 1 18 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 18 37), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv785 : truth profile.values (Atom.cut 1 23 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 23 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv789 : truth profile.values (Atom.cut 1 19 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 19 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv787 : truth profile.values (Atom.cut 1 21 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 21 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv800 : truth profile.values (Atom.pool 1 55) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 55), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv791 : truth profile.values (Atom.cut 1 17 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv788 : truth profile.values (Atom.cut 1 20 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv795 : truth profile.values (Atom.cut 1 5 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv793 : truth profile.values (Atom.cut 1 7 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 7 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv786 : truth profile.values (Atom.cut 1 22 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 22 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv796 : truth profile.values (Atom.cut 1 4 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv794 : truth profile.values (Atom.cut 1 6 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv792 : truth profile.values (Atom.cut 1 16 39) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 39), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have u799 : truth profile.values (Atom.cut 1 1 54) = false :=
    forceHead (step7734 profile) (fun tail => tail)
  have u798 : truth profile.values (Atom.cut 1 2 53) = false :=
    forceHead (step7411 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 55) inv800) inv785) inv786) inv787) inv788) inv789) inv790) inv791) inv792) inv793) inv794) inv795) inv796) inv797) u798) u799

theorem step7803 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 24 33), true), ((Atom.pool 1 57), false), ((Atom.cut 1 17 40), true), ((Atom.cut 1 16 41), true), ((Atom.cut 1 9 48), true), ((Atom.cut 1 8 49), true), ((Atom.cut 1 25 32), true)] := by
  classical
  by_contra hfalse
  have inv806 : truth profile.values (Atom.cut 1 24 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 33), true)) (List.Mem.head _) h)
  have inv812 : truth profile.values (Atom.pool 1 57) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 57), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv807 : truth profile.values (Atom.cut 1 17 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv808 : truth profile.values (Atom.cut 1 16 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv809 : truth profile.values (Atom.cut 1 9 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv810 : truth profile.values (Atom.cut 1 8 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv805 : truth profile.values (Atom.cut 1 25 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 25 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u811 : truth profile.values (Atom.cut 1 1 56) = false :=
    forceHead (step7735 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 57) inv812) inv805) inv806) inv807) inv808) inv809) inv810) u811

theorem step7804 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 10 48), true), ((Atom.pool 1 58), false), ((Atom.cut 1 8 50), true), ((Atom.cut 1 24 34), true), ((Atom.cut 1 26 32), true), ((Atom.cut 1 18 40), true), ((Atom.cut 1 16 42), true)] := by
  classical
  by_contra hfalse
  have inv817 : truth profile.values (Atom.cut 1 10 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 48), true)) (List.Mem.head _) h)
  have inv820 : truth profile.values (Atom.pool 1 58) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 58), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv818 : truth profile.values (Atom.cut 1 8 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv814 : truth profile.values (Atom.cut 1 24 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv813 : truth profile.values (Atom.cut 1 26 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 26 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv815 : truth profile.values (Atom.cut 1 18 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 18 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv816 : truth profile.values (Atom.cut 1 16 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have u819 : truth profile.values (Atom.cut 1 2 56) = false :=
    forceHead (step7412 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 58) inv820) inv813) inv814) inv815) inv816) inv817) inv818) u819

theorem step7805 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 3 56), true), ((Atom.cut 1 19 40), true), ((Atom.cut 1 27 32), true), ((Atom.cut 1 25 34), true), ((Atom.cut 1 17 42), true), ((Atom.cut 1 18 41), true), ((Atom.cut 1 26 33), true), ((Atom.cut 1 24 35), true), ((Atom.cut 1 16 43), true), ((Atom.cut 1 10 49), true), ((Atom.cut 1 11 48), true), ((Atom.cut 1 8 51), true), ((Atom.pool 1 59), false), ((Atom.cut 1 9 50), true)] := by
  classical
  by_contra hfalse
  have inv833 : truth profile.values (Atom.cut 1 3 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 3 56), true)) (List.Mem.head _) h)
  have inv825 : truth profile.values (Atom.cut 1 19 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 19 40), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv821 : truth profile.values (Atom.cut 1 27 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 27 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv823 : truth profile.values (Atom.cut 1 25 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 25 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv827 : truth profile.values (Atom.cut 1 17 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv826 : truth profile.values (Atom.cut 1 18 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 18 41), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv822 : truth profile.values (Atom.cut 1 26 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 26 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv824 : truth profile.values (Atom.cut 1 24 35) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 35), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv828 : truth profile.values (Atom.cut 1 16 43) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 43), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv830 : truth profile.values (Atom.cut 1 10 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv829 : truth profile.values (Atom.cut 1 11 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 11 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv832 : truth profile.values (Atom.cut 1 8 51) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 51), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv836 : truth profile.values (Atom.pool 1 59) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 59), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv831 : truth profile.values (Atom.cut 1 9 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have u835 : truth profile.values (Atom.cut 1 1 58) = false :=
    forceHead (step7736 profile) (fun tail => tail)
  have u834 : truth profile.values (Atom.cut 1 2 57) = false :=
    forceHead (step7413 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 59) inv836) inv821) inv822) inv823) inv824) inv825) inv826) inv827) inv828) inv829) inv830) inv831) inv832) inv833) u834) u835

theorem step7806 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 24 37), true), ((Atom.cut 1 20 41), true), ((Atom.cut 1 29 32), true), ((Atom.cut 1 4 57), true), ((Atom.pool 1 61), false), ((Atom.cut 1 28 33), true), ((Atom.cut 1 13 48), true), ((Atom.cut 1 16 45), true), ((Atom.cut 1 25 36), true), ((Atom.cut 1 12 49), true), ((Atom.cut 1 17 44), true), ((Atom.cut 1 8 53), true), ((Atom.cut 1 21 40), true), ((Atom.cut 1 9 52), true), ((Atom.cut 1 5 56), true)] := by
  classical
  by_contra hfalse
  have inv848 : truth profile.values (Atom.cut 1 24 37) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 37), true)) (List.Mem.head _) h)
  have inv850 : truth profile.values (Atom.cut 1 20 41) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 41), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv845 : truth profile.values (Atom.cut 1 29 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 29 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv858 : truth profile.values (Atom.cut 1 4 57) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 57), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv860 : truth profile.values (Atom.pool 1 61) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 61), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv846 : truth profile.values (Atom.cut 1 28 33) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 28 33), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv853 : truth profile.values (Atom.cut 1 13 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 13 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv852 : truth profile.values (Atom.cut 1 16 45) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 45), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv847 : truth profile.values (Atom.cut 1 25 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 25 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv854 : truth profile.values (Atom.cut 1 12 49) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 49), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv851 : truth profile.values (Atom.cut 1 17 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 17 44), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv856 : truth profile.values (Atom.cut 1 8 53) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 53), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv849 : truth profile.values (Atom.cut 1 21 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 21 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv855 : truth profile.values (Atom.cut 1 9 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 9 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv857 : truth profile.values (Atom.cut 1 5 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 5 56), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have u859 : truth profile.values (Atom.cut 1 1 60) = false :=
    forceHead (step7737 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 61) inv860) inv845) inv846) inv847) inv848) inv849) inv850) inv851) inv852) inv853) inv854) inv855) inv856) inv857) inv858) u859

theorem step7807 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 1 6 56), true), ((Atom.cut 1 18 44), true), ((Atom.cut 1 22 40), true), ((Atom.cut 1 28 34), true), ((Atom.cut 1 20 42), true), ((Atom.cut 1 24 38), true), ((Atom.cut 1 16 46), true), ((Atom.cut 1 26 36), true), ((Atom.cut 1 30 32), true), ((Atom.cut 1 4 58), true), ((Atom.cut 1 14 48), true), ((Atom.cut 1 12 50), true), ((Atom.cut 1 10 52), true), ((Atom.cut 1 8 54), true), ((Atom.pool 1 62), false)] := by
  classical
  by_contra hfalse
  have inv873 : truth profile.values (Atom.cut 1 6 56) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 6 56), true)) (List.Mem.head _) h)
  have inv867 : truth profile.values (Atom.cut 1 18 44) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 18 44), true)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv865 : truth profile.values (Atom.cut 1 22 40) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 22 40), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have inv862 : truth profile.values (Atom.cut 1 28 34) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 28 34), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) h)
  have inv866 : truth profile.values (Atom.cut 1 20 42) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 20 42), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) h)
  have inv864 : truth profile.values (Atom.cut 1 24 38) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 24 38), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) h)
  have inv868 : truth profile.values (Atom.cut 1 16 46) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 16 46), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) h)
  have inv863 : truth profile.values (Atom.cut 1 26 36) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 26 36), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) h)
  have inv861 : truth profile.values (Atom.cut 1 30 32) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 30 32), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) h)
  have inv874 : truth profile.values (Atom.cut 1 4 58) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 4 58), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) h)
  have inv869 : truth profile.values (Atom.cut 1 14 48) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 14 48), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) h)
  have inv870 : truth profile.values (Atom.cut 1 12 50) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 12 50), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) h)
  have inv871 : truth profile.values (Atom.cut 1 10 52) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 10 52), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) h)
  have inv872 : truth profile.values (Atom.cut 1 8 54) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 1 8 54), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) h)
  have inv876 : truth profile.values (Atom.pool 1 62) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 1 62), false)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) h)
  have u875 : truth profile.values (Atom.cut 1 2 60) = false :=
    forceHead (step7414 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 1 62) inv876) inv861) inv862) inv863) inv864) inv865) inv866) inv867) inv868) inv869) inv870) inv871) inv872) inv873) inv874) u875

theorem step7809 (profile : BadProfile) : Sat (truth profile.values) [((Atom.cut 2 1 6), true), ((Atom.pool 2 7), false), ((Atom.cut 2 2 5), true)] := by
  classical
  by_contra hfalse
  have inv917 : truth profile.values (Atom.cut 2 1 6) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 1 6), true)) (List.Mem.head _) h)
  have inv918 : truth profile.values (Atom.pool 2 7) = true :=
    contradict_neg fun h => hfalse (sat_of_literal (literal := ((Atom.pool 2 7), false)) (List.Mem.tail _ (List.Mem.head _)) h)
  have inv916 : truth profile.values (Atom.cut 2 2 5) = false :=
    contradict_pos fun h => hfalse (sat_of_literal (literal := ((Atom.cut 2 2 5), true)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) h)
  have u915 : truth profile.values (Atom.cut 2 3 4) = false :=
    forceHead (step7576 profile) (fun tail => tail)
  exact stripKnown (stripKnown (stripKnown (stripKnown (sat_pool profile.values 2 7) inv918) u915) inv916) inv917

end BinaryPMMS
