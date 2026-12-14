import Target
import PMMS.Proof30

theorem wishpool_disproof : ¬wishpool_target_prop := by
  intro claim
  obtain ⟨v, monotone, fails⟩ := claim 3 6 (by decide) (by decide)
  exact BinaryPMMS.step9444 ⟨v, monotone, fails⟩
