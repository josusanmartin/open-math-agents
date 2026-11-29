import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H2.R2
-- Credit: @josusanmartin
-- The filtered set is a subset of the odd prime factors other than 3, and n has at most six prime factors.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2.H2 := by
  refine ⟨6, ?_⟩
  intro n _ _ _ _ _ _ _ _ h7
  intro S
  calc _ ≤ S.card := Finset.card_filter_le _ _
    _ ≤ (n.primeFactors.erase 2).card := Finset.card_erase_le
    _ ≤ n.primeFactors.card := Finset.card_erase_le
    _ ≤ 6 := by omega
