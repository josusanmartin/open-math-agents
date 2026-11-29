import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R1.H2.R2
-- Credit: @josusanmartin
-- A remainder is at most the number itself.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro n p j _ _ h
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
