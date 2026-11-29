import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R3.H3.R3
-- Credit: @josusanmartin
-- Subtracting the two hypotheses.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3.H2 := by
  intro h1 h2 h3 s1 t e1 e2
  linear_combination e1 - e2
