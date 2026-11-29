import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R3
-- Credit: @josusanmartin
-- A nonzero multiple of a nonzero vector is nonzero.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R3.H3 := by
  intro a b hab c hc h
  have h0 : c • (b - a) = 0 := by simpa using h
  rcases smul_eq_zero.mp h0 with h1 | h1
  · exact hc h1
  · exact hab (sub_eq_zero.mp h1).symm
