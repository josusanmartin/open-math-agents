import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R1.H3.R31.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R1.H3.R31.H2.R1
-- Credit: @josusanmartin
-- A positive count divided by a positive modulus is positive.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R1_H3_R31_H2_R1.H2 := by
  intro q hq _ E h
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  exact div_pos h hq0
