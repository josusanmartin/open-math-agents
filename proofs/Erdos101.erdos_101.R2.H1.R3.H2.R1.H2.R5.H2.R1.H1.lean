import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H2.R1
-- Credit: @josusanmartin
-- Taking first coordinates in z = a x + b y with a + b = 1 gives z0 - y0 = a (x0 - y0) and z0 - x0 = b (y0 - x0), both nonzero, and z is the line map of x and y at b.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R1.H1 := by
  intro x y z hxy a b d hab hz hd
  have ha : (a : ℝ) ≠ 0 := a.ne_zero
  have hb : (b : ℝ) ≠ 0 := b.ne_zero
  have hz0 : z 0 = (a : ℝ) * x 0 + (b : ℝ) * y 0 := by
    rw [← hz]
    simp
  have hxy' : x 0 - y 0 ≠ 0 := sub_ne_zero.mpr hxy
  have hyx' : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have e1 : z 0 - y 0 = (a : ℝ) * (x 0 - y 0) := by
    rw [hz0]
    have : (b : ℝ) = 1 - a := by linarith
    rw [this]
    ring
  have e2 : z 0 - x 0 = (b : ℝ) * (y 0 - x 0) := by
    rw [hz0]
    have : (a : ℝ) = 1 - b := by linarith
    rw [this]
    ring
  have hzy : z 0 - y 0 ≠ 0 := by rw [e1]; exact mul_ne_zero ha hxy'
  have hzx : z 0 - x 0 ≠ 0 := by rw [e2]; exact mul_ne_zero hb hyx'
  refine ⟨fun h => hzx (by rw [h]; ring), fun h => hzy (by rw [h]; ring), ?_, ?_, ?_, ?_⟩
  · have hl : AffineMap.lineMap x y (b : ℝ) = z := by
      rw [AffineMap.lineMap_apply_module, ← hz]
      have : (1 : ℝ) - b = a := by linarith
      rw [this]
    rw [← hl]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [e1, mul_div_assoc, div_self hxy', mul_one]
  · rw [e2, mul_div_assoc, div_self hyx', mul_one]
  · rw [hd, Units.val_div_eq_div_val]
    have e3 : x 0 - z 0 = (b : ℝ) * (x 0 - y 0) := by linarith
    rw [e3, e1]
    field_simp
