import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1
-- Credit: @josusanmartin
-- Bertrand gives a prime p in (2N, 4N]; reduction mod p is injective on [1, N], and since p exceeds 2N each three term relation mod p lifts to the integers, so a nontrivial 4-AP mod p would give one in A.

-- oma_ap_set is copied from bank62 (apfree_only_trivial).
lemma oma_ap_set (a d k : ℕ) (hd : 0 < d) :
    ((Finset.image (fun i => a + i * d) (Finset.range k) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro x y h
    have h' : x * d = y * d := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right hd h'
  refine ⟨a, d, ?_, ?_⟩
  · have := Set.encard_coe_eq_coe_finsetCard (Finset.image (fun i => a + i * d) (Finset.range k))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
    exact this
  · ext x
    simp [smul_eq_mul, eq_comm]

lemma oma_lift (p x y : ℕ) (hx : x < p) (hy : y < p) (h : (x : ZMod p) = y) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact h

lemma oma_noap4 (N p : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hp : 2 * N < p) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
  rintro ⟨a, d, hd, hi⟩
  have hget : ∀ i : ℕ, i < 4 → ∃ x ∈ A, (x : ZMod p) = a + (i : ZMod p) * d :=
    fun i h => Finset.mem_image.mp (hi i h)
  obtain ⟨x0, hx0, e0⟩ := hget 0 (by norm_num)
  obtain ⟨x1, hx1, e1⟩ := hget 1 (by norm_num)
  obtain ⟨x2, hx2, e2⟩ := hget 2 (by norm_num)
  obtain ⟨x3, hx3, e3⟩ := hget 3 (by norm_num)
  have hN : ∀ x ∈ A, x ≤ N := fun x hx => (Finset.mem_Icc.mp (hA hx)).2
  have b0 := hN x0 hx0
  have b1 := hN x1 hx1
  have b2 := hN x2 hx2
  have b3 := hN x3 hx3
  have q1 : x0 + x2 = 2 * x1 := by
    apply oma_lift p _ _ (by omega) (by omega)
    push_cast
    rw [e0, e1, e2]
    push_cast
    ring
  have q2 : x1 + x3 = 2 * x2 := by
    apply oma_lift p _ _ (by omega) (by omega)
    push_cast
    rw [e1, e2, e3]
    push_cast
    ring
  have hne : x0 ≠ x1 := by
    intro h
    apply hd
    have h' : (x0 : ZMod p) = x1 := by rw [h]
    rw [e0, e1] at h'
    push_cast at h'
    linear_combination -h'
  have key : ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < 4 → b + i * e ∈ A := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨x0, x1 - x0, by omega, ?_⟩
      intro i hi
      interval_cases i
      all_goals first
        | (convert hx0 using 1; omega) | (convert hx1 using 1; omega)
        | (convert hx2 using 1; omega) | (convert hx3 using 1; omega)
    · refine ⟨x3, x0 - x1, by omega, ?_⟩
      intro i hi
      interval_cases i
      all_goals first
        | (convert hx0 using 1; omega) | (convert hx1 using 1; omega)
        | (convert hx2 using 1; omega) | (convert hx3 using 1; omega)
  obtain ⟨b, e, he, hb⟩ := key
  have hsub : ((Finset.image (fun i => b + i * e) (Finset.range 4) : Finset ℕ) : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Finset.mem_coe.mpr (hb i (Finset.mem_range.mp hi))
  have h4 : ((4 : ℕ) : ℕ∞) = 4 := Nat.cast_ofNat
  have hap := oma_ap_set b e 4 he
  rw [h4] at hap
  have h3 := hfree _ hsub hap
  exact absurd h3 (by decide)

lemma oma_bertrand_embed (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) :
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧ (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  refine ⟨p, hp, h1, by omega, ?_, oma_noap4 N p A hA hfree h1⟩
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have bx := (Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hx))).2
  have by' := (Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hy))).2
  exact oma_lift p x y (by omega) (by omega) hxy

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro N hN A hA hfree
  exact oma_bertrand_embed N hN A hA hfree
