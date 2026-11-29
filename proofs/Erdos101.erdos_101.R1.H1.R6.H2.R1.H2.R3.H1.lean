import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R6.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R6.H2.R1.H2.R3
-- Credit: @josusanmartin
-- As no five points of S are collinear, a line through a point of B meets W in at most three points, so each point of W shares a line through some point of B with at most 12 others, and a greedy choice yields such a U with at least |W| / 13 points.

open EuclideanGeometry

lemma oma_greedy {α : Type*} [DecidableEq α] (R : α → α → Prop) (hs : ∀ x y, R x y → R y x) (k : ℕ) :
    ∀ n : ℕ, ∀ W : Finset α, W.card ≤ n →
    (∀ u ∈ W, ∀ G ⊆ W.erase u, (∀ w ∈ G, R u w) → G.card ≤ k) →
    ∃ U ⊆ W, W.card ≤ (k + 1) * U.card ∧ ∀ x ∈ U, ∀ y ∈ U, R x y → x = y := by
  classical
  intro n
  induction n with
  | zero =>
    intro W hW _
    have : W = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨∅, subset_refl _, by simp, by simp⟩
  | succ n ih =>
    intro W hW hdeg
    rcases W.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · subst h
      exact ⟨∅, subset_refl _, by simp, by simp⟩
    have hsubW : W.erase u \ (W.erase u).filter (R u) ⊆ W :=
      Finset.sdiff_subset.trans (Finset.erase_subset u W)
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (R u) (W.erase u))
    have h2 := Finset.card_erase_of_mem hu
    have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨u, hu⟩
    obtain ⟨U', hU', hc', hi'⟩ := ih (W.erase u \ (W.erase u).filter (R u)) (by omega)
      (fun v hv G hG hR => hdeg v (hsubW hv) G (hG.trans (Finset.erase_subset_erase v hsubW)) hR)
    have huU' : u ∉ U' := by
      intro h
      have := hU' h
      simp at this
    refine ⟨insert u U', Finset.insert_subset hu (hU'.trans hsubW), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem huU']
      have hN := hdeg u hu ((W.erase u).filter (R u)) (Finset.filter_subset _ _)
        (fun w hw => (Finset.mem_filter.mp hw).2)
      rw [mul_add, mul_one]
      omega
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]
      · exfalso
        rw [hx] at hxy
        have hyW := hU' hy
        rw [Finset.mem_sdiff] at hyW
        exact hyW.2 (Finset.mem_filter.mpr ⟨hyW.1, hxy⟩)
      · exfalso
        rw [hy] at hxy
        have hxW := hU' hx
        rw [Finset.mem_sdiff] at hxW
        exact hxW.2 (Finset.mem_filter.mpr ⟨hxW.1, hs _ _ hxy⟩)
      · exact hi' x hx y hy hxy

lemma oma_deg (S B W : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (hB : B ⊆ S)
    (hW : W ⊆ S) (hBW : Disjoint B W) (a : ℝ²) (ha : a ∈ B) (u : ℝ²) (hu : u ∈ W)
    (G : Finset ℝ²) (hG : G ⊆ W.erase u) (hGl : ∀ w ∈ G, line[ℝ, a, w] = line[ℝ, a, u]) :
    G.card ≤ 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨w1, h1, w2, h2, w3, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hc
  have hmem : ∀ w ∈ G, w ∈ line[ℝ, a, u] := fun w hw => hGl w hw ▸ right_mem_affineSpan_pair ℝ a w
  have hcol := collinear_insert_insert_insert_of_mem_affineSpan_pair (hmem w1 h1) (hmem w2 h2)
    (hmem w3 h3)
  have haW : a ∉ W := Finset.disjoint_left.mp hBW ha
  have hne : ∀ w ∈ G, w ≠ u ∧ w ≠ a := by
    intro w hw
    have hw' := hG hw
    rw [Finset.mem_erase] at hw'
    exact ⟨hw'.1, fun h => haW (h ▸ hw'.2)⟩
  have hau : a ≠ u := fun h => haW (h ▸ hu)
  obtain ⟨h1u, h1a⟩ := hne w1 h1
  obtain ⟨h2u, h2a⟩ := hne w2 h2
  obtain ⟨h3u, h3a⟩ := hne w3 h3
  have hwS : ∀ w ∈ G, w ∈ S := fun w hw => hW (Finset.mem_of_mem_erase (hG hw))
  apply hS {w1, w2, w3, a, u} ?_ (Set.toFinite _) ?_ hcol
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_coe.mpr (hwS _ h1)
    · exact Finset.mem_coe.mpr (hwS _ h2)
    · exact Finset.mem_coe.mpr (hwS _ h3)
    · exact Finset.mem_coe.mpr (hB ha)
    · exact Finset.mem_coe.mpr (hW hu)
  · rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair hau]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R3.H1 := by
  intro S B W hS hB hB6 hW hBW
  classical
  have hdeg : ∀ u ∈ W, ∀ G ⊆ W.erase u,
      (∀ w ∈ G, ∃ a ∈ B, line[ℝ, a, u] = line[ℝ, a, w]) → G.card ≤ 12 := by
    intro u hu G hG hR
    have hsub : G ⊆ B.biUnion (fun a => G.filter (fun w => line[ℝ, a, w] = line[ℝ, a, u])) := by
      intro w hw
      obtain ⟨a, ha, he⟩ := hR w hw
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hw, he.symm⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ a ∈ B, (G.filter (fun w => line[ℝ, a, w] = line[ℝ, a, u])).card ≤ B.card • 2 :=
      Finset.sum_le_card_nsmul _ _ _ (fun a ha => oma_deg S B W hS hB hW hBW a ha u hu _
        ((Finset.filter_subset _ _).trans hG) (fun w hw => (Finset.mem_filter.mp hw).2))
    rw [hB6, smul_eq_mul] at h2
    omega
  obtain ⟨U, hU, hcard, hind⟩ := oma_greedy (fun x y => ∃ a ∈ B, line[ℝ, a, x] = line[ℝ, a, y])
    (fun x y ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩) 12 W.card W le_rfl hdeg
  refine ⟨U, hU, hcard, ?_⟩
  intro a ha x hx y hy hxy
  exact hind x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) ⟨a, ha, hxy⟩
