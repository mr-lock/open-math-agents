import OMAStatements.S_oeis_a236269

namespace A236269Proof

open OMA.S_oeis_a236269 Finset

lemma nxt_gt (L : List ℕ) : L.headD 0 < nxt L := by
  unfold nxt
  cases h : (List.range' (L.headD 0 + 1) (L.headD 0 + 1)).find?
      (fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y)))) with
  | none => simp; omega
  | some m =>
    have hm := List.mem_of_find?_eq_some h
    rw [List.mem_range'_1] at hm
    simp only [Option.getD_some]; omega

lemma nxt_free (L : List ℕ) (hmax : ∀ x ∈ L, x ≤ L.headD 0) :
    ∀ x ∈ L, ∀ y ∈ L, x + nxt L ≠ 2 * y := by
  intro x hx y hy
  unfold nxt
  cases h : (List.range' (L.headD 0 + 1) (L.headD 0 + 1)).find?
      (fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y)))) with
  | none =>
    simp only [Option.getD_none]
    have := hmax y hy; omega
  | some m =>
    have hp := List.find?_some h
    simp only [List.all_eq_true, decide_eq_true_eq] at hp
    simpa using hp x hx y hy

lemma inv (n : ℕ) : (∀ x ∈ terms n, x ≤ (terms n).headD 0) ∧
    ∀ a ∈ terms n, ∀ b ∈ terms n, ∀ c ∈ terms n, a + c = 2 * b → a = c := by
  induction n with
  | zero => simp only [terms]; decide
  | succ n ih =>
    obtain ⟨hmax, hfree⟩ := ih
    have hgt := nxt_gt (terms n)
    have hnf := nxt_free (terms n) hmax
    simp only [terms, List.headD_cons, List.mem_cons]
    set m := nxt (terms n)
    refine ⟨?_, ?_⟩
    · rintro x (rfl | hx)
      · exact le_rfl
      · have := hmax x hx; omega
    · rintro a (rfl | ha) b (rfl | hb) c (rfl | hc) h
      · rfl
      · have := hmax c hc; omega
      · have := hmax b hb; omega
      · exact absurd (by omega : c + m = 2 * b) (hnf c hc b hb)
      · have := hmax a ha; omega
      · have := hmax a ha; have := hmax c hc; omega
      · exact absurd h (hnf a ha b hb)
      · exact hfree a ha b hb c hc h

lemma s_mem (n : ℕ) : ∀ k ≤ n + 1, s k ∈ terms n := by
  induction n with
  | zero =>
    intro k hk
    interval_cases k <;> simp [s, terms]
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n + 2) with h | h
    · exact List.mem_cons_of_mem _ (ih k (by omega))
    · have : k = n + 2 := by omega
      subst this
      simp [s, terms]

lemma s_lt (n : ℕ) : s n < s (n + 1) := by
  cases n with
  | zero => simp [s, terms]
  | succ n =>
    have := nxt_gt (terms n)
    simp only [s, terms, List.headD_cons]; exact this

lemma s_strictMono : StrictMono s := strictMono_nat_of_lt_succ s_lt

lemma ap_free (i j k : ℕ) (h : s i + s k = 2 * s j) : s i = s k := by
  set n := max i (max j k)
  exact (inv n).2 _ (s_mem n i (by omega)) _ (s_mem n j (by omega)) _ (s_mem n k (by omega)) h

theorem solve : ¬ BddAbove (a '' Set.Ici 1) := by
  rintro ⟨B, hB⟩
  have hbd : ∀ n ≥ 1, a n ≤ B := fun n hn => hB ⟨n, hn, rfl⟩
  have hs : ∀ n, s n ≤ B * n := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have h1 := hbd (n + 1) (by omega)
      have h2 := s_lt n
      simp only [a, Nat.add_sub_cancel] at h1
      rw [Nat.mul_succ]; omega
  set ε : ℝ := 1 / (B + 1) with hε
  have hε0 : 0 < ε := by positivity
  set M := cornersTheoremBound (ε / 3) + 1 with hM
  set N := B * M + 1 with hN
  set A := (range M).image s with hA
  have hAsub : A ⊆ range N := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    have := hs k
    have hk' := mem_range.1 hk
    rw [mem_range]
    calc s k ≤ B * k := this
      _ ≤ B * M := Nat.mul_le_mul_left B hk'.le
      _ < N := by omega
  have hAcard : A.card = M := by
    rw [hA, card_image_of_injective _ s_strictMono.injective, card_range]
  have hdens : ε * N ≤ A.card := by
    rw [hAcard, hε, hN]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    nlinarith
  have hbound : cornersTheoremBound (ε / 3) ≤ N := by
    have : M ≤ N := by
      rcases Nat.eq_zero_or_pos B with hB0 | hB0
      · have := hbd 1 le_rfl
        simp [a, s, terms] at this; omega
      · calc M ≤ B * M := Nat.le_mul_of_pos_left M hB0
          _ ≤ N := by omega
    omega
  apply roth_3ap_theorem_nat ε hε0 hbound A hAsub hdens
  rw [threeAPFree_iff_eq_right]
  intro x hx y hy z hz hxyz
  obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
  obtain ⟨k, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
  exact ap_free i j k (by omega)

end A236269Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a236269.main := A236269Proof.solve
