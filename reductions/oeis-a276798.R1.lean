import OMAStatements.S_oeis_a276798

/-!
# Greedy characterization of the Tribonacci queen coordinates

Source: https://arxiv.org/abs/1907.09120 (Theorem 20)
Credit: @EvenJasikel

Use the two coordinates obtained from prefix counts of the ternary Tribonacci
word. It remains to prove that their positive ranges are complementary, that
the proposed difference is allowed, and that every otherwise available smaller
second coordinate has a forbidden difference.
-/

namespace OMA.R_oeis_a276798_R1

open OMA.S_oeis_a276798 (Used Forbidden IsGreedyPair trib a)
open scoped BigOperators

def H1 : Prop :=
  let X := fun n : ℕ => n + ∑ k ∈ Finset.range (n - 1), if trib k = 0 then 1 else 0
  let Y := fun n : ℕ => 3 * n - a (n - 1)
  ∀ m : ℕ, 0 < m →
    ((∃ k, 1 ≤ k ∧ X k = m) ↔ ¬ ∃ k, 1 ≤ k ∧ Y k = m)

def H2 : Prop :=
  let X := fun n : ℕ => n + ∑ k ∈ Finset.range (n - 1), if trib k = 0 then 1 else 0
  let Y := fun n : ℕ => 3 * n - a (n - 1)
  ∀ n : ℕ, 2 ≤ n → ¬ Forbidden X Y n (Y n - X n)

def H3 : Prop :=
  let X := fun n : ℕ => n + ∑ k ∈ Finset.range (n - 1), if trib k = 0 then 1 else 0
  let Y := fun n : ℕ => 3 * n - a (n - 1)
  ∀ n y : ℕ, 2 ≤ n → X n < y → y < Y n → ¬ Used X Y n y →
    Forbidden X Y n (y - X n)

private theorem greedyPair_unique {X Y U V : ℕ → ℕ}
    (hXY : IsGreedyPair X Y) (hUV : IsGreedyPair U V) {n : ℕ} (hn : 1 ≤ n) :
    X n = U n ∧ Y n = V n := by
  rcases hXY with ⟨hY0, hX1, hY1, hXY⟩
  rcases hUV with ⟨hV0, hU1, hV1, hUV⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      exact ⟨hX1.trans hU1.symm, hY1.trans hV1.symm⟩
    have hn2 : 2 ≤ n := by omega
    have hu (m : ℕ) : Used X Y n m ↔ Used U V n m := by
      unfold Used
      rw [hY0, hV0]
      refine or_congr Iff.rfl ?_
      apply exists_congr
      intro k
      by_cases hk : 1 ≤ k ∧ k < n
      · obtain ⟨he₁, he₂⟩ := ih k hk.2 hk.1
        rw [he₁, he₂]
      · constructor <;> rintro ⟨h₁, h₂, _⟩ <;> exact (hk ⟨h₁, h₂⟩).elim
    have hf (m : ℕ) : Forbidden X Y n m ↔ Forbidden U V n m := by
      unfold Forbidden
      apply exists_congr
      intro k
      by_cases hk : 1 ≤ k ∧ k < n
      · obtain ⟨he₁, he₂⟩ := ih k hk.2 hk.1
        rw [he₁, he₂]
      · constructor <;> rintro ⟨h₁, h₂, _⟩ <;> exact (hk ⟨h₁, h₂⟩).elim
    have hxSet : {x : ℕ | 0 < x ∧ ¬ Used X Y n x} = {x : ℕ | 0 < x ∧ ¬ Used U V n x} := by
      ext x
      simp only [Set.mem_ofPred_eq, hu]
    have hx := IsLeast.unique (hxSet ▸ (hXY n hn2).1) (hUV n hn2).1
    have hySet : {y : ℕ | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} =
        {y : ℕ | U n < y ∧ ¬ Used U V n y ∧ ¬ Forbidden U V n (y - U n)} := by
      ext y
      simp only [Set.mem_ofPred_eq, hx, hu, hf]
    exact ⟨hx, IsLeast.unique (hySet ▸ (hXY n hn2).2) (hUV n hn2).2⟩

private theorem count_le (c : Fin 3) (m : ℕ) :
    (∑ k ∈ Finset.range m, if trib k = c then 1 else 0) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    split <;> omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276798.main := by
  intro h₁ h₂ h₃ X Y hXY n hn
  let U := fun n : ℕ => n + ∑ k ∈ Finset.range (n - 1), if trib k = 0 then 1 else 0
  let V := fun n : ℕ => 3 * n - a (n - 1)
  have ha (m : ℕ) : a m ≤ m + 1 := by
    unfold a
    have h := count_le 2 m
    omega
  have hUV (m : ℕ) (hm : 1 ≤ m) : U m < V m := by
    have hx := count_le 0 (m - 1)
    have hy := ha (m - 1)
    dsimp only [U, V]
    omega
  have hU : StrictMono U := by
    apply strictMono_nat_of_lt_succ
    intro k
    cases k with
    | zero => decide
    | succ k =>
      change k + 1 + (∑ j ∈ Finset.range k, if trib j = 0 then 1 else 0) <
        k + 1 + 1 + (∑ j ∈ Finset.range (k + 1), if trib j = 0 then 1 else 0)
      rw [Finset.sum_range_succ]
      omega
  have hV : StrictMono V := by
    apply strictMono_nat_of_lt_succ
    intro k
    cases k with
    | zero => decide
    | succ k =>
      change 3 * (k + 1) - a k < 3 * (k + 1 + 1) - a (k + 1)
      have hk : a (k + 1) = a k + (if trib k = 2 then 1 else 0) := by
        simp [a, Finset.sum_range_succ, Nat.add_assoc]
      rw [hk]
      have hb := ha k
      split <;> omega
  have hcom (m : ℕ) (hm : 0 < m) :
      (∃ k, 1 ≤ k ∧ U k = m) ↔ ¬ ∃ k, 1 ≤ k ∧ V k = m := h₁ m hm
  have hpair : IsGreedyPair U V := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro m hm
    have hUpos : 0 < U m := hU (show 0 < m by omega)
    have hVpos := hUpos.trans (hUV m (by omega))
    have hUunused : ¬ Used U V m (U m) := by
      rintro (hzero | ⟨k, hk, hkm, heq | heq⟩)
      · exact (ne_of_gt hUpos) hzero
      · exact (ne_of_lt (hU hkm)) heq.symm
      · exact (hcom (U m) hUpos).mp ⟨m, by omega, rfl⟩ ⟨k, hk, heq.symm⟩
    have hVunused : ¬ Used U V m (V m) := by
      rintro (hzero | ⟨k, hk, hkm, heq | heq⟩)
      · exact (ne_of_gt hVpos) hzero
      · exact (hcom (V m) hVpos).mp ⟨k, hk, heq.symm⟩ ⟨m, by omega, rfl⟩
      · exact (ne_of_lt (hV hkm)) heq.symm
    refine ⟨⟨⟨hUpos, hUunused⟩, ?_⟩, ⟨⟨hUV m (by omega), hVunused, h₂ m hm⟩, ?_⟩⟩
    · intro x hx
      by_contra! hlt
      change 0 < x ∧ ¬ Used U V m x at hx
      by_cases hy : ∃ k, 1 ≤ k ∧ V k = x
      · obtain ⟨k, hk, heq⟩ := hy
        have hkm : k < m := by
          by_contra! hle
          have hbound := hV.monotone hle
          rw [heq] at hbound
          exact (not_le_of_gt ((hUV m (by omega)).trans' hlt)) hbound
        exact hx.2 (Or.inr ⟨k, hk, hkm, Or.inr heq.symm⟩)
      · obtain ⟨k, hk, heq⟩ := (hcom x hx.1).mpr hy
        have hkm : k < m := by
          by_contra! hle
          exact (not_le_of_gt hlt) (heq ▸ hU.monotone hle)
        exact hx.2 (Or.inr ⟨k, hk, hkm, Or.inl heq.symm⟩)
    · intro y hy
      by_contra! hlt
      exact hy.2.2 (h₃ m y hm hy.1 hlt hy.2.1)
  rw [(greedyPair_unique hXY hpair hn).2]
  change 3 * n - (3 * n - a (n - 1)) = a (n - 1)
  have h := ha (n - 1)
  omega

end OMA.R_oeis_a276798_R1
