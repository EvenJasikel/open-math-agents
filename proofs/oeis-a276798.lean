import OMAStatements.S_oeis_a276798
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Partial sums of the Tribonacci indicator and greedy queen coordinates

Source: https://oeis.org/A276798
Credit: @EvenJasikel
Reference: https://arxiv.org/abs/1907.09120 (Theorem 20)

Each substitution image starts with a zero. The positions of these zeros give
exactly the gaps in the first coordinate sequence. The same counting argument
at the second positions of images of zero partitions the positive integers
between the diagonal differences and sums. Both partitions establish the
required greedy choices and give the formula for the second coordinate.
-/

open OMA.S_oeis_a276798 (tribStep tribWord trib a Used Forbidden IsGreedyPair)
open scoped BigOperators

namespace TribonacciComplement

def tally (c : Fin 3) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if trib i = c then 1 else 0

private theorem expand_stats (w : List (Fin 3)) :
    (w.flatMap tribStep).length + w.count 2 = 2 * w.length ∧
      (w.flatMap tribStep).count 0 = w.length ∧
      (w.flatMap tribStep).count 1 = w.count 0 ∧
      (w.flatMap tribStep).count 2 = w.count 1 := by
  induction w with
  | nil => simp
  | cons c w ih =>
    fin_cases c <;>
      simp [List.flatMap_cons, tribStep] at * <;>
      omega

private theorem step_starts_zero (c : Fin 3) : ∃ r, tribStep c = 0 :: r := by
  fin_cases c <;> simp [tribStep]

private theorem word_starts_zero (n : ℕ) : ∃ r, tribWord n = 0 :: r := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨1 :: r.flatMap tribStep, by simp [tribWord, hr, List.flatMap_cons, tribStep]⟩

private theorem word_length (n : ℕ) : n < (tribWord n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨r, hr⟩ := word_starts_zero n
    have hs := (expand_stats r).2.1
    have hcount := List.count_le_length (a := (0 : Fin 3)) (l := r.flatMap tribStep)
    rw [hs] at hcount
    simp only [hr, List.length_cons] at ih
    rw [tribWord, hr, List.flatMap_cons]
    change n + 1 < ([0, 1] ++ r.flatMap tribStep).length
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem word_prefix_succ (n : ℕ) : tribWord n <+: tribWord (n + 1) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r.flatMap tribStep, by
      change (tribWord n).flatMap tribStep ++ r.flatMap tribStep =
        (tribWord (n + 1)).flatMap tribStep
      rw [← List.flatMap_append, hr]⟩

private theorem word_prefix {n m : ℕ} (h : n ≤ m) : tribWord n <+: tribWord m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih => exact ih.trans (word_prefix_succ m)

private theorem letter_of_iterate {n m : ℕ} (h : n < (tribWord m).length) :
    trib n = (tribWord m).getD n 0 := by
  rcases le_total n m with hnm | hmn
  · obtain ⟨r, hr⟩ := word_prefix hnm
    rw [trib, ← hr, List.getD_append _ _ _ _ (word_length n)]
  · obtain ⟨r, hr⟩ := word_prefix hmn
    rw [trib, ← hr, List.getD_append _ _ _ _ h]

private theorem tally_iterate (c : Fin 3) {n m : ℕ} (h : n ≤ (tribWord m).length) :
    ((tribWord m).take n).count c = tally c n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have hn : n < (tribWord m).length := by omega
    rw [List.take_succ_eq_append_getElem hn, List.count_append, ih hn.le]
    simp only [tally, Finset.sum_range_succ]
    have hget := letter_of_iterate (m := m) hn
    rw [List.getD_eq_getElem _ _ hn] at hget
    simp [← hget, List.count_singleton, beq_iff_eq]

private theorem tally_succ (c : Fin 3) (n : ℕ) :
    tally c (n + 1) = tally c n + (if trib n = c then 1 else 0) := by
  simp [tally, Finset.sum_range_succ]

private theorem tally_mono (c : Fin 3) : Monotone (tally c) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tally_succ]
  omega

def zeroPosition (k : ℕ) : ℕ := 2 * k - tally 2 k

def expandedPrefix (k : ℕ) : List (Fin 3) := ((tribWord k).take k).flatMap tribStep

private theorem expandedPrefix_stats (k : ℕ) :
    (expandedPrefix k).length = zeroPosition k ∧
    (expandedPrefix k).count 0 = k ∧
    (expandedPrefix k).count 1 = tally 0 k ∧
    (expandedPrefix k).count 2 = tally 1 k := by
  let front := (tribWord k).take k
  have hk := word_length k
  have hlength : front.length = k := by simp [front, Nat.min_eq_left hk.le]
  obtain ⟨hl, hzero, hone, htwo⟩ := expand_stats front
  have htc := tally_iterate 2 (m := k) hk.le
  change front.count 2 = tally 2 k at htc
  rw [hlength, htc] at hl
  have hpos : (front.flatMap tribStep).length = zeroPosition k := by
    unfold zeroPosition
    omega
  exact ⟨hpos, hzero.trans hlength, hone.trans (tally_iterate 0 hk.le),
    htwo.trans (tally_iterate 1 hk.le)⟩

private theorem expand_word_at (k : ℕ) :
    ∃ r, tribWord (k + 1) = expandedPrefix k ++ (tribStep (trib k) ++ r) := by
  let w := tribWord k
  let front := w.take k
  have hk : k < w.length := word_length k
  have hw : w = front ++ (w[k] :: w.drop (k + 1)) := by
    rw [← List.drop_eq_getElem_cons hk]
    exact (List.take_append_drop k w).symm
  have hread := letter_of_iterate (m := k) hk
  rw [List.getD_eq_getElem _ _ hk] at hread
  refine ⟨(w.drop (k + 1)).flatMap tribStep, ?_⟩
  change w.flatMap tribStep = front.flatMap tribStep ++ _
  calc
    _ = (front ++ (w[k] :: w.drop (k + 1))).flatMap tribStep := congrArg _ hw
    _ = _ := by rw [List.flatMap_append, List.flatMap_cons, hread]

private theorem expanded_tally (c : Fin 3) (k : ℕ) :
    tally c (zeroPosition k) = (expandedPrefix k).count c := by
  obtain ⟨r, hr⟩ := expand_word_at k
  have hlen := (expandedPrefix_stats k).1
  have hbound : zeroPosition k ≤ (tribWord (k + 1)).length := by simp [hr, ← hlen]
  rw [← tally_iterate c hbound, hr, ← hlen]
  simp

theorem zeroPosition_spec (k : ℕ) :
    trib (zeroPosition k) = 0 ∧ tally 0 (zeroPosition k) = k := by
  obtain ⟨r, hr⟩ := expand_word_at k
  obtain ⟨t, ht⟩ := step_starts_zero (trib k)
  rw [ht] at hr
  have hlen := (expandedPrefix_stats k).1
  have hp : zeroPosition k < (tribWord (k + 1)).length := by simp [hr, ← hlen]
  constructor
  · rw [letter_of_iterate hp, hr, ← hlen, List.getD_append_right _ _ _ _ (le_refl _)]
    simp
  · rw [expanded_tally]
    exact (expandedPrefix_stats k).2.1

def onePosition (k : ℕ) : ℕ := zeroPosition (zeroPosition k) + 1

theorem onePosition_spec (k : ℕ) :
    trib (onePosition k) = 1 ∧ tally 1 (onePosition k) = k := by
  let j := zeroPosition k
  obtain ⟨hj, hjCount⟩ := zeroPosition_spec k
  change trib j = 0 at hj
  change tally 0 j = k at hjCount
  obtain ⟨r, hr⟩ := expand_word_at j
  rw [hj] at hr
  have hword : tribWord (j + 1) = expandedPrefix j ++ (0 :: 1 :: r) := hr
  have hlen := (expandedPrefix_stats j).1
  have hp : zeroPosition j + 1 < (tribWord (j + 1)).length := by simp [hword, ← hlen]
  constructor
  · change trib (zeroPosition j + 1) = 1
    rw [letter_of_iterate hp, hword, ← hlen, List.getD_append_right _ _ _ _ (by omega)]
    simp
  · change tally 1 (zeroPosition j + 1) = k
    rw [tally_succ, (zeroPosition_spec j).1, expanded_tally, (expandedPrefix_stats j).2.2.1,
      hjCount]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp [h01]

private theorem index_of_letter (c : Fin 3) (position : ℕ → ℕ)
    (hspec : ∀ k, trib (position k) = c ∧ tally c (position k) = k)
    {j : ℕ} (hz : trib j = c) : position (tally c j) = j := by
  let p := position (tally c j)
  obtain ⟨hp, hc⟩ := hspec (tally c j)
  change trib p = c at hp
  change tally c p = tally c j at hc
  change p = j
  rcases lt_trichotomy p j with hpj | heq | hjp
  · have hh := tally_mono c (Nat.succ_le_of_lt hpj)
    rw [tally_succ, if_pos hp, hc] at hh
    omega
  · exact heq
  · have hh := tally_mono c (Nat.succ_le_of_lt hjp)
    rw [tally_succ, if_pos hz, ← hc] at hh
    omega

private theorem tally_le (c : Fin 3) (k : ℕ) : tally c k ≤ k := by
  induction k with
  | zero => simp [tally]
  | succ k ih => rw [tally_succ]; split <;> omega

def lower (n : ℕ) : ℕ := n + tally 0 (n - 1)

def upper (n : ℕ) : ℕ := 3 * n - a (n - 1)

def gapSequence (c : Fin 3) (n : ℕ) : ℕ := n + tally c (n - 1)

private theorem gapSequence_succ (c : Fin 3) {n : ℕ} (hn : 1 ≤ n) :
    gapSequence c (n + 1) = gapSequence c n + 1 + (if trib (n - 1) = c then 1 else 0) := by
  unfold gapSequence
  rw [show n + 1 - 1 = (n - 1) + 1 by omega, tally_succ]
  omega

private theorem gapSequence_strictMono (c : Fin 3) : StrictMono (gapSequence c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n = 0
  · subst n; simp [gapSequence, tally]
  · rw [gapSequence_succ c (by omega : 1 ≤ n)]
    omega

private theorem complement_from_gaps (c : Fin 3) (position other : ℕ → ℕ)
    (hspec : ∀ k, trib (position k) = c ∧ tally c (position k) = k)
    (hother : ∀ k, other (k + 1) = gapSequence c (position k + 1) + 1)
    (m : ℕ) (hm : 0 < m) :
    (∃ n, 1 ≤ n ∧ gapSequence c n = m) ↔ ¬ ∃ n, 1 ≤ n ∧ other n = m := by
  constructor
  · rintro ⟨i, hi, heqᵢ⟩ ⟨n, hn, heqₙ⟩
    set k := n - 1 with hk
    have hnk : n = k + 1 := by omega
    have hgap : gapSequence c (position k + 2) = gapSequence c (position k + 1) + 2 := by
      rw [show position k + 2 = (position k + 1) + 1 by omega,
        gapSequence_succ c (by omega), Nat.add_sub_cancel, if_pos (hspec k).1]
    rw [hnk, hother] at heqₙ
    by_cases hle : i ≤ position k + 1
    · have h := (gapSequence_strictMono c).monotone hle
      omega
    · have h := (gapSequence_strictMono c).monotone (show position k + 2 ≤ i by omega)
      omega
  · intro hmiss
    have hex : ∃ i, m < gapSequence c i := ⟨m + 1, by unfold gapSequence; omega⟩
    let i := Nat.find hex
    have hright : m < gapSequence c i := Nat.find_spec hex
    have hi : 1 < i := by
      by_contra! hn
      have h := (gapSequence_strictMono c).monotone hn
      have h₀ : gapSequence c 1 = 1 := by simp [gapSequence, tally]
      omega
    let k := i - 1
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hki : k + 1 = i := by dsimp [k]; omega
    have hleft : gapSequence c k ≤ m := Nat.le_of_not_gt (Nat.find_min hex (show k < i by omega))
    by_cases heq : gapSequence c k = m
    · exact ⟨k, hk, heq⟩
    · have hstep := gapSequence_succ c hk
      rw [hki] at hstep
      have hzero : trib (k - 1) = c := by
        by_contra hnz
        rw [if_neg hnz] at hstep
        omega
      have hmiddle : gapSequence c k + 1 = m := by
        rw [if_pos hzero] at hstep
        omega
      have hposition := index_of_letter c position hspec hzero
      have hgap := hother (tally c (k - 1))
      rw [hposition, show k - 1 + 1 = k by omega, hmiddle] at hgap
      exact (hmiss ⟨tally c (k - 1) + 1, by omega, hgap⟩).elim

theorem complementary_ranges (m : ℕ) (hm : 0 < m) :
    (∃ n, 1 ≤ n ∧ lower n = m) ↔ ¬ ∃ n, 1 ≤ n ∧ upper n = m := by
  apply complement_from_gaps 0 zeroPosition upper zeroPosition_spec _ m hm
  intro k
  have h := tally_le 2 k
  have hcount := (zeroPosition_spec k).2
  unfold upper gapSequence zeroPosition
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  change 3 * (k + 1) - (1 + tally 2 k) = 2 * k - tally 2 k + 1 + tally 0 (zeroPosition k) + 1
  rw [hcount]
  omega

private theorem tally_partition (k : ℕ) : tally 0 k + tally 1 k + tally 2 k = k := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    simp only [tally_succ]
    have hcases : trib k = 0 ∨ trib k = 1 ∨ trib k = 2 := by
      generalize trib k = c
      fin_cases c <;> decide
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rcases hcases with h | h | h <;>
      simp [h, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] <;> omega

private theorem double_zeroPosition (k : ℕ) :
    zeroPosition (zeroPosition k) = 3 * k + tally 0 k - tally 2 k := by
  change 2 * zeroPosition k - tally 2 (zeroPosition k) = _
  rw [expanded_tally, (expandedPrefix_stats k).2.2.2]
  have hpart := tally_partition k
  have hbound := tally_le 2 k
  unfold zeroPosition
  omega

private theorem difference_value {n : ℕ} (hn : 1 ≤ n) :
    upper n - lower n = gapSequence 1 n := by
  have hpart := tally_partition (n - 1)
  change (3 * n - (1 + tally 2 (n - 1))) - (n + tally 0 (n - 1)) = n + tally 1 (n - 1)
  omega

def diagonalSum (n : ℕ) : ℕ := upper n + lower n

theorem diagonal_complement (m : ℕ) (hm : 0 < m) :
    (∃ n, 1 ≤ n ∧ gapSequence 1 n = m) ↔ ¬ ∃ n, 1 ≤ n ∧ diagonalSum n = m := by
  apply complement_from_gaps 1 onePosition diagonalSum onePosition_spec _ m hm
  intro k
  have hc := (onePosition_spec k).2
  have hpos : onePosition k = (3 * k + tally 0 k - tally 2 k) + 1 := by
    rw [onePosition, double_zeroPosition]
  have hbound := tally_le 2 k
  unfold diagonalSum upper lower gapSequence
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  change 3 * (k + 1) - (1 + tally 2 k) + (k + 1 + tally 0 k) =
    onePosition k + 1 + tally 1 (onePosition k) + 1
  rw [hc, hpos]
  omega

private theorem upper_strictMono : StrictMono upper := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => decide
  | succ k =>
    change 3 * (k + 1) - (1 + tally 2 k) < 3 * (k + 1 + 1) - (1 + tally 2 (k + 1))
    rw [tally_succ]
    have h := tally_le 2 k
    split <;> omega

private theorem diagonalSum_mono : Monotone diagonalSum := by
  intro i j h
  exact Nat.add_le_add (upper_strictMono.monotone h) ((gapSequence_strictMono 0).monotone h)

theorem proposed_difference_allowed (n : ℕ) (hn : 2 ≤ n) :
    ¬ Forbidden lower upper n (upper n - lower n) := by
  rintro ⟨k, hk, hkn, hdiff | hsum⟩
  · rw [difference_value (by omega : 1 ≤ n), difference_value hk] at hdiff
    exact (ne_of_lt (gapSequence_strictMono 1 hkn)) hdiff.symm
  · rw [difference_value (by omega : 1 ≤ n)] at hsum
    have hpos : 0 < gapSequence 1 n := by unfold gapSequence; omega
    exact (diagonal_complement _ hpos).mp ⟨n, by omega, rfl⟩ ⟨k, hk, hsum.symm⟩

theorem smaller_difference_forbidden (n y : ℕ) (hn : 2 ≤ n)
    (hlo : lower n < y) (hhi : y < upper n) :
    Forbidden lower upper n (y - lower n) := by
  let d := y - lower n
  have hd : 0 < d := by dsimp [d]; omega
  have hdD : d < gapSequence 1 n := by
    rw [← difference_value (by omega : 1 ≤ n)]
    dsimp [d]
    omega
  by_cases hv : ∃ k, 1 ≤ k ∧ diagonalSum k = d
  · obtain ⟨k, hk, heq⟩ := hv
    have hkn : k < n := by
      by_contra! hnle
      have h := diagonalSum_mono hnle
      rw [heq] at h
      change upper n + lower n ≤ d at h
      dsimp [d] at h
      omega
    exact ⟨k, hk, hkn, Or.inr heq.symm⟩
  · obtain ⟨k, hk, heq⟩ := (diagonal_complement d hd).mpr hv
    have hkn : k < n := by
      by_contra! hnle
      have h := (gapSequence_strictMono 1).monotone hnle
      omega
    exact ⟨k, hk, hkn, Or.inl (heq.symm.trans (difference_value hk).symm)⟩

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

private theorem lower_lt_upper {n : ℕ} (hn : 1 ≤ n) : lower n < upper n := by
  have h := difference_value hn
  have hpositive : 0 < gapSequence 1 n := by unfold gapSequence; omega
  omega

private theorem candidates_are_greedy : OMA.S_oeis_a276798.IsGreedyPair lower upper := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro m hm
  have hU : StrictMono lower := gapSequence_strictMono 0
  have hUpos : 0 < lower m := by unfold lower; omega
  have hUV : lower m < upper m := lower_lt_upper (by omega)
  have hVpos := hUpos.trans hUV
  have hUunused : ¬ Used lower upper m (lower m) := by
    rintro (hzero | ⟨k, hk, hkm, heq | heq⟩)
    · exact (ne_of_gt hUpos) hzero
    · exact (ne_of_lt (hU hkm)) heq.symm
    · exact (complementary_ranges _ hUpos).mp ⟨m, by omega, rfl⟩ ⟨k, hk, heq.symm⟩
  have hVunused : ¬ Used lower upper m (upper m) := by
    rintro (hzero | ⟨k, hk, hkm, heq | heq⟩)
    · exact (ne_of_gt hVpos) hzero
    · exact (complementary_ranges _ hVpos).mp ⟨k, hk, heq.symm⟩ ⟨m, by omega, rfl⟩
    · exact (ne_of_lt (upper_strictMono hkm)) heq.symm
  refine ⟨⟨⟨hUpos, hUunused⟩, ?_⟩,
    ⟨⟨hUV, hVunused, proposed_difference_allowed m hm⟩, ?_⟩⟩
  · intro x hx
    by_contra! hlt
    change 0 < x ∧ ¬ Used lower upper m x at hx
    by_cases hy : ∃ k, 1 ≤ k ∧ upper k = x
    · obtain ⟨k, hk, heq⟩ := hy
      have hkm : k < m := by
        by_contra! hle
        have hbound := upper_strictMono.monotone hle
        rw [heq] at hbound
        exact (not_le_of_gt (hlt.trans hUV)) hbound
      exact hx.2 (Or.inr ⟨k, hk, hkm, Or.inr heq.symm⟩)
    · obtain ⟨k, hk, heq⟩ := (complementary_ranges x hx.1).mpr hy
      have hkm : k < m := by
        by_contra! hle
        exact (not_le_of_gt hlt) (heq ▸ hU.monotone hle)
      exact hx.2 (Or.inr ⟨k, hk, hkm, Or.inl heq.symm⟩)
  · intro y hy
    by_contra! hlt
    exact hy.2.2 (smaller_difference_forbidden m y hm hy.1 hlt)

theorem tribonacci_coordinates_solve : type_of% @OMA.S_oeis_a276798.main := by
  intro X Y hXY n hn
  rw [(greedyPair_unique hXY candidates_are_greedy hn).2]
  change 3 * n - (3 * n - (1 + tally 2 (n - 1))) = 1 + tally 2 (n - 1)
  have h := tally_le 2 (n - 1)
  omega

end TribonacciComplement

theorem OMA.solution : type_of% @OMA.S_oeis_a276798.main := by
  exact TribonacciComplement.tribonacci_coordinates_solve
