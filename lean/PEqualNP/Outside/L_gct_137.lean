import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_137_aux

noncomputable def p (x : ℝ) : ℝ := 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6

lemma pc (a b : ℝ) : ContinuousOn p (Set.Icc a b) := by
  unfold p; fun_prop

lemma up {a b : ℝ} (hab : a ≤ b) (ha : p a < 0) (hb : 0 < p b) :
    ∃ r, a < r ∧ r < b ∧ p r = 0 := by
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo hab (pc a b) ⟨ha, hb⟩
  exact ⟨r, h1, h2, h3⟩

lemma down {a b : ℝ} (hab : a ≤ b) (ha : 0 < p a) (hb : p b < 0) :
    ∃ r, a < r ∧ r < b ∧ p r = 0 := by
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo' hab (pc a b) ⟨hb, ha⟩
  exact ⟨r, h1, h2, h3⟩

end PEqualNP.Outside.L_gct_137_aux

open PEqualNP.Outside.L_gct_137_aux in
theorem PEqualNP.Outside.L_gct_137 : (∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0) := by
  obtain ⟨r1, a1, b1, c1⟩ := down (a := 0) (b := 1 / 2) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨r2, a2, b2, c2⟩ := up (a := 1 / 2) (b := 7 / 10) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨r3, a3, b3, c3⟩ := down (a := 7 / 10) (b := 9 / 10) (by norm_num) (by norm_num [p]) (by norm_num [p])
  obtain ⟨r4, a4, b4, c4⟩ := up (a := 9 / 10) (b := 1) (by norm_num) (by norm_num [p]) (by norm_num [p])
  refine ⟨{r1, r2, r3, r4}, ?_, ?_⟩
  · have h12 : r1 ≠ r2 := by intro h; linarith
    have h13 : r1 ≠ r3 := by intro h; linarith
    have h14 : r1 ≠ r4 := by intro h; linarith
    have h23 : r2 ≠ r3 := by intro h; linarith
    have h24 : r2 ≠ r4 := by intro h; linarith
    have h34 : r3 ≠ r4 := by intro h; linarith
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨by linarith, by linarith, c1⟩
    · exact ⟨by linarith, by linarith, c2⟩
    · exact ⟨by linarith, by linarith, c3⟩
    · exact ⟨by linarith, by linarith, c4⟩
