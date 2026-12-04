import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139306 : (∀ (N : ℕ) (μ : (Fin N → Bool) → ℚ) (f : (Fin N → Bool) → Bool),
  (∀ x : Fin N → Bool, 0 ≤ μ x) →
  (∀ g h : (Fin N → Bool) → ℚ, Monotone g → Monotone h →
    (Finset.univ.sum (fun x : Fin N → Bool => μ x * g x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * h x))
      ≤ (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (g x * h x)))) →
  Monotone f →
  (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0)))
      - (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0))) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0)))
    ≤ Finset.univ.sum (fun i : Fin N =>
        (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true ∧ x i = true then (1 : ℚ) else 0)))
        - (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0))) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if x i = true then (1 : ℚ) else 0))))) := by
  intro N μ f hμ hfkg hf
  classical
  set F : (Fin N → Bool) → ℚ := fun x => if f x = true then (1 : ℚ) else 0 with hF
  set c : (Fin N → Bool) → ℚ := fun x => ∑ i : Fin N, (if x i = true then (1 : ℚ) else 0) with hc
  have hFmono : Monotone F := by
    intro x y hxy
    have := hf hxy
    simp only [hF]
    by_cases hx : f x = true
    · have hy : f y = true := by
        have : f x ≤ f y := this
        rw [hx] at this
        exact le_antisymm (Bool.le_true _) this
      simp [hx, hy]
    · split_ifs <;> norm_num
  have hcmono : Monotone c := by
    intro x y hxy
    simp only [hc]
    apply Finset.sum_le_sum
    intro i _
    have := hxy i
    by_cases hx : x i = true
    · have hy : y i = true := by
        rw [hx] at this; exact le_antisymm (Bool.le_true _) this
      simp [hx, hy]
    · split_ifs <;> norm_num
  have hgmono : Monotone (fun x => c x - F x) := by
    intro x y hxy
    show c x - F x ≤ c y - F y
    by_cases hfx : f x = true
    · have hfy : f y = true := by
        have : f x ≤ f y := hf hxy
        rw [hfx] at this; exact le_antisymm (Bool.le_true _) this
      have h1 : F x = 1 := by simp [hF, hfx]
      have h2 : F y = 1 := by simp [hF, hfy]
      have := hcmono hxy
      linarith
    · by_cases hfy : f y = true
      · have hne : x ≠ y := by
          intro h; subst h; exact hfx hfy
        obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
          by_contra hcon
          push Not at hcon
          exact hne (funext hcon)
        have hxy' : x j ≤ y j := hxy j
        have key2 : x j = false ∧ y j = true := by
          revert hxy' hj; generalize x j = a; generalize y j = b; revert a b; decide
        have hxj : x j = false := key2.1
        have hyj : y j = true := key2.2
        have hle : ∀ i, (if x i = true then (1 : ℚ) else 0) ≤ (if y i = true then (1 : ℚ) else 0) := by
          intro i
          have := hxy i
          by_cases hx : x i = true
          · have hy : y i = true := by
              rw [hx] at this; exact le_antisymm (Bool.le_true _) this
            simp [hx, hy]
          · split_ifs <;> norm_num
        have hstrict : c x + 1 ≤ c y := by
          simp only [hc]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [hxj, hyj, Bool.false_eq_true, ↓reduceIte]
          have := Finset.sum_le_sum (s := Finset.univ.erase j) (fun i _ => hle i)
          linarith
        have h1 : F x = 0 := by simp [hF, hfx]
        have h2 : F y = 1 := by simp [hF, hfy]
        linarith
      · have h1 : F x = 0 := by simp [hF, hfx]
        have h2 : F y = 0 := by simp [hF, hfy]
        have := hcmono hxy
        linarith
  have key := hfkg F (fun x => c x - F x) hFmono hgmono
  have hFF : ∀ x, F x * F x = F x := by
    intro x; simp only [hF]; split_ifs <;> norm_num
  have hFi : ∀ x i, (if f x = true ∧ x i = true then (1 : ℚ) else 0) = F x * (if x i = true then (1 : ℚ) else 0) := by
    intro x i; simp only [hF]; split_ifs <;> simp_all

  have hR1 : ∀ i : Fin N, (∑ x, μ x * (if f x = true ∧ x i = true then (1 : ℚ) else 0)) =
      ∑ x, μ x * (F x * (if x i = true then (1 : ℚ) else 0)) := by
    intro i; apply Finset.sum_congr rfl; intro x _; rw [hFi]
  simp_rw [hR1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i x => μ x * (F x * (if x i = true then (1 : ℚ) else 0)))]
  rw [Finset.sum_comm (f := fun i x => μ x * (if x i = true then (1 : ℚ) else 0))]
  simp_rw [← Finset.mul_sum]
  have e1 : ∀ x, μ x * (F x * (c x - F x)) = μ x * (F x * c x) - μ x * F x := by
    intro x; rw [mul_sub, mul_sub, hFF]
  have e2 : ∀ x, μ x * (c x - F x) = μ x * c x - μ x * F x := by intro x; ring
  simp_rw [e1, e2, Finset.sum_sub_distrib] at key
  simp only [hc] at key ⊢
  simp only [hF] at key ⊢
  nlinarith [key]
