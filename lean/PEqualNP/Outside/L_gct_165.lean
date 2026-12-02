import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_165_aux

open MvPolynomial

noncomputable def lin (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ) (i : Fin 3) (j : Fin q) :
    MvPolynomial (Option (Fin d)) ℂ :=
  X none + ∑ k, C (l k (i, j)) * X (some k)

noncomputable def P (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ) :
    MvPolynomial (Option (Fin d)) ℂ :=
  ∑ j, lin d q l 0 j * lin d q l 1 j * lin d q l 2 j - C (q : ℂ) * X none ^ 3

end PEqualNP.Outside.L_gct_165_aux

open PEqualNP.Outside.L_gct_165_aux MvPolynomial in
theorem PEqualNP.Outside.L_gct_165 : (∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ), (∀ (ε : ℂ) (u : Fin d → ℂ), ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) * (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) → ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S), ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) * (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3) := by
  intro d q l h S _ _ ε u
  have hP : P d q l = 0 := by
    apply MvPolynomial.funext
    intro x
    have := h (x none) (fun k => x (some k))
    simp only [P, lin, map_sub, map_sum, map_mul, map_add, map_pow, eval_X, eval_C, map_zero]
    rw [sub_eq_zero, ← this]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_comm (l _ _)]
  have h2 := congrArg (aeval (fun o : Option (Fin d) => o.elim ε u)) hP
  simp only [P, lin, map_sub, map_sum, map_mul, map_add, map_pow, aeval_X, aeval_C, map_zero,
    Option.elim, map_natCast] at h2
  exact sub_eq_zero.mp h2
