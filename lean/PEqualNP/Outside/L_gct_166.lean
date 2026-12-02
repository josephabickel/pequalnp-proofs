import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) := by
  intro d q g hq hc hs
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range fun j => g j - 1)
  have hbfin : b.Finite := (Set.finite_range _).subset hbT
  refine ⟨hbfin.toFinset, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    apply le_antisymm
    · exact Ideal.span_mono hbT
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hmem : g j - 1 ∈ Submodule.span ℂ b := hspan ▸ Submodule.subset_span ⟨j, rfl⟩
      have hle : Submodule.span ℂ b ≤ (Ideal.span b).restrictScalars ℂ :=
        Submodule.span_le.mpr (fun x hx => Ideal.subset_span hx)
      exact hle hmem
  · have hcard : Module.finrank ℂ (Submodule.span ℂ (hbfin.toFinset : Set (MvPolynomial (Fin d) ℂ))) = hbfin.toFinset.card := by
      apply finrank_span_finset_eq_card
      rw [Set.Finite.coe_toFinset]
      exact hli
    rw [Set.Finite.coe_toFinset, hspan] at hcard
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have h1 : (1 : MvPolynomial (Fin d) ℂ) ∈ Submodule.span ℂ (Set.range g) := by
      have : (1 : MvPolynomial (Fin d) ℂ) = (q : ℂ)⁻¹ • ∑ j, g j := by
        rw [hs, MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hq0, map_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩)
    have hTle : Submodule.span ℂ (Set.range fun j => g j - 1) ≤ Submodule.span ℂ (Set.range g) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) h1
    have hker : Submodule.span ℂ (Set.range fun j => g j - 1) ≤
        LinearMap.ker (MvPolynomial.lcoeff ℂ (0 : Fin d →₀ ℕ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_zero_one]
      rw [← MvPolynomial.constantCoeff_eq, hc j, sub_self]
    have hlt : Submodule.span ℂ (Set.range fun j => g j - 1) < Submodule.span ℂ (Set.range g) := by
      refine lt_of_le_of_ne hTle ?_
      intro heq
      have h1' := hker (heq ▸ h1)
      simp at h1'
    haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
