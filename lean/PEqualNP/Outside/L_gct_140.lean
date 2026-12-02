import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_140_aux

def amask : Fin 6 → Fin 3 → Bool :=
  ![![true, false, false], ![false, true, false], ![false, false, true],
    ![true, true, false], ![true, false, true], ![false, true, true]]

def sgn : Fin 6 → Fin 3 → ℤ :=
  ![![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

def kk : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 1], ![1, 0, 2], ![2, 2, 0], ![1, 1, 0], ![2, 0, 1], ![0, 2, 2]]

def A (F : Type) [Field F] (i : Fin 6) (a : Fin 3) : F := if amask i a then 1 else 0

def C (F : Type) [Field F] (i : Fin 6) (b c : Fin 3) : F :=
  if c = kk i b then ((sgn i b : ℤ) : F) else 0

def D (F : Type) [Field F] (i : Fin 6) (b d : Fin 3) : F := if d = kk i b then 1 else 0

end PEqualNP.Outside.L_gct_140_aux

open PEqualNP.Outside.L_gct_140_aux in
theorem PEqualNP.Outside.L_gct_140 : (∀ (F : Type) [Field F], PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F)) := by
  intro F _
  refine ⟨fun i a b c d => A F i a * C F i b c * D F i b d,
    fun i => ⟨A F i, C F i, D F i, fun _ _ _ _ => rfl⟩, ?_⟩
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [PEqualNP.RiffleRank.pairId, Fin.sum_univ_succ, A, C, D, amask, sgn, kk]
