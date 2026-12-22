import FormalConjectures.ErdosProblems.«1074»

-- Shortening by Tarek Ziad Mohamed Tawfiq Elkhouly (@tarek-zy) with OpenAI Codex.
-- Based on @science-prince and @varjain11, original proof by @Slayzkami.
-- Predicate equivalence from PR #129640. Check each rank directly.
open Nat Erdos1074

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.PillaiPrimes_init := by
  let P (n : ℕ) := n.Prime ∧ ∃ m < n, 1 ≤ m ∧ n % m ≠ 1 % m ∧ n ∣ m ! + 1
  have e : (· ∈ PillaiPrimes) = P := funext fun _ => propext ⟨fun ⟨a, m, h⟩ => ⟨a, m,
    not_le.1 fun q => a.not_dvd_one ((Nat.dvd_add_right (a.dvd_factorial.2 q)).1 h.2.2),
    h⟩, fun ⟨a, m, _, h⟩ => ⟨a, m, h⟩⟩
  have H (i x : ℕ) : P x ∧ count P x = i → nth P i = x := fun ⟨a,b⟩ => b ▸ nth_count a
  rw [e, show Set.Icc 0 5 = {0,1,2,3,4,5} by ext; simp; omega]
  simp [Set.image_insert_eq]
  repeat' first | exact H _ _ (by decide) | congr 1
