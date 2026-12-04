import Gp8.Steps

/-!
# Runs that return to anchor states

A run of the machine can leave the states a statement is about for a
while: a tick interrupts the program, and the kernel runs its handler
before the program goes on. `run_anchors` turns a statement about one
step between such states into one about every step of a run.

Given anchor states `A` and exit states `E`, if every anchor is an exit
or reaches another anchor after some positive number of steps, then for
every step `k` of a run from an anchor there is an anchor `j ≤ k` that is
an exit, or from which the run reaches a later anchor after `k`: `k` is
inside a stretch between two anchors, or comes after an exit. After the
first exit the statement says nothing more.
-/

namespace Machine

variable {σ : Type} (bus : Bus σ)

theorem run_add' : ∀ (a b : Nat) (m : Machine σ), run bus (a + b) m = run bus b (run bus a m)
  | 0, b, m => by simp [run]
  | a + 1, b, m => by
    rw [Nat.add_right_comm]; exact run_add' a b (m.cycle bus)

theorem run_anchors (A E : Machine σ → Prop)
    (hstep : ∀ s, A s → E s ∨ ∃ l, 1 ≤ l ∧ A (run bus l s)) (p : Machine σ) (hp : A p) :
    ∀ k, ∃ j ≤ k, A (run bus j p) ∧
      (E (run bus j p) ∨ ∃ l, k < j + l ∧ A (run bus (j + l) p)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, Nat.le_refl 0, hp, ?_⟩
    rcases hstep p hp with h | ⟨l, hl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, by omega, by simpa [run] using h⟩
  | succ k ih =>
    obtain ⟨j, hj, hA, h⟩ := ih
    rcases h with h | ⟨l, hl, hA'⟩
    · exact ⟨j, by omega, hA, Or.inl h⟩
    · by_cases e : k + 1 < j + l
      · exact ⟨j, by omega, hA, Or.inr ⟨l, e, hA'⟩⟩
      · have e' : j + l = k + 1 := by omega
        rw [e'] at hA'
        refine ⟨k + 1, Nat.le_refl _, hA', ?_⟩
        rcases hstep _ hA' with h2 | ⟨l2, hl2, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨l2, by omega, by rw [run_add']; exact h2⟩

end Machine
