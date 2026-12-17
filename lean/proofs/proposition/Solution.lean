-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S1.Digit.ThueMorseShiftStateCount

open D5.S0.Automata.DFAOStateLowerBound
open D5.S1.Digit.ThueMorseShiftStateCount

universe u

private theorem wordValue_agrees (w : List Bool) :
    MoradiShiftWordValue w = wordValue w := by
  induction w with
  | nil => rfl
  | cons bit tail ih =>
    simp only [MoradiShiftWordValue, wordValue, ih]

private theorem target_agrees (c : ℕ) (w : List Bool) :
    MoradiShiftTarget c w = target c w := by
  unfold MoradiShiftTarget target
  rw [wordValue_agrees]
  rfl

private theorem count_agrees (c : ℕ) :
    MoradiShiftStateCount c = stateCount c := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro c
  obtain ⟨hcard, hmachine, _, hlower⟩ := exact_state_count c
  constructor
  · let m := machine c
    let A : MoradiShiftDFAO (State c) := ⟨m.start, m.step, m.output⟩
    refine ⟨State c, inferInstance, A, hcard.trans (count_agrees c).symm, ?_⟩
    intro w
    change m.evalOutput w = MoradiShiftTarget c w
    exact (hmachine w).trans (target_agrees c w).symm
  · intro Q _ A hA
    let m : DFAO Bool Bool Q :=
      { start := A.start, step := A.step, accept := ∅, output := A.output }
    rw [count_agrees]
    apply hlower Q m
    intro w
    change A.evalOutput w = target c w
    exact (hA w).trans (target_agrees c w)
