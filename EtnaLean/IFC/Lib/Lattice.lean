import EtnaLean.IFC.Labels
/-!
# IFC correctness: the label lattice

`flows` is a partial order with least element `L` and `join` as least upper bound. All by case
analysis on the four labels.
-/

namespace IFC.Lib
open IFC Label

theorem flows_refl (l : Label) : flows l l = true := by
  cases l <;> rfl

theorem flows_trans {a b c : Label} (h1 : flows a b = true) (h2 : flows b c = true) :
    flows a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [flows]

theorem flows_antisymm {a b : Label} (h1 : flows a b = true) (h2 : flows b a = true) : a = b := by
  cases a <;> cases b <;> simp_all [flows]

theorem flows_bot (l : Label) : flows bot l = true := by
  cases l <;> rfl

theorem flows_L (l : Label) : flows L l = true := by
  cases l <;> rfl

theorem flows_join (a b c : Label) : flows (join a b) c = (flows a c && flows b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem flows_join_left (a b : Label) : flows a (join a b) = true := by
  cases a <;> cases b <;> rfl

theorem flows_join_right (a b : Label) : flows b (join a b) = true := by
  cases a <;> cases b <;> rfl

theorem join_comm (a b : Label) : join a b = join b a := by
  cases a <;> cases b <;> rfl

theorem join_assoc (a b c : Label) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_bot_left (a : Label) : join bot a = a := by
  cases a <;> rfl

theorem join_bot_right (a : Label) : join a bot = a := by
  cases a <;> rfl

/-- `join` and `flows` as Props: the join is observable iff both are. -/
theorem flows_join_iff {a b c : Label} : flows (join a b) c = true ↔ flows a c = true ∧ flows b c = true := by
  rw [flows_join]; simp

theorem flows_join_of {a b c : Label} (ha : flows a c = true) (hb : flows b c = true) :
    flows (join a b) c = true :=
  flows_join_iff.2 ⟨ha, hb⟩

theorem flows_of_join_left {a b c : Label} (h : flows (join a b) c = true) : flows a c = true :=
  (flows_join_iff.1 h).1

theorem flows_of_join_right {a b c : Label} (h : flows (join a b) c = true) : flows b c = true :=
  (flows_join_iff.1 h).2

theorem mem_all_labels (l : Label) : l ∈ all_labels := by
  cases l <;> simp [all_labels]

theorem mem_allThingsBelow {l l' : Label} : l' ∈ allThingsBelow l ↔ flows l' l = true := by
  simp [allThingsBelow, mem_all_labels]

end IFC.Lib
