import EtnaLean.IFC.Lib.WF
import EtnaLean.IFC.Lib.MemIndist
/-!
# IFC correctness: helpers for the per-instruction noninterference cases

Registers of indistinguishable register sets, frames at an observable pointer of a well-formed
state, building `indist` from its parts, and which instructions can lower the PC label.
-/

namespace IFC.Lib
open IFC Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

variable {obs : Label}

theorem reg_indist {r1 r2 : regSet} (hr : indist_list indist_atom obs r1 r2 = true) {x : regId}
    {v1 v2 : Value} {K1 K2 : Label} (h1 : registerContent r1 x = some (Atm v1 K1))
    (h2 : registerContent r2 x = some (Atm v2 K2)) : K1 = K2 ∧ (flows K1 obs = true → v1 = v2) :=
  indist_atom_iff.1 (indist_list_nth_error_Z_some hr h1 h2)

theorem regs_update_indist {r1 r2 r1' r2' : regSet} (hr : indist_list indist_atom obs r1 r2 = true)
    {x : regId} {a1 a2 : Atom} (ha : indist_atom obs a1 a2 = true)
    (h1 : registerUpdate r1 x a1 = some r1') (h2 : registerUpdate r2 x a2 = some r2') :
    indist_list indist_atom obs r1' r2' = true :=
  indist_list_update_list_Z hr ha h1 h2

/-- A frame pointed to by an observable register of a well-formed state with an observable PC
has an observable stamp. -/
theorem wf_reg_ptr {im : imem} {μ : memory} {s : List StackFrame} {r : regSet} {j : Int}
    {LPC : Label} (hwf : WF (St im μ (.ST s) r (PAtm j LPC))) (hLPC : flows LPC obs = true)
    {x : regId} {fp : mframe} {addr : Int} {K : Label}
    (h : registerContent r x = some (Atm (Vptr (Ptr fp addr)) K)) (hK : flows K obs = true) :
    flows fp.2 obs = true :=
  hwf obs fp (reach_root_reg hLPC (mem_of_registerContent h) ⟨addr, K, rfl, hK⟩)

theorem mlab_frame {μ : memory} {fp : mframe} {addr : Int} {C lab : Label} {data : List Atom}
    (h : mlab μ (Ptr fp addr) = some C) (hf : Memory.get_memframe μ fp = some (.Fr lab data)) :
    lab = C := by
  obtain ⟨d, hd⟩ := mlab_some h
  simp only at hd
  rw [hf] at hd
  simp only [Option.some.injEq, memframe.Fr.injEq] at hd
  exact hd.1

theorem load_frame {μ : memory} {fp : mframe} {addr : Int} {a : Atom} {C : Label}
    (h : IFC.load μ (Ptr fp addr) = some a) (hc : mlab μ (Ptr fp addr) = some C) :
    ∃ data, Memory.get_memframe μ fp = some (.Fr C data) ∧ nth_error_Z data addr = some a := by
  obtain ⟨lab, data, hf, hn⟩ := load_some h
  simp only at hf hn
  obtain rfl := mlab_frame hc hf
  exact ⟨data, hf, hn⟩

/-- `indist` from its parts: indistinguishable memories and stacks, and when a PC is observable,
equal PCs and indistinguishable registers. -/
theorem indist_intro {im : imem} {m1 m2 : memory} {s1 s2 : List StackFrame} {r1 r2 : regSet}
    {pc1 pc2 : Ptr_atom} (hm : MemIndist obs m1 m2)
    (hs : indist_list indist_stackFrame obs s1 s2 = true)
    (hl : flows (pc_lab pc1) obs = true ∨ flows (pc_lab pc2) obs = true →
      pc1 = pc2 ∧ indist_list indist_atom obs r1 r2 = true) :
    indist obs (St im m1 (.ST s1) r1 pc1) (St im m2 (.ST s2) r2 pc2) = true := by
  refine indist_St.2 ⟨rfl, hm, ?_⟩
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := hl h
    exact ⟨h1, hs, h2⟩
  · exact indist_cropTop hs

/-- `indist` of two states whose PCs are not observable: memories and cropped stacks. -/
theorem indist_intro_high {im : imem} {m1 m2 : memory} {s1 s2 : List StackFrame} {r1 r2 : regSet}
    {pc1 pc2 : Ptr_atom} (hm : MemIndist obs m1 m2) (h1 : flows (pc_lab pc1) obs = false)
    (h2 : flows (pc_lab pc2) obs = false)
    (hs : indist_list indist_stackFrame obs (cropTop obs s1) (cropTop obs s2) = true) :
    indist obs (St im m1 (.ST s1) r1 pc1) (St im m2 (.ST s2) r2 pc2) = true := by
  refine indist_St.2 ⟨rfl, hm, ?_⟩
  rw [ite_eq_right (by simp [h1, h2])]
  exact hs

theorem flows_false_of_join_left {a b c : Label} (h : flows a c = false) : flows (join a b) c = false := by
  cases h' : flows (join a b) c
  · rfl
  · rw [flows_of_join_left h'] at h; cases h

theorem flows_false_of_join_right {a b c : Label} (h : flows b c = false) : flows (join a b) c = false := by
  cases h' : flows (join a b) c
  · rfl
  · rw [flows_of_join_right h'] at h; cases h

/-- Only `BRet` can make the PC label lower: for any other instruction, an observable new PC
label means an observable old one. -/
theorem Step.pc_mono {i : Instr} {st st' : SState} (hs : Step i st st') (hi : i ≠ BRet)
    (h : flows (pc_lab (st_pc st')) obs = true) : flows (pc_lab (st_pc st)) obs = true := by
  cases hs with
  | bRet => exact absurd rfl hi
  | bCall => exact flows_of_join_right h
  | load => exact flows_of_join_left h
  | jump => exact flows_of_join_left h
  | bnz => exact flows_of_join_right h
  | mSize => exact flows_of_join_left h
  | _ => exact h

end IFC.Lib
