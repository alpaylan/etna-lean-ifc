import EtnaLean.IFC.Claims.OpWrite_10.Pred
import EtnaLean.IFC.Lib.Mem
import EtnaLean.IFC.Lib.Indist
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpWrite_10: the step S, and the `Write` step under both tables

`Sb x` / `Sf x`: one machine step of both states of the input under the buggy / base table (the
outputs `propSSNI_smart` reads). The two tables differ only in the label of the atom `Write`
stores: the base labels it with the overwritten atom's label `lOld` (`Lab4`), the bug with `⊥ = L`
(`BOT`). The side condition `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` and the PC label are the same
(`run_tmr_Sb_write`, `run_tmr_Sf_write`).

A `Write` step is the lookups `writeOperands` (from `Pred.lean`) makes and a store
(`fstep_write`, `fstep_write_inv`); a store at a slot that `load` finds succeeds
(`store_of_load`), and afterwards `load` sees the stored atom there and the old one elsewhere
(`load_store_same`, `load_store_other`); frame labels do not change (`mlab_store`).

Only basic library lemmas are used here (`Lib/Mem.lean`, `Lib/Lists.lean`, `Lib/Indist.lean`,
`Lib/Lattice.lean`).
-/

namespace IFC.Claims.OpWrite_10
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- S under the buggy table: one step of both states. -/
def Sb (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sb_OpWrite_10.rules st1, fstep IFC.Sb_OpWrite_10.rules st2)

/-- S under the base table: one step of both states. -/
def Sf (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The `Write` rule of both tables -/

/-- The side condition of `Write`, the same in both tables. -/
def writeCond (pc lp lf lv lOld : Label) : Bool :=
  flows (join (join pc lp) lv) (join lf lOld)

theorem run_tmr_Sb_write (lp lf lv lOld pc : Label) :
    run_tmr IFC.Sb_OpWrite_10.rules .OpWrite #v[lp, lf, lv, lOld] pc =
      if writeCond pc lp lf lv lOld then some (some Label.L, pc) else none := by
  unfold writeCond
  show (match flows (join (join pc lp) lv) (join lf lOld) with
    | false => none | true => some (some Label.L, pc)) = _
  cases flows (join (join pc lp) lv) (join lf lOld) <;> rfl

theorem run_tmr_Sf_write (lp lf lv lOld pc : Label) :
    run_tmr IFC.Sf.rules .OpWrite #v[lp, lf, lv, lOld] pc =
      if writeCond pc lp lf lv lOld then some (some lOld, pc) else none := by
  unfold writeCond
  show (match flows (join (join pc lp) lv) (join lf lOld) with
    | false => none | true => some (some lOld, pc)) = _
  cases flows (join (join pc lp) lv) (join lf lOld) <;> rfl

/-- If the overwritten atom is labelled `L`, the side condition puts the PC and pointer labels
below the frame label. -/
theorem writeCond_old_L {pc lp lf lv : Label} (h : writeCond pc lp lf lv .L = true) :
    flows pc lf = true ∧ flows lp lf = true := by
  have h' : flows (join (join pc lp) lv) lf = true := by
    have e : join lf .L = lf := join_bot_right lf
    simpa [writeCond, e] using h
  have h1 := flows_of_join_left h'
  exact ⟨flows_of_join_left h1, flows_of_join_right h1⟩

/-! ## A `Write` step, under any table -/

theorem fstep_write {t : table} {im : imem} {μ μ' : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf rl rpc : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf)
    (ht : run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = some (some rl, rpc))
    (hs : store μ p (Atm v rl) = some μ') :
    fstep t (St im μ s r (PAtm j LPC)) = some (St im μ' s r (PAtm (j + 1) rpc)) := by
  simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl, hm, ht, hs]

theorem fstep_write_none {t : table} {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf)
    (ht : run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = none) :
    fstep t (St im μ s r (PAtm j LPC)) = none := by
  simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl, hm, ht]

theorem fstep_write_inv {t : table} {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {st' : SState}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h : fstep t (St im μ s r (PAtm j LPC)) = some st') :
    ∃ p lp v lv vOld lOld lf rl rpc μ',
      registerContent r r1 = some (Atm (Vptr p) lp) ∧ registerContent r r2 = some (Atm v lv) ∧
      load μ p = some (Atm vOld lOld) ∧ mlab μ p = some lf ∧
      run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = some (some rl, rpc) ∧
      store μ p (Atm v rl) = some μ' ∧ st' = St im μ' s r (PAtm (j + 1) rpc) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some] at h
  split at h
  · rename_i p lp v lv h1 h2
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨vOld, lOld⟩, hl, h⟩ := h
    simp only at h
    obtain ⟨lf, hm, h⟩ := h
    split at h
    · rename_i rl rpc ht
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨μ', hs, h⟩ := h
      cases h
      exact ⟨p, lp, v, lv, vOld, lOld, lf, rl, rpc, μ', h1, h2, hl, hm, ht, hs, rfl⟩
    · cases h
  · cases h

/-! ## `writeOperands` -/

theorem writeOperands_some {st : SState} {w : WriteOperands} (h : writeOperands st = some w) :
    ∃ r1 r2 vOld, SState_instr_lookup st = some (Write r1 r2) ∧
      registerContent (st_regs st) r1 = some (Atm (Vptr w.ptr) w.ptrLab) ∧
      registerContent (st_regs st) r2 = some (Atm w.val w.valLab) ∧
      load (st_mem st) w.ptr = some (Atm vOld w.oldLab) ∧
      mlab (st_mem st) w.ptr = some w.frameLab := by
  simp only [writeOperands] at h
  split at h
  · rename_i r1 r2 hi
    split at h
    · rename_i p lp v lv h1 h2
      split at h
      · rename_i vOld lo lf hl hm
        cases h
        exact ⟨r1, r2, vOld, hi, h1, h2, hl, hm⟩
      · cases h
    · cases h
  · cases h

theorem writeOperands_eq {st : SState} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label}
    {v vOld : Value} (hi : SState_instr_lookup st = some (Write r1 r2))
    (h1 : registerContent (st_regs st) r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent (st_regs st) r2 = some (Atm v lv))
    (hl : load (st_mem st) p = some (Atm vOld lOld)) (hm : mlab (st_mem st) p = some lf) :
    writeOperands st = some ⟨p, lp, v, lv, lf, lOld⟩ := by
  simp only [writeOperands, hi, h1, h2, hl, hm]

theorem writeEnabled_eq (st : SState) (w : WriteOperands) :
    writeEnabled st w = writeCond (pc_lab (st_pc st)) w.ptrLab w.frameLab w.valLab w.oldLab := rfl

/-! ## Memory -/

/-- A store into a slot that exists succeeds, and the slot then holds the stored atom. -/
theorem store_exists {m : memory} {f : mframe} {addr : Int} {lf : Label} {d : List Atom}
    {old : Atom} (hf : Memory.get_memframe m f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some old) (a : Atom) :
    ∃ m', store m (Ptr f addr) a = some m' := by
  obtain ⟨h0, hlt⟩ := nth_error_Z_some_iff.1 ⟨_, hn⟩
  have hu : update_list_Z d addr a = some (d.set addr.toNat a) := by
    rw [update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]
  obtain ⟨i, s⟩ := f
  have hf' := hf
  rw [get_memframe_eq] at hf'
  cases hfind : m.find s with
  | none => simp [hfind] at hf'
  | some l =>
    simp only [hfind] at hf'
    obtain ⟨hi0, hil⟩ := nth_error_Z_some_iff.1 ⟨_, hf'⟩
    let fr : frame := .Fr lf (d.set addr.toNat a)
    have hu' : update_list_Z l i fr = some (l.set i.toNat fr) := by
      rw [update_list_Z_eq, ite_eq_left ⟨hi0, by omega⟩]
    have hupd : Memory.upd_memframe m (i, s) fr = some (m.add s (l.set i.toNat fr)) := by
      simp only [Memory.upd_memframe, hfind, hu']
    exact ⟨m.add s (l.set i.toNat fr), by simp only [store, hf, hu, hupd, fr]⟩

theorem store_of_load {m : memory} {p : Pointer} {old : Atom} (hl : load m p = some old)
    (a : Atom) : ∃ m', store m p a = some m' := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨_, _, hf, hn⟩ := load_some hl
  exact store_exists hf hn a

theorem load_store {m m' : memory} {p : Pointer} {a : Atom} (hs : store m p a = some m')
    (q : Pointer) : load m' q = if q = p then some a else load m q := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨g, k⟩ := q
  obtain ⟨lf, d, d', hf, hu, hm'⟩ := store_some hs
  simp only at hf hu hm'
  simp only [load, hm' g]
  by_cases hg : g = f
  · subst hg
    simp only [ite_true, hf, nth_error_Z_update hu k, Ptr.injEq, true_and]
  · simp [hg]

theorem load_store_same {m m' : memory} {p : Pointer} {a : Atom} (hs : store m p a = some m') :
    load m' p = some a := by
  rw [load_store hs, ite_eq_left rfl]

theorem load_store_other {m m' : memory} {p q : Pointer} {a : Atom}
    (hs : store m p a = some m') (hq : q ≠ p) : load m' q = load m q := by
  rw [load_store hs, ite_eq_right hq]

theorem mlab_store {m m' : memory} {p : Pointer} {a : Atom} (hs : store m p a = some m')
    (q : Pointer) : mlab m' q = mlab m q := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨g, k⟩ := q
  obtain ⟨lf, d, d', hf, hu, hm'⟩ := store_some hs
  simp only at hf hu hm'
  simp only [mlab, hm' g]
  by_cases hg : g = f
  · subst hg; simp [hf]
  · simp [hg]

/-- In indistinguishable memories, a slot in an observable frame (observable stamp and frame
label) that one memory has, the other has too, with an indistinguishable atom. -/
theorem memIndist_load {lab : Label} {m1 m2 : memory} (h : MemIndist lab m1 m2) {f : mframe}
    {addr : Int} (hst : flows f.2 lab = true) {lf : Label} (hm : mlab m1 (Ptr f addr) = some lf)
    (hlf : flows lf lab = true) {a1 : Atom} (h1 : load m1 (Ptr f addr) = some a1) :
    ∃ a2, load m2 (Ptr f addr) = some a2 ∧ indist_atom lab a1 a2 = true := by
  obtain ⟨d1, hf1⟩ := mlab_some hm
  simp only at hf1
  have hb := h f hst
  rw [hf1] at hb
  cases hf2 : Memory.get_memframe m2 f with
  | none => rw [hf2] at hb; simp [indist_option] at hb
  | some f2 =>
    rw [hf2] at hb
    obtain ⟨l2, d2⟩ := f2
    obtain ⟨-, hd⟩ := indist_frame_iff.1 hb
    have hn1 : nth_error_Z d1 addr = some a1 := by simpa [load, hf1] using h1
    have hl := indist_list_nth_error_Z (hd hlf) addr
    rw [hn1] at hl
    cases hn2 : nth_error_Z d2 addr with
    | none => rw [hn2] at hl; simp [indist_option] at hl
    | some a2 =>
      rw [hn2] at hl
      exact ⟨a2, by simp [load, hf2, hn2], hl⟩

/-! ## The `Write` step from `writeOperands` -/

/-- A `Write` with operands `w` whose rule answers `rl` (and keeps the PC label) stores `w.val @ rl`
at `w.ptr` and moves to the next instruction. -/
theorem fstep_of_writeOperands {t : table} {im : imem} {μ : memory} {s : Stack} {r : regSet}
    {j : Int} {pc rl : Label} {w : WriteOperands}
    (hw : writeOperands (St im μ s r (PAtm j pc)) = some w)
    (ht : run_tmr t .OpWrite #v[w.ptrLab, w.frameLab, w.valLab, w.oldLab] pc = some (some rl, pc)) :
    ∃ μ', store μ w.ptr (Atm w.val rl) = some μ' ∧
      fstep t (St im μ s r (PAtm j pc)) = some (St im μ' s r (PAtm (j + 1) pc)) := by
  obtain ⟨r1, r2, vOld, hi, h1, h2, hl, hm⟩ := writeOperands_some hw
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem] at hi h1 h2 hl hm
  obtain ⟨μ', hs⟩ := store_of_load hl (Atm w.val rl)
  exact ⟨μ', hs, fstep_write hi h1 h2 hl hm ht hs⟩

theorem step_Sb {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int} {pc : Label}
    {w : WriteOperands} (hw : writeOperands (St im μ s r (PAtm j pc)) = some w)
    (hen : writeEnabled (St im μ s r (PAtm j pc)) w = true) :
    ∃ μ', store μ w.ptr (Atm w.val .L) = some μ' ∧
      fstep IFC.Sb_OpWrite_10.rules (St im μ s r (PAtm j pc)) =
        some (St im μ' s r (PAtm (j + 1) pc)) :=
  fstep_of_writeOperands hw (by rw [run_tmr_Sb_write, ite_eq_left (show writeCond pc _ _ _ _ = true from hen)])

theorem step_Sf {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int} {pc : Label}
    {w : WriteOperands} (hw : writeOperands (St im μ s r (PAtm j pc)) = some w)
    (hen : writeEnabled (St im μ s r (PAtm j pc)) w = true) :
    ∃ μ', store μ w.ptr (Atm w.val w.oldLab) = some μ' ∧
      fstep IFC.Sf.rules (St im μ s r (PAtm j pc)) = some (St im μ' s r (PAtm (j + 1) pc)) :=
  fstep_of_writeOperands hw (by rw [run_tmr_Sf_write, ite_eq_left (show writeCond pc _ _ _ _ = true from hen)])

end IFC.Claims.OpWrite_10
