import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.PrepCleanupPlan

namespace Kernel.Proofs.Registry.PC.UnmapJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct Direct.SlotMap Direct.UserMap Direct.NetRun.DenialVisit
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def kept (p : Addr) : Prop := Widen Journal.kept p ∨ SlotModel.Trap.Ist p
abbrev Cert := Avoid.OtherCert kept

theorem kept.input {p : Addr} (h : kept p) : SlotModel.Trap.Inputs p :=
  h.imp_left (Widen.input (fun _ => Journal.kept_input) p)

theorem store {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids Journal.kept (Write.store a v).journal)
    (hi : a.toNat + n/8 ≤ 2^64)
    (pass : ∀ p, Window a.toNat (n/8) p → ¬ PassiveBytes p)
    (ist : ∀ p, Window a.toNat (n/8) p → ¬ SlotModel.Trap.Ist p) :
    Avoids kept (Write.store a v).journal := by
  have fr := widenStore old hi pass
  have fi : Avoids SlotModel.Trap.Ist (Write.store a v).journal := .store old.1 ist hi
  exact ⟨old.1,fun p v m h => h.elim (fr.2 p v m) (fi.2 p v m)⟩

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  apply store (Journal.above lo hi) (by omega)
  · intro p hp hit
    have := hit.bounds
    unfold Window at hp
    omega
  · intro p hp hit
    unfold SlotModel.Trap.Ist at hit
    unfold Window at hp
    omega

theorem leafAvoid (s : Fin 16) {i : Nat} (hi : i < 32768) :
    Avoids kept (Write.store (table s 3 + BitVec.ofNat 64 (8*i)) 0#64).journal := by
  have lo := (SlotInit.bounds s 3 (by decide)).1
  have up := (SlotModel.UserMap.leaves_workspace s).1
  have pos := addr_sum (table s 3) (8*i) (by omega)
  apply store (Journal.leafAvoid s hi) (by omega)
  · intro p hp hit
    have := hit.bounds
    unfold Window at hp
    omega
  · intro p hp hit
    unfold SlotModel.Trap.Ist at hit
    unfold Window at hp
    omega

theorem countAvoid (s : Fin 16) : Avoids kept (Write.store (countAddr s) 0#64).journal := by
  have lo := count_nat s
  apply store (Journal.countAvoid s) (by omega)
  · intro p hp hit
    unfold Window at hp
    rcases hit with (u | ⟨j,h⟩) | pid | (c | d) | budget | admin
    · unfold Window at u
      omega
    · unfold Window at h
      by_cases eq : s.val = j.val <;> omega
    · unfold Window at pid
      omega
    · unfold Window at c
      omega
    · unfold Window at d
      omega
    · unfold NetRun.BudgetBytes Window at budget
      omega
    · unfold Window at admin
      omega
  · intro p hp hit
    unfold SlotModel.Trap.Ist at hit
    unfold Window at hp
    omega

theorem exitWord {a : Addr} (ha : SlotModel.FaultDispatch.ExitStack a) (v : Addr) :
    Avoids kept (Write.store (a-8) v).journal := by
  have lo := ha.lo
  have hi := ha.hi
  have w := ha.word
  exact above (by omega) (by omega)

leaf_journal_in Kernel.Proofs.Registry.PC.UnmapJournal SlotModel.UserMap.user_unmap_all
leaf_journal_in Kernel.Proofs.Registry.PC.UnmapJournal SlotModel.FaultDispatch.exit_call
leaf_journal_in Kernel.Proofs.Registry.PC.UnmapJournal SlotModel.FaultDispatch.exit_root
leaf_journal_in Kernel.Proofs.Registry.PC.UnmapJournal Schedule.ret_block

end Kernel.Proofs.Registry.PC.UnmapJournal
