import Kernel.Proofs.RunGuardPhysicalReload

namespace Kernel.Proofs.Registry.PC.ReturnJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct Direct.NetRun.DenialVisit
open Direct.LoaderBoundary (Avoids)
open Direct.Schedule (stackTF cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Extra (p : Addr) : Prop := PassiveBytes p ∨ Window 0x62a9c0 22 p

theorem Extra.input {p : Addr} (h : Extra p) : Inputs p := by
  rcases h with old | range
  · exact old.input
  unfold Window at range
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

abbrev kept := RunGuardCold.ReturnLog.Bytes Extra
abbrev Cert := Avoid.OtherCert kept

theorem original {p : Addr} (h : Widen Journal.kept p) : kept p :=
  h.elim Or.inl (fun q => .inr (.inl q))

theorem addFilter {a : Addr} {n : Nat} {v : BitVec n}
    (h : Avoids (Widen Journal.kept) (Write.store a v).journal)
    (bound : a.toNat + n/8 ≤ 2^64)
    (apart : a.toNat + n/8 ≤ 0x62a9c0 ∨ 0x62a9c0 + 22 ≤ a.toNat) :
    Avoids kept (Write.store a v).journal := by
  have miss : Avoids (Window 0x62a9c0 22) (Write.store a v).journal := by
    refine .store h.1 ?_ bound
    intro p hp hit
    unfold Window at hp hit
    omega
  refine ⟨h.1,?_⟩
  rintro p b mem (old | extra | filter)
  · exact h.2 p b mem (.inl old)
  · exact h.2 p b mem (.inr extra)
  exact miss.2 p b mem filter

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal :=
  addFilter (PhysicalJournal.above lo hi) (by omega) (.inr (by omega))

theorem mode (i : Fin 16) (v : BitVec 32) :
    Avoids kept (Write.store (SlotModel.Schedule.modeAddr i) v).journal := by
  have := SlotModel.Schedule.mode_nat i
  exact addFilter (PhysicalJournal.mode i v) (by omega) (.inl (by omega))

theorem stackWord {k : Nat} (hk : k < 22) (v : Addr) :
    Avoids kept (Write.store (cell stackTF k) v).journal := by
  have a : (cell stackTF k).toNat = 0x123ff50 + 8*k :=
    addr_sum stackTF (8*k) (by change 0x123ff50 + 8*k < 2^64; omega)
  exact above (by omega) (by omega)

leaf_journal_in Kernel.Proofs.Registry.PC.ReturnJournal SlotModel.SysTransition.FastSelection.reload
leaf_journal_in Kernel.Proofs.Registry.PC.ReturnJournal SlotModel.SysTransition.bad_sysret
leaf_journal_in Kernel.Proofs.Registry.PC.ReturnJournal SlotModel.Schedule.fresh_return
leaf_journal_in Kernel.Proofs.Registry.PC.ReturnJournal SlotModel.Schedule.restart_return
leaf_journal_in Kernel.Proofs.Registry.PC.ReturnJournal SlotModel.SysTransition.FaultSelection.reload
leaf_journal_in Kernel.Proofs.Registry.PC.ReturnJournal SlotModel.Schedule.fault_fresh_return
leaf_journal_at Kernel.Proofs.Registry.PC.ReturnJournal Kernel.Proofs.Registry.PC.Journal.badSelection

end Kernel.Proofs.Registry.PC.ReturnJournal
