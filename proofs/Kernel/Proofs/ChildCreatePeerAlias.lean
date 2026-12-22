import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ColdGuardSlotFcntlAlias
import Kernel.Proofs.ColdGuardSlotFcntlChannels
import Kernel.Proofs.ColdGuardSlotFcntlPlan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open SlotModel.FsRun.Fcntl (Alias)
open FsRun (TableBytes Balanced number)

variable {x y : PlatformState} {a b : View} {p i q : Fin 16} {f g : Fin 32} {wr : Bool}

private theorem aliasCell (sched : SlotModel.FsRun.Fcntl.Scheduled a p 0x200cae b)
    (copy : Alias a.ram b.ram i f g) :
    Cell b.ram i f q wr ↔ Cell a.ram i g q wr := by
  have n : number b.ram i f = number a.ram i g := congrArg UInt16.toNat copy.number
  unfold Cell
  apply exists_congr
  intro o
  have tag := congrArg UInt32.toNat (sched.toUpdates.readField o 4 (by decide) (by decide))
  have obj := congrArg UInt32.toNat (sched.toUpdates.readField o 8 (by decide) (by decide))
  exact ⟨fun h => ⟨n.symm.trans h.1,tag.symm.trans h.2.1,obj.symm.trans h.2.2⟩,
    fun h => ⟨n.trans h.1,tag.trans h.2.1,obj.trans h.2.2⟩⟩

theorem Exclusive.fcntlApplied (old : Exclusive x q) (other : p ≠ 1)
    (before : Balanced x.cpu.external) (after : Balanced y.cpu.external)
    (pre : Frame TableBytes x.cpu.external a.ram)
    (sched : SlotModel.FsRun.Fcntl.Scheduled a p 0x200cae b) (last : Frame TableBytes b.ram y.cpu.external) :
    Exclusive y q := by
  have header := (TableBytes.header last q).trans
    ((sched.toUpdates.pipe q).trans (TableBytes.header pre q))
  have worker (fd : Nat) (write : Bool) (h : Binding x 1 fd q write) :
      Binding y 1 fd q write := by
    obtain ⟨d,rfl,cell⟩ := h.cell
    have copy := sched.toUpdates.other 1 d (fun _ _ => .inl (Ne.symm other))
    exact Cell.binding (f := d) after ((table_cell last).mpr
      ((aliasCell sched copy).mpr ((table_cell pre).mpr cell)))
  refine ⟨?_,?_,?_,worker 2 false old.reader,worker 3 true old.writer,?_⟩
  · rw [field_used,header,← field_used]
    exact old.live
  · rw [field_head,header,← field_head]
    exact old.head
  · rw [field_count,header,← field_count]
    exact old.count
  intro v fd write held
  obtain ⟨d,rfl,cell⟩ := held.cell
  have atEntry := (table_cell last).mp cell
  by_cases same : v = p
  · obtain ⟨src,copy⟩ := sched.toUpdates.aliasOf v d
    have prior := Cell.binding (x := x) (f := src) before
      ((table_cell pre).mp ((aliasCell sched copy).mp atEntry))
    exact (other (same.symm.trans (old.only v src.val write prior).1)).elim
  have copy := sched.toUpdates.other v d (fun _ _ => .inl same)
  exact old.only v d.val write (Cell.binding (f := d) before
    ((table_cell pre).mp ((aliasCell sched copy).mp atEntry)))

end Kernel.Proofs.Direct.ChildCreate
