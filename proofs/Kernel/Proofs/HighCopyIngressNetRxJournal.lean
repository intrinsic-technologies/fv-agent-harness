import Kernel.Proofs.NetRunPhase
import Kernel.Proofs.HighCopyIngressNetRxOffline
import Kernel.Proofs.NetRunIndex
import Kernel.Proofs.NicBarNetTxEarly

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.SlotModel.DwordCompare
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

variable {a ret : Addr} {x : View}

theorem rxPushAbove (area : Area a 80) (off : Nat) (fit : off + 8 ≤ 80) (v : Addr) :
    Avoids kept (Write.store (a + BitVec.ofNat 64 off) v).journal := by
  have lo := area.lo
  have hi := area.hi
  have eq := addr_sum a off (by omega)
  apply above <;> rw [eq] <;> omega

theorem Checked.SlotModel.DwordCompare.rxEnter (pc : x.pc = 0x2096f1)
    (sp : x.regs[4] = a+72) (area : Area a 80)
    (fetch : memLoad x.ram (a+72) 64 = ret) : Journal.Cert 8 x (RxPushed x a ret) := by
  have dec (b : Addr) : a+(b+8)-8 = a+b := by
    rw [← BitVec.add_assoc,BitVec.add_sub_cancel]
  have s72 : a+72#64-8#64 = a+64#64 := dec 64
  have s64 : a+64#64-8#64 = a+56#64 := dec 56
  have s56 : a+56#64-8#64 = a+48#64 := dec 48
  have s48 : a+48#64-8#64 = a+40#64 := dec 40
  have s40 : a+40#64-8#64 = a+32#64 := dec 32
  have s32 : a+32#64-8#64 = a+24#64 := dec 24
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ ip2096f1 rfl Mx.unchanged) with [sp,s72]
  · exact area.inside.sub 64 8 (by decide)
  · exact rxPushAbove area 64 (by decide) _
  slot_avoid_step (Mx.mark _ _ ip2096f2 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ ip2096f5 rfl Mx.unchanged) with [s64]
  · exact area.inside.sub 56 8 (by decide)
  · exact rxPushAbove area 56 (by decide) _
  slot_avoid_step (Mx.mark _ _ ip2096f7 rfl Mx.unchanged) with [s56]
  · exact area.inside.sub 48 8 (by decide)
  · exact rxPushAbove area 48 (by decide) _
  slot_avoid_step (Mx.mark _ _ ip2096f9 rfl Mx.unchanged) with [s48]
  · exact area.inside.sub 40 8 (by decide)
  · exact rxPushAbove area 40 (by decide) _
  slot_avoid_step (Mx.mark _ _ ip2096fb rfl Mx.unchanged) with [s40]
  · exact area.inside.sub 32 8 (by decide)
  · exact rxPushAbove area 32 (by decide) _
  slot_avoid_step (Mx.mark _ _ ip2096fd rfl Mx.unchanged) with [s32]
  · exact area.inside.sub 24 8 (by decide)
  · exact rxPushAbove area 24 (by decide) _
  slot_avoid_step (Mx.mark _ _ ip2096fe rfl Mx.unchanged) with
    [Direct.Form.subImm8,Direct.Form.sub_value,BitVec.add_sub_cancel]
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,rxSaved area fetch,rxFrame x area⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

registry_journal SlotModel.DwordCompare.rxBegin
registry_journal SlotModel.NetRun.Rx.toPoll
registry_journal SlotModel.NetRun.Rx.branch
registry_journal SlotModel.NetRun.Rx.toFields
registry_journal SlotModel.DwordCompare.rxExit

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall rxStack rxArea RxSaved RxReady)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (ToPoll index again)

variable {x u y z : View} {h : Nat}

theorem TxKept.rx (k : TxKept u x.ram) : TxKept u (rxStack x 0x123fed0) := by
  unfold DwordCompare.rxStack
  exact (((((k.store _ _ (by decide) (by decide)).store _ _ (by decide) (by decide)).store _ _
    (by decide) (by decide)).store _ _ (by decide) (by decide)).store _ _ (by decide)
    (by decide)).store _ _ (by decide) (by decide)

end Kernel.Proofs.Direct.SlotModel.NetRow
