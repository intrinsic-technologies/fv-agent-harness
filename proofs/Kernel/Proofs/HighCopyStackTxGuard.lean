import Kernel.Proofs.HighCopyStackTxEntry
import Kernel.Proofs.HighCopyStackSend
import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.HighCopyStackBuffers

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Direct.HighCopy (Staged)
open Kernel.Proofs.Direct.UserCopy.Bulk (Buffers)
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits ToCopy CopyResult FilterEntry Exit copyStack)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {x y z t : View} {p : Addr} {v : UInt8}

theorem startTables (start : ToCopy x y) :
    Frame (c6iMetalLayout.slotTables 0).contains x.ram y.ram := by
  refine start.frame.mono ?_
  intro q h
  have := UserState.slot_tables h
  unfold Window
  omega

theorem startSlot (start : ToCopy x y) :
    Frame (c6iMetalLayout.slotRange 0).contains x.ram y.ram := by
  refine start.frame.mono ?_
  intro q h
  have := UserState.slot_high h
  unfold Window
  omega

theorem startBacked (start : ToCopy x y) (back : UserRun.SlotBacked x.ram 0) :
    UserRun.SlotBacked y.ram 0 := by
  intro q h
  rw [startSlot start _ h]
  exact back _ h

theorem startDma (start : ToCopy x y) (dma : FlowCert.DmaBacked x.ram) :
    FlowCert.DmaBacked y.ram := by
  intro q h
  rw [start.frame q (by have := h.bounds; unfold Window; omega)]
  exact dma _ h

theorem startLog (start : ToCopy x y) (tree : UserState.Tree x.ram 0)
    (log : SendLog x y p v) : SendLog x x p v := by
  obtain ⟨i,hi,eq,wr,q,access,byte⟩ := log
  refine ⟨i,hi,eq,wr,q,?_,(startSlot start q (userByteAddress_in_slot access)).symm.trans byte⟩
  have walk : walkUserVa y.ram (c6iMetalLayout.slotPml4 0) (x.regs[6].toNat+i) =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 0) (x.regs[6].toNat+i) :=
    tree.holds.walk_frame (startTables start) _ _ _ _
  unfold userByteAddress at access ⊢
  rw [walk] at access
  exact access

theorem startBuffers (start : ToCopy x y) (fit : Fits x.regs[2])
    (tree : UserState.Tree x.ram 0) (back : UserRun.SlotBacked x.ram 0)
    (dma : FlowCert.DmaBacked x.ram) :
    Buffers SlotModel.HighCert.Writable (SendWindow x) false 0 y.regs[6] 0x1620000
      x.regs[2] copyStack y.ram := by
  rw [start.dest]
  exact Buffers.transmit (startDma start dma) (tree.frame start.request.frame)
    (startBacked start back) start.request.lo start.request.hi (by decide) (sendBound fit)

inductive TxOutcome (x : View) (t : View) : Prop where
  | failed {y z : View} : ToCopy x y → CopyResult x y z → z.regs[0] ≠ 0 →
      Exit x 0xfffffffffffffff2 t → t.ram = z.ram → TxOutcome x t
  | copied {y z : View} : ToCopy x y → CopyResult x y z → z.regs[0] = 0 →
      FilterEntry x z t → Staged x.ram t.ram 0 x.regs[6] 0x1620000 x.regs[2].toNat → TxOutcome x t

noncomputable def branchCost (x : View) : Nat :=
  if Direct.UserCopy.Access.result x.ram false 0 x.regs[6] x.regs[2] = 0 then 7 else 8

theorem txBranch (start : ToCopy x y) (post : CopyResult x y z)
    (tree : UserState.Tree x.ram 0) (back : UserRun.SlotBacked x.ram 0) :
    Cert (branchCost x) z (TxOutcome x) := by
  have status := post.result.trans
    (Direct.UserCopy.Access.result_frame start.request.frame false x.regs[6] x.regs[2])
  unfold branchCost
  rw [← status]
  by_cases ok : z.regs[0] = 0
  · rw [ite_eq_left ok]
    apply (NetRun.Send.copied start post ok).weaken
    intro t f
    refine .copied start post ok f ?_
    rw [f.ram]
    apply Staged.source _ tree.holds (startTables start) (startSlot start)
    exact Staged.from_user (startBacked start back) (post.bytes ok)
  · rw [ite_eq_right ok]
    exact (NetRun.Send.failedCopy start post ok).weaken
      fun _ e => .failed start post ok e.1 e.2

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
