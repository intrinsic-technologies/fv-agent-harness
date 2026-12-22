import Kernel.Proofs.VisitTxSendEpilogue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (VisitInvariant PhysicalPlan)
open Direct.SlotModel.NetRun.Send (Exit Untouched)
open Direct.SlotModel.NetRun.TxComplete (TxP Failed)
open Direct.SlotModel.NetRun.TxComplete.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d z root first : PlatformState} {i j k l t p h : Nat} {q : Addr}
  {f : ByteArray} {x : View}

def ReplyBytes (q : Addr) : Prop :=
  Direct.Inputs q ∧ (q.toNat < 0x629300 ∨ BootPT.area q ∨ Window 0x62a9c0 22 q ∨
    Window 0x123ff20 64 q)

omit [Kernel.Proofs.NetworkConfig] in
theorem ReplyBytes.copy (hq : ReplyBytes q) : CopyKeep q := by
  refine ⟨hq.1,?_⟩
  unfold ReplyBytes BootPT.area Window at hq
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ReplyBytes.budget (hq : ReplyBytes q) : Budget.Keep q := by
  refine ⟨hq.copy,?_⟩
  unfold ReplyBytes BootPT.area Window at hq
  unfold Direct.NetRun.BudgetBytes Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ReplyBytes.bell (hq : ReplyBytes q) : Untouched q := by
  refine ⟨hq.1,?_⟩
  unfold ReplyBytes BootPT.area Window at hq
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ReplyBytes.poll (hq : ReplyBytes q) : TxP q := by
  refine .inr ⟨hq.1,?_,?_⟩ <;> unfold ReplyBytes BootPT.area Window at hq <;> unfold Window <;> omega

structure Finished (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j p h : Nat) (a : PlatformState) (f : ByteArray)
    (k : Nat) (c : PlatformState) : Prop where
  kept : Kept a c
  data : DataKept a c
  answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) k c
  frame : Frame ReplyBytes a.cpu.external c.cpu.external
  outcome :
    (HighCert.Ready w e c ∧ KernelState c ∧ Exit (view a) (view a).regs[2] (view c) ∧
      Idle w e sig b j (p+1) h k c) ∨
    ∃ m u, LastCall (view a) u ∧ Failed w e u c ∧ Flying w e sig b j m p h f k c

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
