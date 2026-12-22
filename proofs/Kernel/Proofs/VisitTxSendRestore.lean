import Kernel.Proofs.VisitTxSendJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NetRun.TxComplete (Epi saved)
open Direct.SlotModel.NetRun.Send (Exit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l : Nat} {u v : View}

theorem FailedCut.restore (cut : FailedCut w e sig b j a k c)
    (ep : Epi u v) (mt : Matches v (view d)) (rax : u.regs[3] = 0xfffffffffffffffb)
    (slots : Frame (Window 0x123fee8 48) c.cpu.external d.cpu.external) :
    Exit (view a) 0xfffffffffffffffb (view d) := by
  obtain ⟨_,_,_,_,z,last,failed,_⟩ := cut.failed
  have fr : Frame (Window 0x123fee8 48) (saved z) u.ram := by
    rw [← ep.ram]
    intro q hp
    have inp : Direct.Inputs q := Workspace.input (.inr (.inl (by unfold Window at hp; omega)))
    have away : ¬ Window 0x123fec8 24 q := by unfold Window at hp ⊢; omega
    exact (mt.mem q inp).symm.trans ((slots q hp).trans (failed.frame q ⟨inp,away⟩))
  have area : Inside (Window 0x123fee8 48) 0x123fee8 48 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine matchedExit ?_ mt
  refine ⟨ep.pc,ep.sp,ep.bx.trans ?_,ep.bp.trans ?_,ep.r15.trans ?_,ep.ax.trans rax⟩
  · exact (fr.load (n := 64) (area.sub 0 8 (by decide))).trans last.saved.1
  · exact (fr.load (n := 64) (area.sub 40 8 (by decide))).trans last.saved.2.1
  · exact (fr.load (n := 64) (area.sub 32 8 (by decide))).trans last.saved.2.2

theorem FailedCut.returned (cut : FailedCut w e sig b j a k c)
    (live : LiveCall w e sig b j l d) (dev : Assembly.Device w e sig b l d)
    (reg : RunService.Registration e sig b l d) (down : Tx.nicOffline FsRun.lm d)
    (ready : Ready w e d) (state : KernelState d) (kp : Kept a d) (dk : DataKept a d)
    (answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) l d)
    (frame : Frame ReplyBytes a.cpu.external d.cpu.external)
    (ep : Epi u v) (mt : Matches v (view d)) (rax : u.regs[3] = 0xfffffffffffffffb)
    (slots : Frame (Window 0x123fee8 48) c.cpu.external d.cpu.external) :
    Returned w e sig b j a l d :=
  ⟨⟨live,dev,reg,fun up => (up down).elim,answer⟩,ready,state,kp,dk,frame,
    ⟨_,cut.restore ep mt rax slots,by decide⟩,fun _ => down⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
