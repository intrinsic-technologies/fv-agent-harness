import Kernel.Proofs.VisitTxSendCleanBase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant)
open Direct.SlotModel.SysTransition
open Direct.Schedule (cell procTF OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l : Nat} {ip p : Addr} {m r : Ram} {u : View}

theorem replyDetailed (out : Returned w e sig b j a k c)
    (handler : KernelHandler w e sig) (dispatch : Dispatch w e sig b j ip i a)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) i a k c) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) 14 k c
      (fun l d => Span e sig DmaRun.KernelData k c l d ∧
        (Tx.nicOffline FsRun.lm c → Tx.nicOffline FsRun.lm d) ∧ Answered w e sig b j l d ∧
        ScheduledAnswer w e (traceWith e sig b) j 0 (view c).regs[0] d ∧
        Span e sig (RxLeaf w e sig) k c l d) := by
  obtain ⟨_,z,atD,_,_,_,_,data,_,y,x,fresh,hd,perm,mt⟩ := dispatch.route
  have saved : TxKept (view z) x.ram := by
    rw [hd.mem,SysTransition.pushed,fresh.spAt]
    exact TxKept.store ⟨fresh.words,fresh.ret,perm.2.2.1⟩ _ _ (by decide) (by decide)
  have last := replySaved saved ((mt.mem.mono fun _ hp => hp.1).trans out.frame)
  obtain ⟨v,ret,nonblock⟩ := out.exit
  have rep := ret.reply (by rw [mt.regs]; exact (hd.keep 3 (by decide) (by decide)).trans fresh.bx)
    (by rw [mt.regs]; exact (hd.keep 15 (by decide) (by decide)).trans fresh.stride)
  have val : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock := by rw [ret.value]; exact nonblock
  have cert := Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.SysTransition.Reply.nonblocking
    rep last.ret.read last.state val
  have plan := out.cur.follow handler out.ready out.kernel cert (by
    rintro t ⟨_,ram⟩
    rw [ram]
    apply rxAfterRax
    intro q hp
    unfold IndexBytes RunService.CounterBytes Direct.EgressRun.TxIndices Window at hp
    unfold OutsideTF Window
    rw [tf0]
    omega)
  refine plan.weaken ?_
  rintro l d ⟨cur,leaf,down,rd,kd,kp,dk,t,⟨sched,ram⟩,mf⟩
  have sel := rxReplySelected (out.selected dispatch path) leaf rd kd kp dk ram mf
  have keep : Frame Keep (traceWith e sig b j).cpu.external d.cpu.external := by
    refine Frame.trans (m' := t.ram) ?_ (mf.mem.mono fun _ hp => hp.1)
    rw [ram]
    exact ((dispatch.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩).trans
      (out.frame.mono fun _ hp => keepReply hp)).trans (rxAfterRax _ _ fun _ hp => hp.2.1.1)
  have atF : AtSchedule (view d) :=
    ⟨mf.pc.trans sched.pc,by rw [mf.regs,sched.sp],by rw [mf.regs,sched.tf],
      (mf.mem.load retInside).trans sched.ret⟩
  have words : AnswerWords 0 (view z) (view c).regs[0] t.ram := by
    rw [ram]
    exact answer_write last.words _
  have scheduled : ScheduledAnswer w e (traceWith e sig b) j 0 (view c).regs[0] d := by
    refine ⟨sel,(data.trans (out.data.trans dk)).ordinary atD.data,atF,?_,
      keep.mono fun _ hp => keepGuards hp⟩
    intro q hq
    have word := (words.transfer mf.mem) q hq
    rw [show (view z).regs = (view (traceWith e sig b (j+1))).regs from atD.regs] at word
    exact word
  exact ⟨leafData out.cur.live.cut.boot.1 leaf,down,
    ⟨cur,keep,⟨_,scheduled⟩,fun off => down (out.down (dispatch.down off))⟩,scheduled,leaf⟩

theorem reply (out : Returned w e sig b j a k c)
    (handler : KernelHandler w e sig) (dispatch : Dispatch w e sig b j ip i a)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) i a k c) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) 14 k c
      (fun l d => Span e sig DmaRun.KernelData k c l d ∧
        (Tx.nicOffline FsRun.lm c → Tx.nicOffline FsRun.lm d) ∧ Answered w e sig b j l d) :=
  (replyDetailed out handler dispatch path).weaken fun h => ⟨h.1,h.2.1,h.2.2.1⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean
