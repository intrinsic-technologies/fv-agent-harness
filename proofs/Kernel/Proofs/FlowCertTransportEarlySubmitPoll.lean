import Kernel.Proofs.FlowCertTransportEarlyReplyCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin NicAdmin.Submit
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc s dst a ret p : Addr} {h n i j k : Nat} {cmd : ByteArray}

theorem completeKept (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (low : ret.toNat < 2^30)
    (pc : x.cpu.RIP = 0x209e7d) (ans : DmaRun.Answer h x.nic.dev x.cpu.external) :
    Resume.Plan e sig (Kept (PollEdge w e sig)) i x
      (fun _ y => CallReturned w e s a dst ret h b y) := by
  have hh := pre.polling.small
  have plan := copyReplyKept (i := i) (sig := sig) he pre.ready ans pre.polling.ready pc pre.hs hh pre.bp
    pre.tag pre.ptr (pre.buf.inside pre.hs) pre.buf.1 pre.buf.2
  refine (pcHistory plan).plan.bind ?_
  rintro j y ⟨path,_,reply⟩
  have span := pollSpan (w := w) pre.polling.dma (path.map fun _ _ _ _ _ u => u.1)
  have ans' := (ans.through pre.polling.dma span pre.polling.ready).1
  have ready := (pre.polling.ready.through pre.polling.dma span).2
  have saved := pre.toPollSaved.next pre.hs pre.buf reply.ready reply.strings
    (reply.keep.mono (by simp)) (reply.frame.mono fun _ hp => ⟨hp.1,hp.2.2⟩)
  exact (finishPlanKept saved he pre.hs low reply.pc reply.si pre.buf reply.tag hh ans'
    ready reply.bytes).plan

theorem submitLoopKept (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (low : ret.toNat < 2^30) (pc : x.cpu.RIP = 0x209e50)
    (fuel : Nat) (bound : Probe.count x.cpu.GPR[14] < fuel) :
    Resume.Plan e sig (Kept (PollEdge w e sig)) i x
      (fun _ y => CallReturned w e s a dst ret h b y) := by
  induction fuel generalizing i x with
  | zero => omega
  | succ fuel ih =>
    refine (sampleKept (i := i) (sig := sig) pre he pc).plan.bind ?_
    rintro j z ⟨cur,route⟩
    rcases route with ⟨copy,ans⟩ | ⟨miss,left⟩
    · exact completeKept cur he low copy ans
    refine (retryKept (i := j) (sig := sig) cur he miss).bind ?_
    rintro k y ⟨post,next⟩
    rcases next with timeout | ⟨again,smaller⟩
    · exact (timeoutPlanKept (i := k) (sig := sig) post.toPollSaved he post.hs low timeout).plan.weaken
        fun out => out.1
    · rw [left] at smaller
      exact ih post again (by omega)

theorem pollKept (out : Signalled w e sig s a ret h cmd i b j x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (si : b.cpu.GPR[6] = dst)
    (buf : ReplyBuffer s dst) (count : b.cpu.GPR[1] = 0x17d78400)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) (p : DmaRun.Polling h x)
    (low : ret.toNat < 2^30) :
    Resume.Plan e sig (Kept (PollEdge w e sig)) j x
      (fun _ y => CallReturned w e s a dst ret h b y) := by
  refine (startPollKept out he hs si buf count nz p).plan.bind ?_
  rintro k y ⟨pre,pc⟩
  exact submitLoopKept pre he low pc _ (Nat.lt_succ_self _)

end Kernel.Proofs.Direct.NetRun.Early
