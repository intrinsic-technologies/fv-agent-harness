import Kernel.Proofs.NicAdminSubmitRetry
import Kernel.Proofs.HighCopyAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {s a dst ret p : Addr} {i j k h : Nat} {cmd : ByteArray}

theorem PollAt.complete (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (low : ret.toNat < 2^30)
    (pc : x.cpu.RIP = 0x209e7d) (ans : DmaRun.Answer h x.nic.dev x.cpu.external) :
    Resume.Plan e sig (PC.protect (PollEdge w e sig)) i x
      (fun _ y => CallReturned w e s a dst ret h b y) := by
  have hh := pre.polling.small
  have plan := copyReply (i := i) (sig := sig) he pre.ready ans pre.polling.ready pc pre.hs hh pre.bp
    pre.tag pre.ptr (pre.buf.inside pre.hs) pre.buf.1 pre.buf.2
  refine plan.history.plan.bind ?_
  rintro j y ⟨path,_,reply⟩
  have span := pollSpan (w := w) pre.polling.dma (path.map fun _ _ _ _ _ u => u.1)
  have ans' := (ans.through pre.polling.dma span pre.polling.ready).1
  have poll' := (pre.polling.ready.through pre.polling.dma span).2
  have saved := pre.toPollSaved.next pre.hs pre.buf reply.ready reply.strings
    (reply.keep.mono (by simp)) (reply.frame.mono fun _ hp => ⟨hp.1,hp.2.2⟩)
  exact (saved.finishPlan he pre.hs low reply.pc reply.si pre.buf reply.tag hh ans' poll' reply.bytes).plan

theorem PollAt.loop (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (low : ret.toNat < 2^30) (pc : x.cpu.RIP = 0x209e50)
    (fuel : Nat) (bound : Probe.count x.cpu.GPR[14] < fuel) :
    Resume.Plan e sig (PC.protect (PollEdge w e sig)) i x
      (fun _ y => CallReturned w e s a dst ret h b y) := by
  induction fuel generalizing i x with
  | zero => omega
  | succ fuel ih =>
    refine (pre.sample (i := i) (sig := sig) he pc).plan.bind ?_
    rintro j z ⟨cur,route⟩
    rcases route with ⟨copy,ans⟩ | ⟨miss,left⟩
    · exact cur.complete he low copy ans
    refine (cur.retry (i := j) (sig := sig) he miss).bind ?_
    rintro k y ⟨post,next⟩
    rcases next with timeout | ⟨again,smaller⟩
    · exact (post.toPollSaved.timeoutPlan (i := k) (sig := sig) he post.hs low timeout).plan.weaken
        fun out => out.1
    · rw [left] at smaller
      exact ih post again (by omega)

theorem Signalled.poll (out : Signalled w e sig s a ret h cmd i b j x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (si : b.cpu.GPR[6] = dst)
    (buf : ReplyBuffer s dst) (count : b.cpu.GPR[1] = 0x17d78400)
    (nz : NanoTime.mhz x.cpu.external ≠ 0) (p : DmaRun.Polling h x)
    (low : ret.toNat < 2^30) :
    Resume.Plan e sig (PC.protect (PollEdge w e sig)) j x
      (fun _ y => CallReturned w e s a dst ret h b y) := by
  refine (out.startPoll he hs si buf count nz p).plan.bind ?_
  rintro k y ⟨pre,pc⟩
  exact pre.loop he low pc _ (Nat.lt_succ_self _)

end Kernel.Proofs.Direct.NicAdmin.Submit
