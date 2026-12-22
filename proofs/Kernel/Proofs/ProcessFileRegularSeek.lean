import Kernel.Proofs.ProcessFileRegularReply
import Kernel.Proofs.ProcessFilesSeekEffectTablesSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (SeekRun replyCost)
open SlotModel.FsRecovery.Close (ReleaseP ReleaseAll)
open NetRun.DenialVisit (Widen Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem seekRow {P : Ram → Prop} (frame : ReplyFrame P) (schedule : AfterAnswer P)
    (seek : AtResult P SeekAt) : CallRow P (fun nr => nr = 6) := by
  intro w e sig b j i n ip l ent call nr cov next old
  have user := next.user
  obtain ⟨t,le,app,atT⟩ := seekResult ent call nr next.order (.inl user)
  have tables := seek ent call atT old
  obtain ⟨k,a,pre,src,m,h,x,hist,avoid,start,mt,rx,sel,kp,dk,rd,kc,kp2,dk2,v,ex,vm⟩ := atT
  have reply := SlotModel.SysSeek.Replay.seekReply start ex
  have plan := Registry.PC.Avoid.followOther (i := t) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env) rd kc reply vm
  obtain ⟨u,d,span,bound,_,elapsed,rd',kc',kp',dk',_,z,⟨sch,ram⟩,zm⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl (cov.mono le)
      (fun s => s.1.1.kernel.priv.1) le user
  have tail := span.map
    (Q := Registry.PC.Avoid.Step ReleaseAll w e sig)
    fun _ _ _ _ _ s => Leaf.original s
  have run : SeekRun w e sig b j i ip k a u d :=
    ⟨src,m,h,x,hist,avoid.trans tail,start,mt,rx,sel,kp,dk,rd',kc',kp2.trans kp',
      dk2.trans dk',(ex.stored start sch (by rw [← ex.ax]; exact ram)).transfer zm⟩
  have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a u d :=
    (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
      ((avoid.trans tail).map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s fun _ hp => .inl hp)
  have order := app.order
  have pos : 0 < replyCost v.regs[0] := by unfold replyCost; split <;> decide
  obtain ⟨r,post⟩ := run.post call ent.src pre body (by omega)
  exact answered frame schedule ent call cov next (by omega) bound post
    (run.resources call ent.src pre body post.tables) tables vm zm ram

theorem seekHandler (schedule : AfterAnswer Tables) (seek : SeekTables) :
    Handler (fun nr => nr = 6) := by
  apply seekRow Tables.replyFrame schedule
  intro w e sig b j i n ip t c _ _ atT old
  exact seek atT old

end Kernel.Proofs.Direct.ProcessFiles.Regular
