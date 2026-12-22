import Kernel.Proofs.ProcessFileRegularReply
import Kernel.Proofs.ProcessFilesClose

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRecovery.SysClose (CloseRun closedRam)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen Leaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem closeRow {P : Ram → Prop} (frame : ReplyFrame P) (schedule : AfterAnswer P)
    (close : AtResult P CloseAt) : CallRow P (fun nr => nr = 5) := by
  intro w e sig b j i n ip l ent call nr cov next old
  have user := next.user
  obtain ⟨t,le,app,atT⟩ := closeResult ent call nr next.order (.inl user)
  have result := close ent call atT old
  obtain ⟨k,a,pre,src,m,h,x,y,hist,avoid,fresh,hd,mt,sel,kp,dk,rd,kc,kp2,dk2,
    v,ex,reply,vm⟩ := atT
  have plan := Registry.PC.Avoid.followOther (i := t) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env) rd kc reply vm
  obtain ⟨u,d,span,bound,_,elapsed,rd',kc',kp',dk',_,z,⟨sch,tables,ram⟩,zm⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl (cov.mono le) (fun s => s.1.1.kernel.priv.1) le user
  have tail := span.map
    (Q := Registry.PC.Avoid.Step (ReleaseP (UsedAt (closedRam x i))) w e sig)
    fun _ _ _ _ _ s => Leaf.original s
  have run : CloseRun w e sig b j i ip k a u d :=
    ⟨src,m,h,x,y,hist,avoid.trans tail,fresh,hd,mt,sel,kp,dk,rd',kc',kp2.trans kp',
      dk2.trans dk',z,v,sch,tables,ex,ram,zm⟩
  have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a u d :=
    (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
      ((avoid.trans tail).map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s fun _ hp => .inl hp)
  have order := app.order
  obtain ⟨r,post⟩ := run.post call ent.src pre body (by omega) (BitVec.eq_of_toNat_eq nr)
  exact answered frame schedule ent call cov next (by omega) bound post
    (run.resources call ent.src pre body post.tables) result vm zm ram

end Kernel.Proofs.Direct.ProcessFiles.Regular
