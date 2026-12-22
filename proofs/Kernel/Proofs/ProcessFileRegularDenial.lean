import Kernel.Proofs.ProcessFileRegularDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem denied {P : Ram → Prop} (frame : ReplyFrame P) (schedule : AfterAnswer P) :
    DenialRow P := by
  intro w e sig b j i n ip l ent call num cap cov next old
  obtain ⟨t,le,app,atT⟩ := denialResult call num cap next.order (.inl next.user)
  obtain ⟨m,x,_,bound,len,path,q,cond,_⟩ :=
    KeyHandoff.before_user (atT.reply call.env).toPrefix rfl (cov.mono le)
      (fun s => s.1.1.1.request.kernel.priv.1) le next.user
  have hb := ent.here.boot
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb ent.src.user chk ent.src.registered path
  have order := app.order
  have post : RunGuardCold.AnswerPost w e sig b j i (traceWith e sig b t).cpu.GPR[0] 14 m x :=
    ⟨path,by omega,q,cond,
      ⟨roles,ch,files,bal,ends,tables,q.selected.memory,svc.finish (q.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path ent.src.user.system.fixed⟩,
      svc.registration,History.queuedPeer ent.src.peers q⟩
  exact schedule ent (RunGuardCold.refusedReady ent.here ent.src call (by decide) post)
    cov next (by omega) bound (frame (i := i) q.frame old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
