import Kernel.Proofs.ProcessFilesRefusal
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.AssemblySliceRefusedQuiet
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (UserResources)
open RunGuardCold (AnswerReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i : Fin 16} {j t l : Nat} {ip : Addr}

theorem replyReads (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (reply : Span e sig (Driver.Framed.Step w e sig) t c l d) (i : Fin 16) :
    Frame (UserState.Reads i) c.cpu.external d.cpu.external := by
  have steps := (Driver.Framed.Step.path reply).map
    (Q := RequestStep w e sig) fun _ _ _ _ _ h => h.request
  exact SlotModel.ProcessRun.fork_low_reads he hw (RequestStep.path steps)
    (RequestStep.tables steps) i

theorem DeniedAt.reply (denial : DeniedAt w e sig b j i ip t c)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Driver.Framed.Step w e sig) 14 t c (fun l d =>
      t + 14 ≤ l ∧ Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
      Queued w e (traceWith e sig b) j i c.cpu.GPR[0] d ∧ UserRun.Conditions w sig l d ∧
      Frame (UserState.Reads i) c.cpu.external d.cpu.external) := by
  have value := denial.result.2.2
  obtain ⟨k,a,pre,src,body,selected,_,data,z,⟨y,f,rej⟩,mt⟩ := denial
  have cert := SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.Rejected.answer
    rej f src.origin (by decide)
  apply (Driver.Framed.follow (sig := sig) (k := t) he selected cert mt).history.weaken
  rintro l d ⟨reply,len,sel,_,after,v,q,actual⟩
  have path := Driver.Framed.Step.path (body.trans reply)
  have post := q.atSchedule src.origin actual
  have ans : ScheduledAnswer w e (traceWith e sig b) j i 0xfffffffffffffff3 d := by
    refine ⟨sel,(data.trans after).ordinary src.data,post.toAtSchedule,?_,post.guards⟩
    intro index hi
    have word := post.words index hi
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
    exact word
  have fr : CallFrame i a.cpu.external d.cpu.external :=
    fun p hp => (actual.mem p hp.2).trans (q.frame p hp.1)
  have dispatch := src.prefixOf (History.Step.path path)
  rw [value]
  exact ⟨len,pre.trans (path.map fun _ _ _ _ _ s => .inr s),
    ⟨ans,fun p hp => fr.fromInputs src.frame p ⟨hp.2,hp.1⟩,
      (ans.state i).trans src.origin.runnable,dispatch.current⟩,
    History.Step.conditions path src.conditions sel.ready sel.kernel,
    replyReads he selected.ready.world reply i⟩

variable {n : Nat}

def FileAnswer (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ t m, ∃ x : PlatformState, t < m ∧ m ≤ l ∧ ProcessView.Files.Applied s j t ∧
    Frame (UserState.Reads i) (s t).cpu.external x.cpu.external ∧
    ScheduledAnswer w e s j i (s t).cpu.GPR[0] x ∧
    AnswerReady w e sig b (UserResources w) i (s t).cpu.GPR[0] m x

theorem denialReady (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (num : CheckedNumber (regRax (traceWith e sig b j).cpu).toNat)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    FileAnswer w e sig b i j l := by
  obtain ⟨t,le,app,atT⟩ := denialResult call num cap lt (.inl user)
  have cov : CoveredPrefix e sig b t := by
    obtain ⟨_,_,pre,_,body,_⟩ := atT
    have path := pre.trans ((Driver.Framed.Step.path body).map fun _ _ _ _ _ h => .inr h)
    exact (path.traced rfl call.covered).1
  obtain ⟨m,x,_,bound,len,path,q,cond,frame⟩ :=
    KeyHandoff.before_user (atT.reply call.env).toPrefix rfl cov
      (fun s => s.1.1.1.request.kernel.priv.1) le user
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
  exact ⟨t,m,x,by omega,bound,app,frame,q.toScheduledAnswer,
    RunGuardCold.refusedReady ent.here ent.src call (by decide) post⟩

end Kernel.Proofs.Direct.ProcessFiles
