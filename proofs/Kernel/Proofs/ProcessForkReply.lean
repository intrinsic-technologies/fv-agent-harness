import Kernel.Proofs.ProcessForkReceipt
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.ProcessSwitch

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition
open SlotModel.FaultDispatch (SurvivorBytes)
open Kernel.Proofs.Direct.ProcessRun (field lm role_eq)
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF procTF_nat)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (UserResources)
open RunGuardCold (AnswerReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i : Fin 16} {j t l : Nat} {ip : Addr}

theorem peerSurvivor {a x : PlatformState} {p : Fin 16}
    (fr : Frame (ForkNM p) a.cpu.external x.cpu.external) (ne : i ≠ p) :
    Frame (SurvivorBytes i) a.cpu.external x.cpu.external := by
  refine fr.mono ?_
  intro q h
  have diff : i.val ≠ p.val := fun eq => ne (Fin.ext eq)
  have bounds := h.bounds
  unfold Window at bounds
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · apply scratch_off (by omega) (by omega)
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem pidReads (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (path : Span e sig (PidStep w e sig) t c l d) (i : Fin 16) :
    Frame (UserState.Reads i) c.cpu.external d.cpu.external := by
  apply path.fold (fun _ x => Frame (UserState.Reads i) c.cpu.external x.cpu.external) (.refl _)
  intro k x y o prev edge hit
  apply prev.trans
  rcases hit with debug | step
  · exact SlotModel.ProcessRun.debug_reads debug.1.1.1 i
  have request : Span e sig (RequestStep w e sig) k x (k+1) y :=
    .snoc (.zero _ _) edge step.request
  exact SlotModel.ProcessRun.fork_low_reads he hw (RequestStep.path request)
    (RequestStep.tables request) i

theorem forkReplyReads (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (reply : Span e sig (Driver.Framed.Step w e sig) t c l d) (i : Fin 16) :
    Frame (UserState.Reads i) c.cpu.external d.cpu.external := by
  have steps := (Driver.Framed.Step.path reply).map
    (Q := RequestStep w e sig) fun _ _ _ _ _ h => h.request
  exact SlotModel.ProcessRun.fork_low_reads he hw (RequestStep.path steps)
    (RequestStep.tables steps) i

theorem ForkRefusedAt.reply {r : Addr} (denial : ForkRefusedAt w e sig b j i ip r t c)
    (err : r = 0xffffffffffffffff ∨ r = 0xfffffffffffffff5)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Driver.Framed.Step w e sig) 14 t c (fun l d =>
      t + 14 ≤ l ∧ Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
      Queued w e (traceWith e sig b) j i c.cpu.GPR[0] d ∧ UserRun.Conditions w sig l d ∧
      Frame (UserState.Reads i) c.cpu.external d.cpu.external) := by
  have value := denial.result.2.2
  obtain ⟨k,a,pre,src,body,selected,_,data,z,⟨y,f,rej⟩,mt⟩ := denial
  have cert := SlotModel.ProcessRun.ForkFramed.Safe.Rejected.answer
    rej f src.origin (by rcases err with rfl | rfl <;> decide)
  apply (Driver.Framed.follow (sig := sig) (k := t) he selected cert mt).history.weaken
  rintro l d ⟨reply,len,sel,_,after,v,q,actual⟩
  have path := Driver.Framed.Step.path (body.trans reply)
  have post := q.atSchedule src.origin actual
  have ans : ScheduledAnswer w e (traceWith e sig b) j i r d := by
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
    forkReplyReads he selected.ready.world reply i⟩

theorem forkQueuedPeers {n : Nat} {r : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d)
    (q : Queued w e (traceWith e sig b) j i r d) :
    ForkPeers i (traceWith e sig b j) d := by
  have frame : Frame (ForkNM i) (traceWith e sig b j).cpu.external d.cpu.external :=
    q.frame.mono fun _ h => ⟨h.1,h.2.1⟩
  intro v ne _
  exact ⟨peerSurvivor frame ne,(ent.log.peerReads ne).trans
    (pidReads call.env ent.here.boot.1 path v),
    role_eq ((ForkNM.guards frame).mono fun _ hp => .inr hp) v (by decide) (by decide)⟩

end Kernel.Proofs.Direct.ProcessFiles
