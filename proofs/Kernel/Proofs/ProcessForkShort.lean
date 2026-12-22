import Kernel.Proofs.ProcessForkOrigin
import Kernel.Proofs.ProcessForkReply
import Kernel.Proofs.AssemblySliceRefusedQuiet
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (lm field RoleBytes role_eq live_before)
open SlotModel.SysTransition (IssuedCall AnswerWords)
open SlotModel.ProcessRun.Family (ForkRunL)
open NetRun.DenialVisit
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {p : Fin 16} {j n t l m : Nat} {ip r : Addr}

theorem forkService (ent : PhysicalEntry LiveQueueVisits w e sig b j p) :
    PhysicalEntry ServiceVisits w e sig b j p :=
  ⟨ent.start,ent.src,ent.tr,ent.log,ent.here,ent.before,ent.balance,ent.calibrated,ent.pid,
    ⟨ent.prior.1,ent.prior.2.1⟩,⟨ent.current.1,ent.current.2.1⟩⟩

theorem forkQueueStart (ent : PhysicalEntry LiveQueueVisits w e sig b j p) :
    QueueCut e sig b j (traceWith e sig b j) :=
  (ent.prior.2.2 (.inl ent.src.user.cpu.ready.slot.user.cpl)).1

theorem shrinkingReply {s : TraceStates}
    (frames : ∀ d, t ≤ d → d < m → Frame RoleBytes (s d).cpu.external (s (d+1)).cpu.external) :
    ∀ u, t < u → u ≤ m → Shrinking s u := by
  rintro u lo hi d rfl q live
  exact live_before (role_eq (frames d (by omega) hi) q (by decide) (by decide)) live

theorem ForkCut.receipt
    (cut : ForkCut w e sig b j p (traceWith e sig b t).cpu.GPR[0] m x)
    (visit : ForkVisitAt w e sig b j p ip t (traceWith e sig b t))
    (entry : PhysicalEntry VisitInvariant w e sig b j p)
    (app : Applied (traceWith e sig b) j t) (lt : t < m) (bound : m ≤ l)
    (reply : ∀ u, t < u → u ≤ m → Shrinking (traceWith e sig b) u)
    (reads : Frame (UserState.Reads p) (traceWith e sig b t).cpu.external x.cpu.external)
    (words : AnswerWords p (view (traceWith e sig b (j+1))) (traceWith e sig b t).cpu.GPR[0]
      x.cpu.external)
    (peers : ForkPeers p (traceWith e sig b j) x)
    (child : 0 < (traceWith e sig b t).cpu.GPR[0].toInt → ForkChild (traceWith e sig b) j t m p ip x) :
    ForkReceipt w e sig b p ip j l :=
  ⟨t,m,x,lt,bound,app,reads,words,cut.ready,peers,child,cut.publication visit entry app lt reply⟩

theorem forkRefusalReceipt (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip) (nr : regRax (traceWith e sig b j).cpu = 22)
    (app : Applied (traceWith e sig b) j t) (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (pre : Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1)) t (traceWith e sig b t))
    (out : ForkRefusedAt w e sig b j p ip r t (traceWith e sig b t))
    (err : r = 0xffffffffffffffff ∨ r = 0xfffffffffffffff5) :
    ForkReceipt w e sig b p ip j l := by
  have visit : ForkVisitAt w e sig b j p ip t (traceWith e sig b t) := by
    refine .inl ⟨pre,?_⟩
    rcases err with rfl | rfl
    · exact .inl out
    · exact .inr (.inl out)
  have cov := (pre.traced rfl call.covered).1
  obtain ⟨m,y,tail,bound,len,pids,q,cond,reads⟩ :=
    KeyHandoff.before_user (out.reply err call.env).toPrefix rfl cov
      (fun s => s.1.1.1.request.kernel.priv.1) le user
  have all := pre.trans (tail.map (Q := ForkRunL w e sig b p) fun _ _ _ _ _ hit =>
    .inl (.inl (.inr hit)))
  have entry := forkService ent
  have base := entry.backedVisit.forgetBacking
  obtain ⟨physical,rolesAt⟩ := forkPrefixPhysical base all
  have hb := ent.here.boot
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb ent.src.user chk ent.src.registered pids
  have peers := SlotModel.SysTransition.History.queuedPeer ent.src.peers q
  have order := app.order
  have post : RunGuardCold.AnswerPost w e sig b j p (traceWith e sig b t).cpu.GPR[0] 14 m y :=
    ⟨pids,by omega,q,cond,
      ⟨roles,ch,files,bal,ends,tables,q.selected.memory,svc.finish (q.counters call),
       ProcessDescriptors.Fixed.pidRegistry call pids ent.src.user.system.fixed⟩,
      svc.registration,peers⟩
  have ready := RunGuardCold.refusedReady ent.here ent.src call (by decide) post
  have priv := ready.selected.ready.core.priv
  have fr := q.frame
  have queue : QueueCut e sig b m y :=
    queueOf (forkQueueStart ent) entry
      (all.map fun _ _ _ _ edge s => (ForkRunL.checked call.env hb.1 edge s).2)
      (fr.mono fun _ hp => queued_driver hp) (fr.mono fun _ hp => queued_indices hp)
  have reply := shrinkingReply (s := traceWith e sig b) (t := t) (m := m)
    fun d low high => rolesAt d (by omega) high
  have cut : ForkCut w e sig b j p (traceWith e sig b t).cpu.GPR[0] m y := by
    refine ⟨base.cut physical,ready,VisitRefusal.transferQueued ent.src q peers ready.runnable
      (fun raw => ?_) (base.cut physical).actual priv,queuedLocal entry physical q priv,queue,
      reply m (by omega) (Nat.le_refl _)⟩
    rw [nr] at raw; exact absurd raw (by decide)
  apply cut.receipt visit base app (by omega) bound reply reads q.answer.words
    (forkQueuedPeers ent call pids q)
  intro pos
  rw [out.result.2.2] at pos
  rcases err with rfl | rfl <;> exact absurd pos (by decide)

end Kernel.Proofs.Direct.ProcessFiles
