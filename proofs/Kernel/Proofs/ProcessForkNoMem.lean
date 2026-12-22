import Kernel.Proofs.ProcessForkShort
import Kernel.Proofs.ProcessForkRefusedCopy
import Kernel.Proofs.ProcessForkResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall ForkNM)
open SlotModel.ProcessRun (copyRam ForkLive)
open SlotModel.ProcessRun.Family (ForkRunL ForkPoint ForkReply CopyTameTick forkResponse
  copyCapability forker_ne_zero copyIssueReads refusedCopyReady)
open NetRun.DenialVisit
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f d : PlatformState} {p c : Fin 16} {j n h k t l : Nat} {ip : Addr} {z : View}

theorem forkPeerReads (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip)
    (src : ForkCopyFrom w e sig b j p ip h x c k f)
    (live : ForkLive w (view x).regs p c (view f) (view d))
    {i : Fin 16} (alive : Transport.live lm (traceWith e sig b j) i) :
    i ≠ c ∧ Frame (UserState.Reads i) (traceWith e sig b j).cpu.external d.cpu.external := by
  have other : i ≠ c := by
    rintro rfl
    have free : field f i lm.procStateOff = 0 := UInt32.toBitVec_inj.mp
      ((field_load f i (off := 688) (by decide)).symm.trans src.copy.pre.free)
    have same : field f i lm.procStateOff = field (traceWith e sig b j) i lm.procStateOff :=
      role_eq ((ForkNM.guards src.frame).mono fun _ hp => .inr hp) i (by decide) (by decide)
    exact free_not_live (same.symm.trans free) alive
  exact ⟨other,(copyIssueReads ent call src i).trans (live.peer ent.here.boot.1 other)⟩

theorem forkNoMemReceipt (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip) (nr : regRax (traceWith e sig b j).cpu = 22)
    (app : Applied (traceWith e sig b) j t) (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (path : Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1)) k f)
    (src : ForkCopyFrom w e sig b j p ip h x c k f) (lo : k < t)
    (mem : restricted w (traceWith e sig b t).cpu.external)
    (kept : SlotModel.Kept f (traceWith e sig b t)) (data : SlotModel.DataKept f (traceWith e sig b t))
    (point : ForkPoint w e z (traceWith e sig b t))
    (bad : ¬ Direct.UserImage.acceptable (copyRam f.cpu.external) p c)
    (span : Span e sig (CopyTameTick w e sig b p c) k f t (traceWith e sig b t))
    (post : ForkReply (view x).regs p c (view f) z) :
    ForkReceipt w e sig b p ip j l := by
  have visit : ForkVisitAt w e sig b j p ip t (traceWith e sig b t) :=
    .inr ⟨k,f,path,h,x,c,src,lo,mem,kept,data,z,point,.inr ⟨bad,span,post⟩⟩
  have ax : (traceWith e sig b t).cpu.GPR[0] = Direct.UserImage.noMem := by
    obtain ⟨v,eq,result⟩ := post
    rcases result.returned.2.2 with ⟨ok,_⟩ | ⟨_,value⟩
    · rw [eq] at ok
      exact (bad ok).elim
    exact (congrArg (·[0]) point.same.direct.regs).trans value
  obtain ⟨cv,actual,_⟩ := path.traced rfl call.covered
  have hw := ent.here.boot.1
  have cov := (span.traced actual cv).1
  obtain ⟨m,y,tail,tm,bound,_,sel,dma,_,dd,live,reads,_⟩ :=
    forkResponse call.env src (span.map fun _ _ _ _ _ hit => hit.chosen hw _)
      mem kept data point post rfl cov le user
  have dz : c ≠ 0 := by have := src.big; omega
  obtain ⟨_,_,_,enter,_⟩ := src.entry.1
  have pn := forker_ne_zero enter.origin.roles (.inl enter.origin.runnable) (copyCapability src)
  have cspan := span.trans tail
  have all := path.trans (cspan.map (Q := ForkRunL w e sig b p)
    fun _ _ _ _ _ hit => .inr (.inr ⟨c,dz,pn,hit⟩))
  have entry := forkService ent
  have base := entry.backedVisit.forgetBacking
  obtain ⟨physical,rolesAt⟩ := forkPrefixPhysical base all
  obtain ⟨ready,fr,words⟩ := refusedCopyReady ent call src cspan (by omega) sel dma dd live bad
  have priv := ready.selected.ready.core.priv
  have roles : Frame RoleBytes (traceWith e sig b j).cpu.external y.cpu.external :=
    (ForkNM.guards fr).mono fun _ hp => .inr hp
  have away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36 := by
    rw [nr]
    decide
  have order := app.order
  have reply := shrinkingReply (s := traceWith e sig b) (t := t) (m := m)
    fun u low high => rolesAt u (by omega) high
  have cut : ForkCut w e sig b j p (traceWith e sig b t).cpu.GPR[0] m y := by
    rw [ax]
    exact ⟨base.cut physical,ready,
      transferHeld ent.src away (base.cut physical).actual priv roles fun _ ne => ForkNM.held fr ne,
      entry.answerLocal physical priv ready.runnable roles (fun _ ne => ForkNM.held fr ne)
        (fun _ ne => fr.mono fun _ hp => nm_fds ne hp) (fr.mono fun _ hp => nm_driver hp)
        (fr.mono fun _ hp => nm_filter hp),
      queueOf (forkQueueStart ent) entry
        (all.map fun _ _ _ _ edge s => (ForkRunL.checked call.env hw edge s).2)
        (fr.mono fun _ hp => nm_driver hp) (fr.mono fun _ hp => nm_indices hp),
      reply m tm (Nat.le_refl _)⟩
  apply cut.receipt visit base app tm bound reply reads
  · rw [ax]
    exact words
  · exact fun i ne alive => ⟨peerSurvivor fr ne,(forkPeerReads ent call src live alive).2,
      role_eq roles i (by decide) (by decide)⟩
  · intro pos
    rw [ax] at pos
    exact absurd pos (by decide)

end Kernel.Proofs.Direct.ProcessFiles
