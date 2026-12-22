import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchVm

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open ProcessSwitch (Approach approachAnswer byUser handlerEntry)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits PhysicalPlan VisitInvariant ordinaryCallPlan debugProtection)
open SlotModel.UserAlloc.Vm
open SlotModel.SysTransition (IssuedCall OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 720000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

private theorem memoryReply {K : Fin 16 → Addr → Prop}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (safe : ∀ a, FsRun.TableBytes a → K i a)
    (run : PhysicalPlan VisitInvariant w e sig b (MemEnd K w e sig b j i)
      (j+1) (traceWith e sig b (j+1))) :
    ∃ t d, j < t ∧ t ≤ l ∧ Approach w e sig b t d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      Frame FsRun.TableBytes (traceWith e sig b j).cpu.external d.cpu.external := by
  obtain ⟨_,_,plan⟩ := run
  obtain ⟨t,d,jt,tl,_,_,⟨_,ans⟩,_,_,_,roles,frame,_⟩ :=
    byUser plan (fun step => step.priv) rfl entry.here.covered lt user
  exact ⟨t,d,by omega,tl,approachAnswer ans,roles,frame FsRun.TableBytes safe⟩

private theorem vmReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (range : 18 ≤ (regRax (traceWith e sig b j).cpu).toNat ∧
      (regRax (traceWith e sig b j).cpu).toNat ≤ 20)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t d, j < t ∧ t ≤ l ∧ Approach w e sig b t d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      Frame FsRun.TableBytes (traceWith e sig b j).cpu.external d.cpu.external := by
  have ent := handlerEntry entry
  have brk := memoryReply (K := KB) entry lt user (fun _ h => tableB h)
  have unmap := memoryReply (K := KU) entry lt user (fun _ h => tableKept h)
  have three : (regRax (traceWith e sig b j).cpu).toNat = 18 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 19 ∨ (regRax (traceWith e sig b j).cpu).toNat = 20 := by
    omega
  rcases three with ok | ok | ok
  · exact brk (brkEnd ent call ok)
  · rcases mmapCover i (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
      obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
        fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
          (Phys.Framed.mmapRejectedAnswer ent.origin nr h)
      have pos : 0 < cost := by unfold mmapRejectCost at sz; omega
      have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot)
        plan fun s => .inl s
      obtain ⟨t,d,jt,tl,_,_,path,lo,k,a,out⟩ :=
        byUser phys (fun s => s.priv) rfl entry.here.covered lt user
      have p := entry.here
      have src := entry.src
      have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
      obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
        SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
      have post : RunGuardCold.AnswerPost w e sig b j i _ cost t d :=
        ⟨path,lo,out.queued,out.conditions,
          ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
            ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
          svc.registration,SlotModel.SysTransition.History.queuedPeer src.peers out.queued⟩
      have ready := RunGuardCold.refusedReady p src call pos post
      have outer : Frame (fun q => OutsideCall i q ∧ Inputs q) (traceWith e sig b j).cpu.external
          d.cpu.external := fun q hq => (out.frame q hq).trans (out.entry.frame q hq.2)
      exact ⟨t,d,by omega,tl,approachAnswer ready,out.queued.toScheduledAnswer.roles,
        outer.mono fun _ hp => ⟨hp.call i,hp.records.input⟩⟩
    · exact unmap (misalignedEnd ent call ⟨ok,h⟩)
    · exact unmap (outsideEnd ent call ⟨ok,h⟩)
    · exact unmap (tooLongEnd ent call ⟨ok,h⟩)
    · exact brk (smallEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeMisalignedEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeAboveEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeTooLongEnd ent call ⟨ok,h⟩)
    · exact brk (hugeAllocEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeShortEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeEmptyEnd ent call ⟨ok,h⟩)
    · exact brk (freeAllocEnd ent call ⟨ok,h⟩)
    · exact brk (pageAllocEnd ent call ⟨ok,h⟩)
  · exact unmap (munmapEnd ent call ok)

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.vmVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (range : 18 ≤ (traceWith e sig b d).cpu.GPR[0].toNat ∧
      (traceWith e sig b d).cpu.GPR[0].toNat ≤ 20)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  rw [pre] at run old range
  obtain ⟨_,x,lo,hi,step,roles,tables⟩ := vmReply ent issued range lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (old.tables tables)

end Kernel.Proofs.Direct.ChildCreate
