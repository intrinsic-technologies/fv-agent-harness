import Kernel.Proofs.SlotArchLocal
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.ProcessDescriptorsPid

namespace Kernel.Proofs.Direct.RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall OutsideCall)
open SlotModel.SysArch (Good Bad)
open Assembly.Slice (UserResources)
open Schedule (procTF_nat OutsideTF)
open EgressRun (TxIndices)
open NetRun.DenialVisit (PhysicalEntry PhysicalPlan VisitInvariant DebugProtection ServiceVisits
  Transfer transferHeld QueueRow QueueCut queued_driver queuedLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {j l n : Nat} {i : Fin 16} {ip : Addr} {K : Check}

theorem tx_outside {p : Addr} (hp : TxIndices p) : Inputs p ∧ OutsideCall i p := by
  have := i.isLt
  unfold TxIndices Window at hp
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem outer_tx {p : Addr} (hp : TxIndices p) : OuterKeep i p := by
  have q : Inputs p ∧ OutsideCall i p := tx_outside hp
  have := i.isLt
  unfold TxIndices Window at hp
  exact outer_away q (by omega) (by omega)

variable [Kernel.Proofs.NetworkConfig]

theorem queueAfter (qc : QueueCut e sig b j (traceWith e sig b j))
    (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (path : Span e sig K (j+1) (traceWith e sig b (j+1)) l y)
    (step : ∀ {l a c o}, K l a c o → RunService.QuietCpu e sig l a c o)
    (driver : Frame RunService.DriverWord (traceWith e sig b j).cpu.external y.cpu.external)
    (tx : Frame TxIndices (traceWith e sig b j).cpu.external y.cpu.external) :
    QueueCut e sig b l y := by
  apply (qc.entry entry).quiet entry.here.boot path step
  · intro p hp
    refine (driver p hp).trans (entry.log.frame p (.inl ?_)).symm
    have := hp.range
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    omega
  · intro p hp
    refine (tx p hp).trans (entry.log.frame p (.inl ?_)).symm
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold TxIndices Window at hp
    omega

theorem acceptedQueue (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (db : DebugProtection w e sig b) (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 21) (good : Good (traceWith e sig b) j)
    (qc : QueueCut e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b
      (fun l y => Assembly.Slice.AnswerStop w e sig b j i l y ∧ Transfer (traceWith e sig b) j l ∧
        ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (j+1) (traceWith e sig b (j+1)) := by
  have ent := entry.backedVisit.forgetBacking
  obtain ⟨cost,pos,plan⟩ := acceptedPhys call nr good
  have phys := archPhysPlan ent db plan.history
  refine ⟨cost,pos,phys.history.weaken ?_⟩
  rintro l f ⟨span,_,path0,len,ans⟩
  have path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) l f :=
    path0.map fun _ _ _ _ _ s => ArchPhys.arch s
  have p := ent.here
  have src := ent.src
  have hb := p.boot
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨roles,channels⟩ := archRegistry call path ch
  have fixA := (ProcessDescriptors.Fixed.call src.user.system.fixed
    ⟨j,Nat.le_refl _,call.call.entered.1⟩ call).files_span
    ⟨j,Nat.le_succ _,call.call.entered.1⟩ rfl call.covered path fun s => s.files
  obtain ⟨files,bal,ends,_⟩ := archFiles call src.user path
  have svc := archInterval call hb src.user chk src.registered path
  obtain ⟨_,_,_,_,_,_,y,sched,my,words⟩ := ans.parts
  have sel := ans.selected
  have ready : AnswerReady w e sig b (UserResources w) i 0 l f :=
    ⟨⟨j+1,_,cost,p,by omega,path.map fun _ _ _ _ edge s => ArchStep.checked s edge b,len⟩,
      ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,
      ⟨my.pc.trans sched.pc,by rw [my.regs]; exact sched.sp,by rw [my.regs]; exact sched.tf,
        (my.mem.load (by direct_bounds)).trans sched.ret⟩,
      ⟨_,words.transfer my.mem⟩,ans.currentWord src.user,ans.runWord src.user,sel,ans.data,
      ans.conditions,
      ⟨roles,⟨owner,channels⟩,files,bal,ends,archTables call src.user path,sel.memory,
        svc.finish (ans.counters call),fixA⟩,
      svc.registration,ans.peers src,ans.resources hb src call path⟩
  have outer := ans.outer
  have priv := sel.ready.core.priv
  exact ⟨⟨0,ready⟩,transferHeld src (by rw [nr]; decide) (ent.cut span).actual
    priv (roleKeep outer) (fun v ne => heldKeep outer v ne),
    entry.answerLocal span priv (ans.runWord src.user) (roleKeep outer)
      (fun v ne => heldKeep outer v ne) (fun _ ne => outer.mono fun _ hp => outer_fds ne hp)
      (outer.mono fun _ hp => outer_driver hp) (outer.mono fun _ hp => outer_filter hp),
    queueAfter qc entry path (fun s => (ArchStep.guarded s hb.1).toQuietCpu)
      (outer.mono fun _ hp => outer_driver hp) (outer.mono fun _ hp => outer_tx hp)⟩

theorem rejectedQueue (entry : PhysicalEntry ServiceVisits w e sig b j i)
    (db : DebugProtection w e sig b) (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 21) (bad : Bad (traceWith e sig b) j)
    (qc : QueueCut e sig b j (traceWith e sig b j)) :
    PhysicalPlan VisitInvariant w e sig b
      (fun l y => Assembly.Slice.AnswerStop w e sig b j i l y ∧ Transfer (traceWith e sig b) j l ∧
        ParkLocal (traceWith e sig b) l y ∧ QueueCut e sig b l y)
      (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
    (fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
      (SlotModel.SysArch.Framed.rejectedAnswer ent.origin nr bad))
  have pos : 0 < cost := by
    unfold SlotModel.SysArch.rejectedCost at sz
    omega
  have ent := entry.backedVisit.forgetBacking
  have hb := ent.here.boot
  have phys := NetRun.DenialVisit.ordinaryCallPlan ent db plan fun s => .inl s
  refine ⟨cost,pos,phys.history.weaken ?_⟩
  rintro l d ⟨span,_,pids,lo,k',a,out⟩
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb ent.src.user chk ent.src.registered pids
  have peers := SlotModel.SysTransition.History.queuedPeer ent.src.peers out.queued
  have post : RunGuardCold.AnswerPost w e sig b j i _ cost l d :=
    ⟨pids,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,
        svc.finish (out.queued.counters call),
          ProcessDescriptors.Fixed.pidRegistry call pids ent.src.user.system.fixed⟩,
      svc.registration,peers⟩
  have ready := RunGuardCold.refusedReady ent.here ent.src call pos post
  have priv := ready.selected.ready.core.priv
  have outside : Frame (fun q => Inputs q ∧ OutsideCall i q) (traceWith e sig b j).cpu.external
      d.cpu.external := fun q hq => (out.frame q ⟨hq.2,hq.1⟩).trans (out.entry.frame q hq.1)
  refine ⟨⟨_,ready⟩,NetRun.DenialVisit.VisitRefusal.transferQueued ent.src out.queued peers ready.runnable
    (fun raw => ?_) (ent.cut span).actual priv,queuedLocal entry span out.queued priv,
    queueAfter qc entry pids (fun s => (RunService.GuardedCpu.pid hb.1 s).toQuietCpu)
      (outside.mono fun _ hp => queued_driver hp) (outside.mono fun _ hp => tx_outside hp)⟩
  exfalso
  rw [nr] at raw; exact absurd raw (by decide)

theorem archQueueOf (db : ∀ {w e sig b}, Booted pin w e b → DebugProtection w e sig b) :
    QueueRow (fun r _ _ _ => r = 21) Assembly.Slice.AnswerStop := by
  intro w e sig b j i n ip entry call ok qc
  have nr : regRax (traceWith e sig b j).cpu = 21 := BitVec.eq_of_toNat_eq (by simpa using ok)
  have dbb : DebugProtection w e sig b := db (sig := sig) entry.here.boot
  by_cases bad : Bad (traceWith e sig b) j
  · exact rejectedQueue entry dbb call nr bad qc
  · exact acceptedQueue entry dbb call nr (Classical.not_not.mp bad) qc

theorem archQueue : QueueRow (fun r _ _ _ => r = 21) Assembly.Slice.AnswerStop :=
  archQueueOf fun hb => NetRun.DenialVisit.debugProtection hb

end Kernel.Proofs.Direct.RunGuardCold.SysArch
