import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchSimple

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open ProcessSwitch (byUser handlerEntry approachAnswer Approach)
open SlotModel.Schedule (stateWord ParkedBytes HeldBytes)
open RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits ordinaryCallPlan debugProtection)
open SlotModel.SysTransition (IssuedCall PidStep AnswerWords OutsideCall)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (FreshKeepW)
open Assembly.Slice (UserResources Refused)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

private theorem archReply {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j l n : Nat} {i : Fin 16} {ip : Addr}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 21)
    (ne : (1 : Fin 16) ≠ i) (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t f, j < t ∧ t ≤ l ∧ Approach w e sig b t f ∧
      Frame (HeldBytes 1) (traceWith e sig b j).cpu.external f.cpu.external ∧
      Frame FsRun.TableBytes (traceWith e sig b j).cpu.external f.cpu.external := by
  by_cases bad : SlotModel.SysArch.Bad (traceWith e sig b) j
  · obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      (fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (SlotModel.SysArch.Framed.rejectedAnswer ent.origin nr bad))
    have pos : 0 < cost := by unfold SlotModel.SysArch.rejectedCost at sz; omega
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
    have fresh : Frame (FreshKeepW i) (traceWith e sig b j).cpu.external d.cpu.external :=
      outer.mono fun _ hp => ⟨hp.1.2.1,hp.1.1⟩
    exact ⟨t,d,by omega,tl,approachAnswer ready,FreshKeepW.held fresh ne,
      outer.mono fun _ hp => ⟨hp.call i,hp.records.input⟩⟩
  have ent := handlerEntry entry
  obtain ⟨cost,pos,plan⟩ := acceptedPhys call nr (Classical.not_not.mp bad)
  have phys := archPhysPlan ent (debugProtection entry.here.boot) plan.history
  obtain ⟨t,f,jt,tl,_,_,path0,len,ans⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) t f :=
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
  obtain ⟨_,a,_,dispatch,_,_,y,sched,my,words⟩ := ans.parts
  have sel := ans.selected
  have ready : AnswerReady w e sig b (UserResources w) i 0 t f :=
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
  exact ⟨t,f,by omega,tl,approachAnswer ready,heldKeep outer 1 ne,tableKeep outer⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord ParkedBytes HeldBytes)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.archVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d) (other : p ≠ 1)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 21)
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
  rw [pre] at run old nr
  obtain ⟨_,x,lo,hi,step,held,tables⟩ := archReply ent issued (BitVec.eq_of_toNat_eq nr)
    (Ne.symm other) lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (held.load (n := 32) ((ParkedBytes.state 1).mono fun _ hp => HeldBytes.ofParked hp)).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (old.tables tables)

end Kernel.Proofs.Direct.ChildCreate
