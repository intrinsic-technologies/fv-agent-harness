import Kernel.Proofs.UserFaultDecisionGlue
import Kernel.Proofs.UserFaultDecisionFacts
import Kernel.Proofs.FlowCertAssemblyFaultResources
import Kernel.Proofs.UserFaultDecisionMemory
import Kernel.Proofs.RunServiceFaultDecision
import Kernel.Proofs.RunGuardAnswerChannels
import Kernel.Proofs.FlowCertAssemblyUserFrame
import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.ProcessDescriptorsAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.FsRecovery.Close (UsedAt Retains NoAllocationOn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y f : PlatformState} {k m t : Nat} {i : Fin 16} {o : StepObs}

theorem idleFixed {a c : PlatformState} {j l : Nat}
    (path : Span e sig (SlotModel.FaultDispatch.IdleControl w e sig) j a l c) :
    Span e sig AnswerChannels.Fixed j a l c :=
  path.map fun _ _ _ _ _ h =>
    ⟨.inl (SlotModel.FaultDispatch.IdleControl.roles h).1,h.2,h.1.1.2.2.mono fun _ hp => .inr hp⟩

theorem FaultHistory.channelState
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i) (eq : traceWith e sig b k = x)
    (log : UserRun.UserEdge w e sig b i k x y o)
    (hist : FaultHistory w e sig b k y i t f) (rt : FsRun.RuntimeTables w f.cpu.external) :
    ∃ owner, Registry.ChannelState (traceWith e sig b) t owner := by
  obtain ⟨owner,old⟩ := src.user.system.channels
  have cpl : (traceWith e sig b k).cpu.CPL = 3 := by
    rw [eq]
    exact src.user.cpu.ready.slot.user.cpl
  obtain ⟨roles,ch⟩ := Assembly.recordHistory src.user.system.roles old
    ⟨k,Nat.le_refl k,cpl⟩ (fun zero => by rw [cpl] at zero; contradiction)
    (by rw [eq,p.atIndex]; exact Assembly.userRecords log)
  have start : Registry.ChannelState (traceWith e sig b) (k+1) owner :=
    ⟨⟨k,Nat.le_succ k,cpl⟩,roles,ch⟩
  obtain ⟨j₁,c₁,l,d,j,c,r,a,n,u,t',z,l₅,a₅,land,disp,kept,rel,sub,unmap,scan,pop,round,finish,_⟩ :=
    hist
  have before : Span e sig AnswerChannels.Fixed (k+1) y l d :=
    (land.map fun _ _ _ _ _ h => ⟨.inl (LandFiles.roles h).1,(LandFiles.roles h).2,h.2⟩).trans
      (disp.map fun _ _ _ _ _ h => ⟨.inl (DispatchFiles.roles h).1,(DispatchFiles.roles h).2,h.2⟩)
  have sweep : Span e sig (AnswerChannels.Pass (UsedAt c.cpu.external)) l d j c :=
    rel.map fun _ _ _ _ _ h => by
      obtain ⟨fr,skip,_⟩ := SlotModel.FaultDispatch.AvoidTrap.Step.release sub h
      exact ⟨.inl (fr.mono fun _ hp => .inl hp),skip,
        NoAllocationOn.ofFrame (fr.mono fun _ hp => .inr hp)⟩
  have after : Span e sig AnswerChannels.Fixed j c t f :=
    (unmap.map fun _ _ _ _ _ h => ⟨.inl (h.frame.mono fun _ hp => .inl hp),h.kept.skip,h.files⟩).trans
      ((scan.map fun _ _ _ _ _ h => ⟨h.1.2.1,h.2,h.1.2.2.1⟩).trans
      ((pop.map fun _ _ _ _ _ h =>
          ⟨.inl (protectedFiles_roles h).1,(protectedFiles_roles h).2,h.2⟩).trans
      ((idleFixed round).trans (idleFixed finish))))
  exact ⟨owner,AnswerChannels.channels start p.atIndex p.covered before sweep kept after rt⟩

theorem FaultHistory.guarded (hw : valid w) (hist : FaultHistory w e sig b k y i t f) :
    Span e sig (RunService.GuardedCpu w e sig) (k+1) y t f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,land,disp,_,rel,_,unmap,scan,pop,round,finish,_⟩ := hist
  exact (land.map fun _ _ _ _ _ h => trapService hw h.1.1.1.1).trans
    ((disp.map fun _ _ _ _ _ h => RunService.GuardedCpu.protectedTrap hw h.1.1.1).trans
    ((rel.map fun _ _ _ _ _ h => RunService.GuardedCpu.cleanup hw (.trap h.1.1.1)
      (RunService.FlagSkip.ofBefore h.1.2.2)).trans
    ((unmap.map fun _ _ _ _ _ h => RunService.GuardedCpu.cleanup hw h.kept.cleanup
      (RunService.FlagSkip.ofBefore h.beforeStore)).trans
    ((scan.map fun _ _ _ _ _ h => RunService.GuardedCpu.cleanup hw (.trap h.1.1.1)
      (RunService.FlagSkip.ofBefore h.1.2.2.2)).trans
    ((pop.map fun _ _ _ _ _ h => RunService.GuardedCpu.protectedTrap hw h.1.1.1).trans
    ((round.map fun _ _ _ _ _ h => RunService.GuardedCpu.control hw h.1).trans
      (finish.map fun _ _ _ _ _ h => RunService.GuardedCpu.control hw h.1)))))))

theorem FaultHistory.fixed
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i) (eq : traceWith e sig b k = x)
    (log : UserRun.UserEdge w e sig b i k x y o)
    (hist : FaultHistory w e sig b k y i t f) (rt : FsRun.RuntimeTables w f.cpu.external)
    (dead : ¬ Transport.live KernelLinkMap.pinned f i) :
    ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t := by
  have cpl : (traceWith e sig b k).cpu.CPL = 3 := by
    rw [eq]
    exact src.user.cpu.ready.slot.user.cpl
  have fix1 := Assembly.recordFixed src.user.system.fixed ⟨k,Nat.le_refl k,cpl⟩
    (by rw [eq,p.atIndex]; exact Assembly.userRecords log)
  have clocks := hist.guarded p.boot.1
  obtain ⟨j₁,c₁,l,d,j,c,r,a,n,u,t',z,l₅,a₅,land,disp,kept,rel,sub,unmap,scan,pop,round,finish,_,oth⟩ :=
    hist
  have before : Span e sig AnswerChannels.Fixed (k+1) y l d :=
    (land.map fun _ _ _ _ _ h => ⟨.inl (LandFiles.roles h).1,(LandFiles.roles h).2,h.2⟩).trans
      (disp.map fun _ _ _ _ _ h => ⟨.inl (DispatchFiles.roles h).1,(DispatchFiles.roles h).2,h.2⟩)
  have sweep : Span e sig (AnswerChannels.Pass (UsedAt c.cpu.external)) l d j c :=
    rel.map fun _ _ _ _ _ h => by
      obtain ⟨fr,skip,_⟩ := SlotModel.FaultDispatch.AvoidTrap.Step.release sub h
      exact ⟨.inl (fr.mono fun _ hp => .inl hp),skip,
        NoAllocationOn.ofFrame (fr.mono fun _ hp => .inr hp)⟩
  have after : Span e sig AnswerChannels.Fixed j c t f :=
    (unmap.map fun _ _ _ _ _ h => ⟨.inl (h.frame.mono fun _ hp => .inl hp),h.kept.skip,h.files⟩).trans
      ((scan.map fun _ _ _ _ _ h => ⟨h.1.2.1,h.2,h.1.2.2.1⟩).trans
      ((pop.map fun _ _ _ _ _ h =>
          ⟨.inl (protectedFiles_roles h).1,(protectedFiles_roles h).2,h.2⟩).trans
      ((idleFixed round).trans (idleFixed finish))))
  exact ProcessDescriptors.Fixed.answerSweep fix1 ⟨k,Nat.le_succ k,cpl⟩ p.atIndex p.covered
    (BlockFrame.Interior.span p.atIndex p.covered clocks (fun hit => hit.priv))
    before sweep kept after rt oth dead

theorem FaultDecision.driver (h : FaultDecision w e sig b k x y i m t f) :
    Frame RunService.DriverWord y.cpu.external f.cpu.external := by
  obtain ⟨_,_,_,_,round,_,_,_,exit⟩ := h.history
  obtain ⟨_,_,_,pick,_,_,_,_,_,_,fr⟩ := round.history
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,orphan,_,_,_,out,_⟩ := pick.history
  exact ((orphan.driver.trans out.driver).trans
    (fr.mono fun _ hp => SlotModel.Schedule.OutsideScan.driver hp)).trans
    (exit.frame.mono fun _ hp => RunService.DriverWord.input hp)

theorem FaultDecision.commons (h : FaultDecision w e sig b k x y i m t f)
    (hist : FaultHistory w e sig b k y i t f)
    (p : Here w e sig b (k+1) y) (src : LaterUser w e sig b k x i)
    (tr : UserRun.Transition w e sig b k x i y o)
    (log : UserRun.UserEdge w e sig b i k x y o) (eq : traceWith e sig b k = x) :
    Assembly.Commons w e sig b t f := by
  have rt := (h.resources p src tr log).tables
  obtain ⟨owner,state⟩ := hist.channelState p src eq log rt
  exact ⟨state.roles,⟨owner,state.channels⟩,rt.files,rt.balanced,rt.ends,
    h.tables src.user.system.tables,h.memory,
    h.device p src tr (hist.guarded p.boot.1) h.driver,
    hist.fixed p src eq log rt fun live => ((h.live i).mp live).1 rfl⟩

end Kernel.Proofs.Direct.RunGuardCold
