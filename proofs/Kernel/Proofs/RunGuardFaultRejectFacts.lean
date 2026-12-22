import Kernel.Proofs.RunGuardFaultRejectStart
import Kernel.Proofs.UserFaultCommons
import Kernel.Proofs.RunGuardAnswerRelease
import Kernel.Proofs.ProcessDescriptorsAnswer
import Kernel.Proofs.ProcessDescriptorsSweep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (UserResources)
open SlotModel.FaultDispatch (CleanupStep ExitStack exitOwnerNone exitPeers)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.Schedule (owner resourceCleanup)
open RunService (GuardedCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x f g d : PlatformState} {i : Fin 16} {ret : Addr} {l m q : Nat}

theorem TrapReaped.memory (s : TrapReaped w e sig i m g q d) :
    UserRun.UserMemory d.cpu.external := by
  obtain ⟨t,z,_,_,sweep,scan,_,_,pop,_⟩ := s.history
  have path : Span e sig (CleanupStep w e sig) t z q d :=
    (scan.map fun _ _ _ _ _ hit => TrapScanStep.cleanup hit).trans
      (pop.map fun _ _ _ _ _ hit => .trap hit.1.1.1)
  have start := sweep.out.machine.memory
  exact ⟨s.ctx.holes,start.installed.frame (CleanupStep.tables path).fields,s.ctx.back,
    s.ctx.ready.backed,fun u => (start.slots u).frame (CleanupStep.slotFrame path s.ctx.ready.world u)⟩

theorem TrapReaped.resources (s : TrapReaped w e sig i m g q d)
    (res : UserResources w g) : UserResources w d := by
  obtain ⟨_,z,_,u,sweep,_,_,mem,_,_,pop⟩ := s.history
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have back := resourceCleanup s.ctx.ready.world res.io res.dma s.path
  have tables := CleanupTables.orphanReturn (z := z) (u := u) mem pop s.ctx.ready
    (CleanupTables.orphanEntry stack sweep.out res.tables)
  have keep := (CleanupKeep.release stack sweep.out).trans
    (CleanupKeep.orphan (z := z) (u := u) (d := d) mem pop)
  obtain ⟨root,cwd⟩ := CleanupKeep.transfer (x := g) (d := d) res.root res.cwd keep s.live
  refine ⟨tables,back.1,root,back.2,cwd,?_⟩
  intro v live
  obtain ⟨ne,prior⟩ := (s.live v).mp live
  exact (res.brk v prior).frame (keep.mono fun _ hp => .inr ⟨v,ne,.inr hp⟩)

namespace TrapFailure
variable (h : TrapFailure w e sig b x i ret l f m g) (s : TrapReaped w e sig i m g q d)
include h s

theorem unowned : owner d.cpu.external = 0xffffffff := by
  obtain ⟨_,_,_,u,sweep,_,_,mem,_,_,pop⟩ := s.history
  exact exitOwnerNone (u := u) (f := d) ⟨by decide,by decide⟩ sweep.out mem pop h.owns

theorem channels (rt : FsRun.RuntimeTables w d.cpu.external) :
    ∃ own, Registry.ChannelState (traceWith e sig b) q own := by
  obtain ⟨_,_,_,_,sweep,scan,_,_,pop,_⟩ := s.history
  obtain ⟨j,c,visit,_,kept,rel,sub,unmap,_⟩ := sweep.history
  obtain ⟨cov,atF,_⟩ := h.src.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨own,ch⟩ := h.src.common.channels
  have start : Registry.ChannelState (traceWith e sig b) l own := ⟨h.src.seen,h.src.common.roles,ch⟩
  have before : Span e sig AnswerChannels.Fixed l f m g :=
    h.path.map fun _ _ _ _ _ hit => ⟨.inl (hit.1.2.1.mono fun _ hp => .inl hp),hit.2,
      hit.1.2.1.mono fun _ hp => .inr hp⟩
  have pass := AnswerSweep.ofFrames visit kept rel fun hit =>
    SlotModel.FaultDispatch.AvoidTrap.Step.release sub hit
  have after : Span e sig AnswerChannels.Fixed j c q d :=
    (unmap.map fun _ _ _ _ _ hit => ⟨.inl (hit.frame.mono fun _ hp => .inl hp),
      hit.kept.skip,hit.files⟩).trans
    ((scan.map fun _ _ _ _ _ hit => ⟨hit.1.2.1,hit.2,hit.1.2.2.1⟩).trans (idleFixed pop))
  exact ⟨own,AnswerChannels.channels start atF cov before pass.journal kept after rt⟩

theorem fixed (rt : FsRun.RuntimeTables w d.cpu.external) :
    ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) q := by
  obtain ⟨_,_,_,_,sweep,scan,_,_,pop,_⟩ := s.history
  obtain ⟨j,c,visit,_,kept,rel,sub,unmap,_⟩ := sweep.history
  obtain ⟨cov,atF,_⟩ := h.src.edges.traced (b₀ := b) rfl covered_zero
  have before : Span e sig AnswerChannels.Fixed l f m g :=
    h.path.map fun _ _ _ _ _ hit => ⟨.inl (hit.1.2.1.mono fun _ hp => .inl hp),hit.2,
      hit.1.2.1.mono fun _ hp => .inr hp⟩
  have pass := AnswerSweep.ofFrames visit kept rel fun hit =>
    SlotModel.FaultDispatch.AvoidTrap.Step.release sub hit
  have after : Span e sig AnswerChannels.Fixed j c q d :=
    (unmap.map fun _ _ _ _ _ hit => ⟨.inl (hit.frame.mono fun _ hp => .inl hp),
      hit.kept.skip,hit.files⟩).trans
    ((scan.map fun _ _ _ _ _ hit => ⟨hit.1.2.1,hit.2,hit.1.2.2.1⟩).trans (idleFixed pop))
  have clocks := (((((h.path.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.1.1.priv.1).trans
    (rel.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.1.1.priv.1)).trans
    (unmap.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.kept.cleanup.priv.1)).trans
    (scan.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => hit.1.1.1.priv.1)).trans
    (pop.map (Q := BlockFrame.PrivilegedTick) fun _ _ _ _ _ hit => (GuardedCpu.control h.src.boot.1 hit.1).priv))
  exact ProcessDescriptors.Fixed.answerSweep h.src.common.fixed h.src.seen atF cov
    (BlockFrame.Interior.span atF cov clocks (fun hit => hit)) before
    pass.journal kept after rt (fun _ ne f => visit.others ⟨by decide,by decide⟩ ne f)
    (fun live => ((s.live i).mp live).1 rfl)

theorem device :
    Assembly.Device w e sig b q d ∧ RunService.Registration e sig b q d := by
  obtain ⟨_,z,_,u,sweep,scan,_,mem,pop,_,fr⟩ := s.history
  obtain ⟨_,_,_,_,_,rel,_,unmap,_⟩ := sweep.history
  have hw := h.src.boot.1
  have path : Span e sig (GuardedCpu w e sig) l f q d :=
    (h.path.map fun _ _ _ _ _ hit => GuardedCpu.cleanup hw (.trap hit.1.1.1)
      (RunService.FlagSkip.ofBefore hit.1.2.2)).trans
    ((rel.map fun _ _ _ _ _ hit => GuardedCpu.cleanup hw (.trap hit.1.1.1)
      (RunService.FlagSkip.ofBefore hit.1.2.2)).trans
    ((unmap.map fun _ _ _ _ _ hit => GuardedCpu.cleanup hw hit.kept.cleanup
      (RunService.FlagSkip.ofBefore hit.beforeStore)).trans
    ((scan.map fun _ _ _ _ _ hit => GuardedCpu.cleanup hw (.trap hit.1.1.1)
      (RunService.FlagSkip.ofBefore hit.1.2.2.2)).trans
      (pop.map fun _ _ _ _ _ hit => GuardedCpu.control hw hit.1))))
  have frame := (h.driver.trans sweep.out.driver).trans
    (SlotModel.ProcessRun.scanDriver (z := z) (u := u) (d := d) mem fr)
  have cov := (h.src.edges.traced (b₀ := b) rfl covered_zero).1
  exact h.src.common.device.guarded h.src.boot cov path frame h.src.registered

theorem after : RestoreFacts w e sig b q d := by
  have res := s.resources h.resources
  obtain ⟨own,history⟩ := h.channels s res.tables
  obtain ⟨dev,reg⟩ := h.device s
  have path := h.cleanup.trans s.path
  have tables := h.src.common.tables.trans (CleanupStep.tables path)
  refine ⟨h.src.boot,h.src.edges.trans (path.map fun _ _ _ _ _ hit => hit.run),
    history.seen,⟨history.roles,⟨own,history.channels⟩,res.tables.files,res.tables.balanced,
      res.tables.ends,tables,s.memory,dev,h.fixed s res.tables⟩,reg,res,?_⟩
  obtain ⟨_,_,_,u,sweep,_,_,mem,_,_,pop⟩ := s.history
  exact exitPeers (u := u) (f := d) ⟨by decide,by decide⟩ sweep.out mem pop h.peers

theorem dataPrior : UserAccess.OrdinaryData d.cpu ∧ UserRun.Prior sig q d := by
  obtain ⟨_,load⟩ := h.loaded
  have path := h.cleanup.trans s.path
  exact ⟨(CleanupStep.dataBlock path).ordinary load.ordinary,CleanupStep.priorBlock path h.prior⟩

end TrapFailure

end Kernel.Proofs.Direct.RunGuardCold
