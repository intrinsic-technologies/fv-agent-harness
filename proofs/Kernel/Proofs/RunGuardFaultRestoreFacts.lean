import Kernel.Proofs.UserFaultSurvivorSegs
import Kernel.Proofs.ScheduleRunParkRoot
import Kernel.Proofs.FlowCertAssemblyResourceVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick PeerFrame PeerImage PeerStatus UserResources)
open SlotModel.Schedule (InstallBytes PublishBytes StartupBytes ChangeBytes)
open SlotModel.FaultDispatch (InstallTick)
open SlotModel.FaultDispatch.PrepCleanup (RootRich RichStep)
open RunService (GuardedCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

structure RestoreFacts (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (f : PlatformState) : Prop where
  boot : Booted pin w e b
  edges : Span e sig (RunEdge w e sig) 0 b l f
  seen : ∃ j ≤ l, (traceWith e sig b j).cpu.CPL = 3
  common : Assembly.Commons w e sig b l f
  registered : RunService.Registration e sig b l f
  resources : UserResources w f
  peers : ∀ u, Transport.live KernelLinkMap.pinned f u →
    PeerImage f.cpu.external u ∧ PeerStatus f.cpu.external u

def RestoreEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j a c o => GuardedCpu w e sig j a c o ∧ UserRun.TableFrame a c ∧
    Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y f a₁ a₂ a₃ : PlatformState} {k l j n₁ n₂ n₃ : Nat} {v : Fin 16} {ret : Addr}
  {o : StepObs}

theorem restoreSetupEdge (hw : valid w) (s : InstallTick w e sig j x y o) :
    Registry.PC.protect (RestoreEdge w e sig) j x y o := by
  refine ⟨⟨?_,?_,s.1.2.1⟩,s.2⟩
  · rcases s.1.1 with ⟨detail,_⟩ | ⟨trap,_⟩
    · have h := detail.toStartCheck
      refine ⟨.start h,?_,h.log,s.1.2.2.skip.flag⟩
      rcases h.launch with ordinary | control
      · exact .kernel hw ordinary
      exact .empty h.log control.stores
    exact ⟨.trap trap,.trap hw trap,trap.replays,s.1.2.2.skip.flag⟩
  rcases s.1.1 with ⟨detail,_⟩ | ⟨trap,_⟩
  · exact detail.toStartCheck.launch.tables
  exact trap.descriptors

theorem restoreRootEdge (hw : valid w) (s : RootRich w e sig (some v) j x y o) :
    Registry.PC.protect (RestoreEdge w e sig) j x y o := by
  refine ⟨⟨parkRootDevice hw s.1.1.1 s.1.2.2,?_,s.1.2.1⟩,s.2⟩
  rcases s.1.1.1 with trap | sw
  · exact trap.descriptors
  exact UserRun.TableFrame.stable sw.ready.world sw.stable

omit [Kernel.Proofs.NetworkConfig] in
theorem restorePeerFrame (fr : Frame InstallBytes x.cpu.external f.cpu.external) (u : Fin 16) :
    PeerFrame u x.cpu.external f.cpu.external := by
  refine ⟨fr.mono fun _ hp => InstallBytes.held hp,
    fr.mono fun _ hp => (StartupBytes.context (i := u) (.inr (.inl hp))).install,?_⟩
  intro off word
  exact fr.load (n := 64) (InstallBytes.field u (off := off) (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem restoreResources (h : UserResources w x)
    (path : Span e sig (GuardedCpu w e sig) k x l f)
    (fr : Frame InstallBytes x.cpu.external f.cpu.external) (pr : Present f.cpu.external) :
    UserResources w f := by
  have change : Frame (ChangeBytes 0) x.cpu.external f.cpu.external :=
    fr.mono fun _ hp => hp.install
  have tables := h.tables.of_present (SlotModel.FsRecovery.Slice.switch_fields (i := 0) change) pr
  have dma := path.fold (fun _ a => FlowCert.DmaBacked a.cpu.external) h.dma
    fun _ _ _ _ old edge hit => RunService.replay_aperture edge hit.log old
  refine h.keep tables ⟨h.io.keep (fr.mono ?_) ?_,dma⟩ (change.mono fun _ hp => hp.change 0)
  · intro p hp
    have := hp.bounds
    unfold InstallBytes PublishBytes Window
    exact ⟨⟨hp.records.input,by omega,by omega⟩,by omega⟩
  intro p _ old
  exact path.fold (fun _ a => (peek a.cpu.external p).isSome) old fun _ _ _ _ prev edge hit =>
    SlotModel.HighCert.replayPresent edge hit.log p prev

theorem WaitingScan.restoreFacts (scan : WaitingScan w e sig b k x none ret)
    (checked : Span e sig (CheckedTick w e sig b) k x l f) (bound : k + 27 ≤ l)
    (fx : Span e sig (InstallTick w e sig) k x n₁ a₁)
    (start : Span e sig (RichStep w e sig) n₁ a₁ n₂ a₂)
    (sw : Span e sig (RootRich w e sig (some v)) n₂ a₂ n₃ a₃)
    (publish : Span e sig (InstallTick w e sig) n₃ a₃ l f)
    (fr : Frame InstallBytes x.cpu.external f.cpu.external)
    (pr : Present f.cpu.external) (mem : UserRun.UserMemory f.cpu.external) :
    RestoreFacts w e sig b l f := by
  have path : Span e sig (Registry.PC.protect (RestoreEdge w e sig)) k x l f :=
    (((fx.map fun _ _ _ _ _ hit => restoreSetupEdge scan.boot.1 hit).trans
      (start.map fun _ _ _ _ _ hit => restoreSetupEdge scan.boot.1 (InstallTick.ofRich hit))).trans
      (sw.map fun _ _ _ _ _ hit => restoreRootEdge scan.boot.1 hit)).trans
      (publish.map fun _ _ _ _ _ hit => restoreSetupEdge scan.boot.1 hit)
  have cpu := path.map (Q := GuardedCpu w e sig) fun _ _ _ _ _ hit => hit.1.1
  have resources := restoreResources scan.resources cpu fr pr
  obtain ⟨device,reg⟩ := scan.common.device.guarded scan.boot scan.covered cpu
    (fr.mono fun _ hp => (StartupBytes.driver hp).install) scan.registered
  obtain ⟨owners,channels⟩ := scan.common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owners :=
    ⟨scan.seen,scan.common.roles,channels⟩
  have mid := old.framed (P := RestoreEdge w e sig) scan.actual scan.covered path
    (fun hit => ⟨hit.2.2.mono (fun _ hp => .inl hp),hit.2.2.mono (fun _ hp => .inr hp)⟩)
  have fixM := ProcessDescriptors.Fixed.framed scan.common.fixed scan.seen (P := RestoreEdge w e sig) scan.actual scan.covered path
    (fun hit => ⟨hit.2.2.mono (fun _ hp => .inl hp),hit.2.2.mono (fun _ hp => .inr hp)⟩)
  have tables := path.fold (fun _ a => UserRun.TableFrame b a) scan.common.tables
    fun _ _ _ _ prev _ hit => prev.trans hit.1.2.1
  obtain ⟨q,le,cpl⟩ := scan.seen
  refine ⟨scan.boot,scan.edges.trans (checked.map fun _ _ _ _ _ s => s.1.step),
    ⟨q,by omega,cpl⟩,⟨mid.roles,⟨owners,mid.channels⟩,resources.tables.files,
      resources.tables.balanced,resources.tables.ends,tables,mem,device,fixM⟩,reg,resources,?_⟩
  intro u live
  have keep := restorePeerFrame (x := x) (f := f) fr u
  obtain ⟨img,status⟩ := scan.peers u (keep.live live)
  exact ⟨img.carry keep,status.frame keep⟩

end Kernel.Proofs.Direct.RunGuardCold
