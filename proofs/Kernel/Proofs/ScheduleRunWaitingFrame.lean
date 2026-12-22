import Kernel.Proofs.ScheduleRunWaitingTrap
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.AssemblySliceFaultRoot
import Kernel.Proofs.FlowCertAssemblyResources
import Kernel.Proofs.FlowCertAssemblyPeerState
import Kernel.Proofs.RunGuardAnswerFrames
import Kernel.Proofs.RunServiceCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (UserResources PeerFrame PeerImage PeerStatus)
open SlotModel (KernelChecked)
open SlotModel.Schedule (IdleOutside IdleFrame resourceKernel resourceCleanup)
open SlotModel.FaultDispatch (IdleControl CleanupStep boot_idle)
open Schedule (Logged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {u : Option (Fin 16)} {ret : Addr}
  {m d : Ram}

structure WaitingScan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (u : Option (Fin 16)) (ret : Addr) : Prop where
  boot : Booted pin w e b
  covered : CoveredPrefix e sig b k
  actual : traceWith e sig b k = x
  edges : Span e sig (RunEdge w e sig) 0 b k x
  seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3
  ready : SlotModel.Ready w e x
  origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState x) ∨
    (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e x)
  cr3 : x.cpu.CR3 = Schedule.root u
  root : SlotModel.SysTransition.RestoreRoot x.cpu.external u
  owner : SlotModel.Schedule.owner x.cpu.external = SlotModel.SysTransition.slotWord u
  active : ∀ i, u = some i → Transport.live KernelLinkMap.pinned x i
  system : UserState.System x.cpu
  image : UserState.Image x.cpu.external
  off : x.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  data : UserAccess.OrdinaryData x.cpu
  prior : UserRun.Prior sig k x
  mxcsr : ∀ i, u = some i → FxState.ValidMXCSR x.cpu.MXCSR
  registered : RunService.Registration e sig b k x
  common : Assembly.Commons w e sig b k x
  resources : UserResources w x
  peers : ∀ v, Transport.live KernelLinkMap.pinned x v →
    PeerImage x.cpu.external v ∧ PeerStatus x.cpu.external v

omit [Kernel.Proofs.NetworkConfig] in
theorem waitingRecords (fr : Frame IdleOutside m d) : Frame FsRun.Records m d := by
  apply fr.mono
  intro p hp
  refine ⟨hp.input,?_⟩
  unfold FsRun.Records at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem waitingPeerFrame (fr : Frame IdleOutside m d) (v : Fin 16) : PeerFrame v m d := by
  refine ⟨fr.mono (fun _ hp => IdleOutside.held hp),fr.mono ?_,?_⟩
  · intro p hp
    have bounds := FxState.Save.region_bounds v hp
    exact ⟨SlotModel.Workspace.input (.inl ⟨Nat.le_trans (by decide) bounds.1,bounds.2⟩),
      by unfold Window; omega⟩
  intro off word
  apply (waitingRecords fr).load
  unfold Inside
  rw [ProcessRun.field_nat v (by omega : off ≤ 912)]
  unfold FsRun.Records
  exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩

theorem WaitingScan.carry (h : WaitingScan w e sig b k x u ret) {P : Check}
    (path : Span e sig (Registry.PC.protect P) k x l y)
    (step : ∀ {j a c o}, P j a c o → RunEdge w e sig j a c o ∧
      RunService.GuardedCpu w e sig j a c o ∧ Frame Registry.roleBytes a.cpu.external c.cpu.external ∧
      Frame Registry.fileBytes a.cpu.external c.cpu.external)
    (ready : SlotModel.Ready w e y)
    (origin : ((ret = 0x2070b2 ∨ (u = none ∧ ret = 0x2071d0)) ∧ SlotModel.KernelState y) ∨
      (u = none ∧ (ret = 0x20749b ∨ ret = 0x2071d0) ∧ SlotModel.FaultDispatch.Context w e y))
    (kept : SlotModel.Kept x y) (data : SlotModel.DataKept x y)
    (fr : Frame IdleOutside x.cpu.external y.cpu.external)
    (prior : UserRun.Prior sig l y) (mx : ∀ i, u = some i → FxState.ValidMXCSR y.cpu.MXCSR)
    (tables : UserRun.TableFrame x y) (mem : UserRun.UserMemory y.cpu.external)
    (back : SlotModel.DwordCompare.Write.Resources y.cpu.external ∧
      FlowCert.DmaBacked y.cpu.external) :
    WaitingScan w e sig b l y u ret := by
  obtain ⟨cov,atY,_⟩ := path.traced h.actual h.covered
  have driver : Frame RunService.DriverWord x.cpu.external y.cpu.external := by
    apply fr.mono
    intro p hp
    have := hp.range
    exact ⟨hp.input,by unfold Window; omega⟩
  obtain ⟨dev,reg⟩ := h.common.device.guarded h.boot h.covered
    (path.map fun _ _ _ _ _ hit => (step hit.1).2.1) driver h.registered
  obtain ⟨owners,channels⟩ := h.common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owners := ⟨h.seen,h.common.roles,channels⟩
  have mid := old.framed (P := P) h.actual h.covered path (fun hit => (step hit).2.2)
  have fixM := ProcessDescriptors.Fixed.framed h.common.fixed h.seen (P := P) h.actual h.covered path (fun hit => (step hit).2.2)
  have files := path.fold (fun _ c => Frame Registry.fileBytes x.cpu.external c.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ hit => prev.trans (step hit.1).2.2.2)
  obtain ⟨fds,bal,ends,_⟩ := FsRun.file_fields h.common.files h.common.balanced
    h.common.ends files ready.present
  have records := waitingRecords fr
  have own : Inside FsRun.Records 0x20d1f8 4 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨Nat.le_trans (by decide) lo,
      Nat.lt_of_lt_of_le hi (by decide)⟩⟩
  refine ⟨h.boot,cov,atY,h.edges.trans (path.map fun _ _ _ _ _ hit => (step hit.1).1),
    mid.seen,ready,origin,kept.root.trans h.cr3,h.root.idle fr,
    (records.load (n := 32) own).trans h.owner,?_,h.system.transfer kept.regs,
    ready.image h.image (fr.mono fun _ hp => boot_idle hp),?_,
    h.data.transfer data.ds data.es data.fs data.gs,prior,mx,reg,
    ⟨mid.roles,⟨owners,mid.channels⟩,fds,bal,ends,h.common.tables.trans tables,mem,dev,fixM⟩,
    h.resources.keep (h.resources.tables.frame records) back (records.mono fun _ hp => hp.records),?_⟩
  · intro i hi
    have rev : Frame IdleOutside y.cpu.external x.cpu.external := fun p hp => (fr p hp).symm
    exact (waitingPeerFrame rev i).live (h.active i hi)
  · rw [data.debugctl]
    exact h.off
  intro v live
  have f := waitingPeerFrame fr v
  obtain ⟨img,s⟩ := h.peers v (f.live live)
  exact ⟨img.carry f,s.frame f⟩

theorem WaitingScan.trapAt (h : WaitingScan w e sig b k x u ret)
    (none : u = Option.none) (fault : ret = 0x20749b ∨ ret = 0x2071d0)
    (path : Span e sig (IdleControl w e sig) k x l y)
    (ctx : SlotModel.FaultDispatch.Context w e y) (kept : SlotModel.Kept x y)
    (data : SlotModel.DataKept x y) (fr : Frame IdleOutside x.cpu.external y.cpu.external) :
    WaitingScan w e sig b l y u ret := by
  have log := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  have clean := log.map (Q := CleanupStep w e sig) fun _ _ _ _ _ hit => CleanupStep.trap hit
  refine h.carry (P := SlotModel.SysTransition.ControlStep Registry.PC.Journal.kept w e sig)
    path ?_ ctx.ready (.inr ⟨none,fault,ctx⟩) kept data fr (CleanupStep.priorBlock clean h.prior)
    (fun i eq => by rw [none] at eq; contradiction) (CleanupStep.tables clean)
    (SlotModel.Trap.Checked.memory log h.ready ctx.ready kept h.common.memory ctx.back)
    (resourceCleanup h.boot.1 h.resources.io h.resources.dma clean)
  intro j a c o hit
  have tr := CleanupStep.trap hit.1.1
  exact ⟨tr.run,.cleanup h.boot.1 tr hit.1.2.1.skip.flag,hit.1.2.2.mono (fun _ hp => .inl hp),
    hit.1.2.2.mono (fun _ hp => .inr hp)⟩

end Kernel.Proofs.Direct.RunGuardCold
