import Kernel.Proofs.FamilyExecCommitInode
import Kernel.Proofs.FamilyVmMapLoggedVm
import Kernel.Proofs.AssemblyLeafRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry (ChannelState)
open Kernel.Proofs.Direct.FsRun (TableBytes)
open Kernel.Proofs.Direct.SlotModel.Selected (MapTameTick traceFrame configNic nicLow)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j l t : Nat} {va : Addr} {o : StepObs}

structure ExecAdvance (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c d : PlatformState) (o : StepObs) : Prop where
  checked : CheckedTick w e sig b k c d o
  guarded : RunService.GuardedCpu w e sig k c d o
  roles : Frame Registry.roleBytes c.cpu.external d.cpu.external
  files : Frame Registry.fileBytes c.cpu.external d.cpu.external
  skip : Registry.PC.skip c
  prior : UserRun.Prior sig (k+1) d
  tables : UserRun.TableFrame c d
  mx : Trap.MxKeeps k c d o

theorem ExecElfTick.secure (h : ExecElfTick i w e sig k c d o) :
    HighCert.KernelSecure (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig k c d o :=
  ⟨h.1.1.1,h.1.1.2.1.1.1⟩

theorem ExecElfTick.guarded (h : ExecElfTick i w e sig k c d o) (hw : valid w) :
    RunService.GuardedCpu w e sig k c d o := by
  have tr := (ExecElfTick.secure h).kernel
  have log := tr.replays
  have off : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) c) → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    intro p v mem nic
    have store := tr.trace.journal mem (SlotModel.Workspace.device hw nic)
      (fun hit => InterruptFrame.off_nic hw hit nic)
    have := Nat.le_trans (c6iMetalLayout_slotBounds i).1 store.2.1
    have := nicLow hw nic
    omega
  have empty : o.mmioWrites = [] := tr.trace.quiet.1.2.2
  have safe := HighCert.StoresAvoid.safe h.1.1.2.1.2
  refine ⟨⟨tr.priv.1,empty,?_,?_⟩,?_,log,
    (RunService.FlagSkip.ofSafe safe : RunService.FlagSkip e sig k c d o)⟩
  · exact RunService.cpu_frame log (fun p u mem hp => off p u mem (.inl hp))
  · refine ⟨fun ev hit => by rw [empty] at hit; simp at hit,?_⟩
    exact RunService.cpu_frame log (fun p u mem hp => off p u mem (configNic hw hp))
  · exact RunService.cpu_frame log off

theorem ExecElfTick.advance (h : ExecElfTick i w e sig k c d o) (hw : valid w) :
    ExecAdvance w e sig b k c d o := by
  have tr := (ExecElfTick.secure h).kernel
  have fr : Frame Registry.PC.Journal.kept c.cpu.external d.cpu.external :=
    traceFrame tr (fun p v mem hp => h.1.1.2.1.2 p v mem (.inl hp))
      (fun _ hp => Direct.Inputs.stable hw (Registry.PC.Journal.kept_input hp))
  exact ⟨(ExecElfTick.strong h b).1.1,ExecElfTick.guarded h hw,fr.mono (fun _ => .inl),
    fr.mono (fun _ => .inr),h.1.1.2.2.1,tr.prior,tr.descriptors,h.1.1.2.2.2⟩

theorem execMapAdvance (h : MapTameTick w e sig b i va k c d o) (hw : valid w) :
    ExecAdvance w e sig b k c d o := by
  have u := h.vmLike hw
  exact ⟨u.checked,u.guarded,u.roles,u.files,u.skip,u.prior,u.tables,.ofEq u.mxcsr⟩

theorem execLeafAdvance (h : Direct.NetRun.DenialVisit.Leaf Registry.PC.Journal.kept w e sig k c d o) (hw : valid w) :
    ExecAdvance w e sig b k c d o := by
  have chk := Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw h
  have logged := h.1.1
  have ev : Direct.UserMap.ReloadEvent w e sig k c d o := .kernel logged.kernel
  exact ⟨chk.1.1.1,chk.2,logged.frame.mono (fun _ hp => .inl (.inl hp)),
    logged.frame.mono (fun _ hp => .inl (.inr hp)),h.1.2,ev.prior,ev.descriptors,
    .ofEq logged.mxcsr⟩

theorem ExecKernelVisit.advance (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (path : Span e sig (ExecAdvance w e sig b) t d l f)
    (sel : Selected w e i f) (data : DataKept d f)
    (head : Frame ExecHeader d.cpu.external f.cpu.external)
    (tables : Frame TableBytes d.cpu.external f.cpu.external) :
    ExecKernelVisit w e sig b i j a l f := by
  obtain ⟨cov,eq,_⟩ := path.traced v.state v.covered
  have desc := path.fold (fun _ z => UserRun.TableFrame d z) (Frame.refl _)
    fun _ _ _ _ old _ s => old.trans s.tables
  have mx := path.fold (fun _ z => FxState.ValidMXCSR z.cpu.MXCSR) v.conditions.mxcsr
    fun _ _ _ _ old _ s => s.mx old
  have prior := path.fold (fun u z => UserRun.Prior sig u z) v.conditions.prior
    fun _ _ _ _ _ _ s => s.prior
  have cond : UserRun.Conditions w sig l f :=
    ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨by rw [sel.kernel.ss]; rfl,by rw [sel.kernel.ss]; rfl,
      mx⟩,prior,desc.gdt v.conditions.gdt⟩
  have guarded := path.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s => s.guarded
  obtain ⟨dev,reg⟩ := v.common.device.guarded hb v.covered guarded
    (head.mono fun _ hp => .inr (.inr hp)) v.registered
  obtain ⟨owner,ch⟩ := v.common.channels
  have ch0 : ChannelState (traceWith e sig b) t owner := ⟨v.seen,v.common.roles,ch⟩
  have ch1 := ch0.framed v.state v.covered
    (path.map (Q := Registry.PC.protect (ExecAdvance w e sig b)) fun _ _ _ _ _ s => ⟨s,s.skip⟩)
    (fun s => ⟨s.roles,s.files⟩)
  have fixV := ProcessDescriptors.Fixed.framed v.common.fixed v.seen v.state v.covered
    (path.map (Q := Registry.PC.protect (ExecAdvance w e sig b)) fun _ _ _ _ _ s => ⟨s,s.skip⟩)
    (fun s => ⟨s.roles,s.files⟩)
  have rt := v.resources.tables.of_present tables sel.ready.present
  have layout : Frame DwordCompare.Write.layoutByte d.cpu.external f.cpu.external :=
    head.mono fun _ hp => .inl (by have := hp.bounds; unfold Window; omega)
  have io := v.resources.io.keep layout (fun p _ pres =>
    guarded.fold (fun _ z => (peek z.cpu.external p).isSome) pres
      fun _ _ _ _ old edge s => HighCert.replayPresent edge s.log p old)
  have dma := guarded.fold (fun _ z => FlowCert.DmaBacked z.cpu.external) v.resources.dma
    fun _ _ _ _ old edge s => RunService.replay_aperture edge s.log old
  have res := v.resources.keep (y := f) rt ⟨io,dma⟩ (head.mono fun _ hp => ExecHeader.resource hp)
  exact ⟨v.checked.trans (path.map fun _ _ _ _ _ s => s.checked),cov,eq,ch1.seen,sel,
    data.ordinary v.data,cond,⟨ch1.roles,⟨owner,ch1.channels⟩,rt.files,rt.balanced,rt.ends,
      v.common.tables.trans desc,sel.memory,dev,fixV⟩,reg,res⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
