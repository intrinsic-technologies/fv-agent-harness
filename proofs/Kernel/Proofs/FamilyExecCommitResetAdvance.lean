import Kernel.Proofs.FamilyExecCommitResetFrame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (fieldAddr field_load field_nat lm)
open Direct.UserAlloc (BrkBounds brkArea)
open Assembly.Slice (UserResources)
open Kernel.Proofs.Registry (ChannelState)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d f : PlatformState} {j l t : Nat} {m r : Ram}

def ExecBreaks (m r : Ram) : Prop :=
  ∀ v : Fin 16, Frame (brkArea v) m r ∨ BrkBounds r v

theorem execResetResources (old : UserResources w d)
    (rt : Direct.FsRun.RuntimeTables w f.cpu.external)
    (io : DwordCompare.Write.Resources f.cpu.external) (dma : FlowCert.DmaBacked f.cpu.external)
    (fr : Frame ExecResetBase d.cpu.external f.cpu.external)
    (brk : ExecBreaks d.cpu.external f.cpu.external) : UserResources w f := by
  have prior (v : Fin 16) (live : Transport.live lm f v) : Transport.live lm d v := by
    have state : memLoad f.cpu.external (fieldAddr v 688) 32 =
        memLoad d.cpu.external (fieldAddr v 688) 32 := by
      apply fr.load
      unfold Inside
      rw [field_nat v (by decide)]
      refine ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨v,.inl ?_⟩)⟩
      unfold Window
      omega
    have eq : Transport.procField lm f v lm.procStateOff =
        Transport.procField lm d v lm.procStateOff :=
      UInt32.toBitVec_inj.mp ((field_load f v (off := 688) (by decide)).symm.trans
        (state.trans (field_load d v (by decide))))
    unfold Transport.live at live
    rw [eq] at live
    exact live
  refine old.transfer rt io (fr.mono fun _ hp => .inl (by unfold Window at hp ⊢; omega)) dma ?_ ?_
  · intro v live
    refine .inl ⟨prior v live,?_⟩
    apply fr.load
    unfold Inside
    rw [field_nat v (by decide)]
    exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨v,.inr ⟨lo,hi⟩⟩)⟩
  · intro v live
    exact (brk v).elim (old.brk v (prior v live)).frame id

variable [Kernel.Proofs.NetworkConfig]

theorem ExecKernelVisit.resetAdvance (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (path : Span e sig (ExecAdvance w e sig b) t d l f)
    (sel : Selected w e i f) (data : DataKept d f)
    (fr : Frame ExecResetBase d.cpu.external f.cpu.external)
    (brk : ExecBreaks d.cpu.external f.cpu.external) :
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
    (fr.mono fun _ hp => .inr (.inr (.inl hp))) v.registered
  obtain ⟨owner,ch⟩ := v.common.channels
  have ch0 : ChannelState (traceWith e sig b) t owner := ⟨v.seen,v.common.roles,ch⟩
  have ch1 := ch0.framed v.state v.covered
    (path.map (Q := Registry.PC.protect (ExecAdvance w e sig b)) fun _ _ _ _ _ s => ⟨s,s.skip⟩)
    (fun s => ⟨s.roles,s.files⟩)
  have fixV := ProcessDescriptors.Fixed.framed v.common.fixed v.seen v.state v.covered
    (path.map (Q := Registry.PC.protect (ExecAdvance w e sig b)) fun _ _ _ _ _ s => ⟨s,s.skip⟩)
    (fun s => ⟨s.roles,s.files⟩)
  have tables : Frame Direct.FsRun.TableBytes d.cpu.external f.cpu.external :=
    fr.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have rt := v.resources.tables.of_present tables sel.ready.present
  have layout : Frame DwordCompare.Write.layoutByte d.cpu.external f.cpu.external :=
    fr.mono fun _ hp => .inl (by have := hp.bounds; unfold Window; omega)
  have io := v.resources.io.keep layout (fun p _ pres =>
    guarded.fold (fun _ z => (peek z.cpu.external p).isSome) pres
      fun _ _ _ _ old edge s => HighCert.replayPresent edge s.log p old)
  have dma := guarded.fold (fun _ z => FlowCert.DmaBacked z.cpu.external) v.resources.dma
    fun _ _ _ _ old edge s => RunService.replay_aperture edge s.log old
  exact ⟨v.checked.trans (path.map fun _ _ _ _ _ s => s.checked),cov,eq,ch1.seen,sel,
    data.ordinary v.data,cond,⟨ch1.roles,⟨owner,ch1.channels⟩,rt.files,rt.balanced,rt.ends,
      v.common.tables.trans desc,sel.memory,dev,fixV⟩,reg,execResetResources v.resources rt io dma fr brk⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
