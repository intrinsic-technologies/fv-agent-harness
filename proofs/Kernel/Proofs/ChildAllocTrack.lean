import Kernel.Proofs.SysTransitionKernelPark
import Kernel.Proofs.UserCopyDescriptorsBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.VisitDescriptor
open SlotModel.FsRun.FamilyFiles.VisitStatPath (PhysKeepF)
open RunGuardCold.Fresh.VisitRead (BodyCode)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Keep (a : Addr) : Prop := PhysKeepF a ∨ FsRun.PipeArea a

omit [Kernel.Proofs.NetworkConfig] in
theorem Keep.kstack (a : Addr) (h : Keep a) : ¬ SlotModel.StackCopy.KStack a := by
  rcases h with h | h
  · exact PhysKeepF.kstack a h
  unfold FsRun.PipeArea at h
  unfold SlotModel.StackCopy.KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Keep.lt32 (a : Addr) (h : Keep a) : a.toNat < 2^32 := by
  rcases h with h | h
  · exact PhysKeepF.lt32 _ h
  unfold FsRun.PipeArea at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem outs (k : Nat) (hk : k < (8 : Addr).toNat) :
    ¬ Keep ((0x123fed8 : Addr) + bump k) := by
  rintro (old | body)
  · exact PF.outs_physF k hk old
  unfold FsRun.PipeArea at body
  have hk8 : k < 8 := by simpa using hk
  have := SlotModel.FsRun.Pipe2.outs_nat k hk8
  omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h a c : PlatformState} {n l t : Nat} {i : Fin 16} {o : StepObs}
  {J : Addr → UInt8 → Prop} {C : Prop} {Q : View → Prop}

theorem narrow (s : BodyCode C Keep J w e sig t a c o) :
    BodyCode C PhysKeepF J w e sig t a c o := by
  obtain ⟨⟨ctl,⟨⟨⟨stores,mx⟩,reads⟩,slot⟩,rx⟩,skip⟩ := s
  exact ⟨⟨ctl,⟨⟨⟨fun p v mem hp => stores p v mem (.inl hp),mx⟩,reads⟩,slot⟩,rx⟩,skip⟩

theorem physical {C : Prop} {J : Addr → UInt8 → Prop} {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {k : Nat} {a c : PlatformState} {o : StepObs}
    (s : BodyCode C Keep J w e sig k a c o) :
    BodyCode C PhysKeep J w e sig k a c o :=
  Pipe2Physical.codeDown (narrow s)

omit [Kernel.Proofs.NetworkConfig] in
theorem keep_nmi (q : Addr) (hq : Keep q) : ¬ NmiFrameBytes awsInterruptProfile q := by
  rcases hq with (hp | hp) | body
  · exact PhysKeep.nmi hp
  · have r : 0x62a9c0 ≤ q.toNat ∧ q.toNat < 0x62a9c0 + 22 := hp
    rw [InterruptFrame.inside]
    omega
  · unfold FsRun.PipeArea at body
    rw [InterruptFrame.inside]
    omega

theorem trapArea {D : Addr → Prop}
    (step : SlotModel.HighCert.TrapSecure D J w e sig t a c o) (hw : valid w)
    (avoid : StoresAvoid FsRun.PipeArea e sig t a) :
    Frame FsRun.PipeArea a.cpu.external c.cpu.external := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  refine fr.trans (device_frame_on step.edge ret step.dma (SlotModel.SysTransition.trap_bar step) ?_)
  intro p hp
  unfold FsRun.PipeArea at hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
copy_replay Kernel.Proofs.Direct.ChildAlloc.Track [
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF =>
    Kernel.Proofs.Direct.ChildAlloc.Keep,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF.kstack =>
    Kernel.Proofs.Direct.ChildAlloc.Keep.kstack,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF.lt32 =>
    Kernel.Proofs.Direct.ChildAlloc.Keep.lt32,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.outs_physF =>
    Kernel.Proofs.Direct.ChildAlloc.outs,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.codeDown =>
    Kernel.Proofs.Direct.ChildAlloc.physical
] in
  Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.copyReturnSF
  Kernel.Proofs.CopyPipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pairedWeakF

def Tame (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :
    Check := fun t a c o => Pipe2Physical.TameW w e sig b t a c o ∧
      Frame FsRun.PipeArea a.cpu.external c.cpu.external

theorem pipe2TrackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (track : ∀ {C : Prop}, (C → i ≠ 0) →
      SlotModel.HighCert.ATrackUS (CopyGuard.Entry i) w C Keep (fun _ => False)
        (SlotModel.UserCopy.Bulk.slotStores true i) n (view h) Q) :
    CopyGuard.Caller.SlotCost i e sig (Tame w e sig b) n l h (fun l2 c =>
      RunGuardCold.Fresh.SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  have code := ATrackUS.trapCodeS (e := e) (sig := sig) (track (C := i ≠ 0) id)
  have planb := followCodeUK (I := fun _ _ => True) (i := l) code (SlotModel.Trap.handler (sig := sig) he)
    ready (.inl kc.segments) (.refl _) (.refl _)
    (SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p keep_nmi) kc.cs (CopyGuard.Caller.trap (SlotModel.Trap.handler he))
  have paired :=
    Track.Kernel.Proofs.CopyPipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pairedWeakF
      b planb hm root hw slotStores_dma (slotStores_nic hw)
  refine ((CopyGuard.Caller.PlanCost.history paired).map (Q := Tame w e sig b)
    fun _ _ _ _ _ hit => ⟨⟨.inr (.inr hit.2.1),i,_,narrow hit.1,hit.2.1,slotStores_dma,
      slotStores_nic hw,hit.2.2⟩,trapArea (CodeCheck.control hit.1).1 hw
        (fun p v mem hp => (CodeCheck.check hit.1).1.1.1.1 p v mem (.inr hp))⟩).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨_,res2⟩,kc2⟩⟩
  exact RunGuardCold.Fresh.SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2.1))
    (body.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan body fun hit => (CodeCheck.check hit.1).1.1.1.2) res2 kc2

theorem pipe2StackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : SlotModel.StackCopy.SCertU n (view h) Q) :
    CopyGuard.Caller.SlotCost i e sig (Tame w e sig b) n l h (fun l2 c =>
      RunGuardCold.Fresh.SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) :=
  pipe2TrackSeg (i := i) he hw ready kc hm root fun _ =>
    SlotModel.HighCert.ATrackUS.ofStack cert Keep.kstack

end Kernel.Proofs.Direct.ChildAlloc
