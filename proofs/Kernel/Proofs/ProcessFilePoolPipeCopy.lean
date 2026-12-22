import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.VisitDescriptorPipe2PhysicalSeg
import Kernel.Proofs.ProcessOutsideRoute
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Pipe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.FsRun.FamilyFiles.VisitStatPath (PhysKeepF)
open SlotModel.SysTransition
open SlotModel.VisitDescriptor
open RunGuardCold.Fresh.VisitRead (BodyCode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def Keep (p : Addr) : Prop := PhysKeepF p ∨ FsRun.TableBytes p

omit [Kernel.Proofs.NetworkConfig] in
theorem stack (p : Addr) (hp : Keep p) : ¬ SlotModel.StackCopy.KStack p := by
  rcases hp with old | file
  · exact PhysKeepF.kstack p old
  have := file.records.2
  unfold SlotModel.StackCopy.KStack
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem low (p : Addr) (hp : Keep p) : p.toNat < 2^32 := by
  rcases hp with old | file
  · exact PhysKeepF.lt32 p old
  have := file.records.2
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem outs (k : Nat) (hk : k < (8 : Addr).toNat) :
    ¬ Keep ((0x123fed8 : Addr) + bump k) := by
  rintro (old | file)
  · exact PF.outs_physF k hk old
  have := SlotModel.FsRun.Pipe2.outs_nat k (by simpa using hk)
  have := file.records.2
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem nmi (p : Addr) (hp : Keep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  rcases hp with (phys | filter) | file
  · exact PhysKeep.nmi phys
  · change Window 0x62a9c0 22 _ at filter
    unfold Window at filter
    rw [InterruptFrame.inside]
    omega
  have := file.records.2
  rw [InterruptFrame.inside]
  omega

variable {C : Prop} {J : Addr → UInt8 → Prop} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {k : Nat} {a c : PlatformState} {o : StepObs}

theorem original (s : BodyCode C Keep J w e sig k a c o) :
    BodyCode C PhysKeepF J w e sig k a c o := by
  obtain ⟨⟨ctl,⟨⟨⟨stores,mx⟩,reads⟩,slot⟩,rx⟩,skip⟩ := s
  exact ⟨⟨ctl,⟨⟨⟨fun p v mem hp => stores p v mem (.inl hp),mx⟩,reads⟩,slot⟩,rx⟩,skip⟩

theorem codeDown (s : BodyCode C Keep J w e sig k a c o) :
    BodyCode C PhysKeep J w e sig k a c o :=
  Pipe2Physical.codeDown (original s)

theorem frame (hw : valid w) (hit : BodyCode C Keep J w e sig k a c o) :
    Frame FsRun.TableBytes a.cpu.external c.cpu.external := by
  have step := (CodeCheck.control hit).1
  have avoid : StoresAvoid FsRun.TableBytes e sig k a :=
    fun p v mem hp => (CodeCheck.check hit).1.1.1.1 p v mem (.inr hp)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
  refine fr.trans (device_frame_on step.edge ret step.dma (trap_bar step) ?_)
  intro p hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  have := hp.records.2
  omega

end Kernel.Proofs.Direct.ProcessFilePool.Pipe

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.FilePoolPipeCopy [
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF =>
    Kernel.Proofs.Direct.ProcessFilePool.Pipe.Keep,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF.kstack =>
    Kernel.Proofs.Direct.ProcessFilePool.Pipe.stack,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.PhysKeepF.lt32 =>
    Kernel.Proofs.Direct.ProcessFilePool.Pipe.low,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.outs_physF =>
    Kernel.Proofs.Direct.ProcessFilePool.Pipe.outs,
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.codeDown =>
    Kernel.Proofs.Direct.ProcessFilePool.Pipe.codeDown
] in Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.copyReturnSF
  Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pairedWeakF

namespace Kernel.Proofs.Direct.ProcessFilePool.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open SlotModel.VisitDescriptor
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l : Nat} {i : Fin 16} {Q : View → Prop}

abbrev Copy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t a c o => Pipe2Physical.TameW w e sig b t a c o ∧
    a.cpu.CPL = 0 ∧ Frame FsRun.TableBytes a.cpu.external c.cpu.external

theorem track (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : ∀ {C : Prop}, (C → i ≠ 0) → SlotModel.HighCert.ATrackS w C Keep (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view h) Q) :
    Resume.PlanCost e sig (Copy w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  have code := ATrackS.trapCodeS (e := e) (sig := sig) (cert (C := i ≠ 0) id)
  have plan := followCodeXK (I := fun _ _ => True) (i := l) code (SlotModel.Trap.handler (sig := sig) he)
    ready (.inl kc.segments) (.refl _) (.refl _)
    (SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p nmi) kc.cs
  have paired := Kernel.Proofs.FilePoolPipeCopy.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Pipe2Physical.pairedWeakF
    b plan hm root hw slotStores_dma (slotStores_nic hw)
  refine (paired.history.map (Q := Copy w e sig b) fun _ _ _ _ _ hit =>
    ⟨⟨.inr (.inr hit.2.1),i,_,original hit.1,hit.2.1,slotStores_dma,slotStores_nic hw,hit.2.2⟩,
      (CodeCheck.control hit.1).1.priv.1,frame hw hit.1⟩).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨_,res2⟩,kc2⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2.1))
    (body.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan body fun hit => (CodeCheck.check hit.1).1.1.1.2) res2 kc2

theorem stackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : SlotModel.StackCopy.SCertX n (view h) Q) :
    Resume.PlanCost e sig (Copy w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) :=
  track (i := i) he hw ready kc hm root fun _ =>
    SlotModel.HighCert.ATrackS.ofStack cert stack

end Kernel.Proofs.Direct.ProcessFilePool.Pipe
