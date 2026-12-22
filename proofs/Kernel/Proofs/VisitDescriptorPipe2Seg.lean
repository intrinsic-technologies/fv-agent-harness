import Kernel.Proofs.VisitDescriptorPipe2Tame
import Kernel.Proofs.FsSyscallPipe2Head
import Kernel.Proofs.VisitReadFreshAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd EndAtW WideTick)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
open Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead (BodyCode)
open SlotModel.FsRecovery.Close (ReleaseP ReleaseAll UsedBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def TameEv (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => ∃ (i : Fin 16) (J : Addr → UInt8 → Prop),
    BodyCode (i ≠ 0) SysTransition.PhysKeep J w e sig t x y o ∧
    StrongParkTick w e sig b t x y o ∧
    (∀ p v, J p v → ¬ Direct.HighCert.Dma p) ∧ (∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) ∧
    (i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 x.cpu.CR3 = some v → v = 0)

def TameW (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => RunGuardCold.Fresh.Tick w e sig b t x y o ∧ TameEv w e sig b t x y o

def PhysEv (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun t x y o => (∃ P, Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf P w e sig t x y o) ∨ TameEv w e sig b t x y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c d : PlatformState} {l l1 l2 t : Nat} {i : Fin 16} {U : Fin 4 → Prop} {o : StepObs}

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh

namespace Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
open Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead (BodyCode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {n l m : Nat} {i : Fin 16} {Q : View → Prop}
  {J : Addr → UInt8 → Prop} {R : Resume.Post}

theorem pairedWeak (base : PlatformState)
    (path : Resume.PlanCost e sig (BodyCode (i ≠ 0) PhysKeep J w e sig) m l h R)
    (hm : restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t u v o =>
      BodyCode (i ≠ 0) PhysKeep J w e sig t u v o ∧ (StrongParkTick w e sig base t u v o ∧
        (i = 0 → ∀ s : Fin 16, c6iMetalLayout.activeSlotOfCR3 u.cpu.CR3 = some s → s = 0)))
      m l h R := by
  have carry := costCarry (X := fun t u _ _ => ReadsAt e sig t u ∧
      (i = 0 → ∀ s : Fin 16, c6iMetalLayout.activeSlotOfCR3 u.cpu.CR3 = some s → s = 0))
    (H := fun _ u => i = 0 → ∀ s : Fin 16, c6iMetalLayout.activeSlotOfCR3 u.cpu.CR3 = some s → s = 0)
    path root (by
      intro t u v obs _ hit cr
      have same : v.cpu.CR3 = u.cpu.CR3 := (CodeCheck.control hit).1.kept.root
      refine ⟨⟨?_,cr⟩,fun z s act => cr z s (by rw [← same]; exact act)⟩
      by_cases z : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise u (sig t)).root] at active
        exact cr z slot active
      exact (CodeCheck.check hit).1.1.2 z)
  have pair := PipeEffects.pairedPlan base carry
    (fun hit => ⟨⟨CodeCheck.control hit.1,(CodeCheck.check hit.1).1.1.1,
      fun _ => hit.2.1⟩,CodeCheck.skip hit.1⟩) hm hw dma nic
  exact (pair.map fun _ _ _ _ _ hit => ⟨hit.1.1,hit.2,hit.1.2.2⟩).weaken fun out => out.1.2.2.1

theorem pipe2TrackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (track : ∀ {C : Prop}, (C → i ≠ 0) → SlotModel.HighCert.ATrackS w C PhysKeep (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) n (view h) Q) :
    Resume.PlanCost e sig (TameW w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) := by
  have code := ATrackS.trapCodeS (e := e) (sig := sig) (track (C := i ≠ 0) id)
  have planb := followCodeXK (I := fun _ _ => True) (i := l) code (Trap.handler (sig := sig) he)
    ready (.inl kc.segments) (.refl _) (.refl _)
    (SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => TameKcS.pause p fun _ hp => PhysKeep.nmi hp) kc.cs
  have paired := pairedWeak b planb hm root hw slotStores_dma (slotStores_nic hw)
  refine (paired.history.map (Q := TameW w e sig b) fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.2.1),i,_,hit.1,hit.2.1,slotStores_dma,slotStores_nic hw,hit.2.2⟩).weaken ?_
  rintro l2 c2 ⟨body,_,⟨⟨_,res2⟩,kc2⟩⟩
  exact SegEnd.ofTrap kc (body.map fun _ _ _ _ _ hit => .inr (.inr hit.2.1))
    (body.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan body fun hit => (CodeCheck.check hit.1).1.1.1.2) res2 kc2

theorem pipe2StackSeg (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (ready : SlotModel.HighCert.Ready w e h) (kc : SlotModel.KernelState h)
    (hm : Direct.restricted w h.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 h.cpu.CR3 = some v → v = 0)
    (cert : SlotModel.StackCopy.SCertX n (view h) Q) :
    Resume.PlanCost e sig (TameW w e sig b) n l h (fun l2 c => SegEnd w e sig b l h l2 c ∧
      ∃ z, Q z ∧ Frame Inputs z.ram (view c).ram ∧ (view c).pc = z.pc ∧ (view c).regs = z.regs) :=
  pipe2TrackSeg (i := i) he hw ready kc hm root fun _ =>
    SlotModel.HighCert.ATrackS.ofStack cert phys_kstack

end Kernel.Proofs.Direct.SlotModel.VisitDescriptor.Fresh
