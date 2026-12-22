import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.VisitReadFreshLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l n m t nr : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
  {J : Addr → UInt8 → Prop} {R : Resume.Post} {x y : View} {C : Prop}

private theorem fileBodyWith {K : Addr → Prop} (base : PlatformState)
    (keep : ∀ p, NonRow ParkKeep p → K p)
    (path : ProcessFiles.Ordinary.Cost e sig (BodyCode (i ≠ 0) K J w e sig) m l h R)
    (hm : restricted w h.cpu.external) (root : h.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PrefixPlan e sig (ProcessFiles.Prior (Tick w e sig base)) l h (fun t c =>
      Span e sig (Tick w e sig base) l h t c ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) l h t c ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧ R t c) := by
  have carry := costCarry (X := fun t u _ _ => ReadsAt e sig t u)
    (H := fun _ u => u.cpu.CR3 = c6iMetalLayout.slotPml4 i) path root (by
      intro t u v obs _ hit cr
      refine ⟨?_,(CodeCheck.control hit.1).1.kept.root.trans cr⟩
      by_cases z : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise u (sig t)).root,cr,Direct.Schedule.active_slot] at active
        exact (Option.some.inj active).symm.trans z
      exact (CodeCheck.check hit.1).1.1.2 z)
  have pair := PipeEffects.pairedRows base carry
    (fun hit => ⟨⟨CodeCheck.control hit.1.1,
      ⟨fun q v mem hp => (CodeCheck.check hit.1.1).1.1.1.1 q v mem (keep q hp),
        (CodeCheck.check hit.1.1).1.1.1.2⟩,
      fun _ => hit.2⟩,CodeCheck.skip hit.1.1⟩) hm hw dma nic
  apply (pair.history.toPrefix.map (Q := ProcessFiles.Prior (Tick w e sig base))
    (fun _ _ _ _ _ hit => ⟨.inr (.inr hit.2), (CodeCheck.control hit.1.1.1).1.priv.1,hit.1.1.2⟩)).weaken
  rintro t c ⟨body,_,res⟩
  exact ⟨body.map (fun _ _ _ _ _ s => .inr (.inr s.2)),
    body.map (fun _ _ _ _ _ s => (CodeCheck.control s.1.1.1).1),
    mxcsrSpan body (fun s => (CodeCheck.check s.1.1.1).1.1.1.2),res.1.2.2.1⟩

theorem fileBody (base : PlatformState)
    (path : ProcessFiles.Ordinary.Cost e sig (BodyCode (i ≠ 0) PhysKeep J w e sig) m l h R)
    (hm : restricted w h.cpu.external) (root : h.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PrefixPlan e sig (ProcessFiles.Prior (Tick w e sig base)) l h (fun t c =>
      Span e sig (Tick w e sig base) l h t c ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) l h t c ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧ R t c) :=
  fileBodyWith base (fun _ hp => (NonRow.phys hp).1) path hm root hw dma nic

theorem fileBodyRows (base : PlatformState)
    (path : ProcessFiles.Ordinary.Cost e sig (BodyCode (i ≠ 0) (NonRow PhysKeep) J w e sig) m l h R)
    (hm : restricted w h.cpu.external) (root : h.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PrefixPlan e sig (ProcessFiles.Prior (Tick w e sig base)) l h (fun t c =>
      Span e sig (Tick w e sig base) l h t c ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) l h t c ∧
      (FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧ R t c) :=
  fileBodyWith base (fun _ hp => NonRow.phys hp) path hm root hw dma nic

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
