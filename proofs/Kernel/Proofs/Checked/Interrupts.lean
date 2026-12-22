import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.NmiFrame

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

def NmiDeliveredAt (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState)
    (k : Nat) : Prop :=
  (traceWith env sig b₀ k).cpu.Event_Blocked.NMI_BLOCKED = false ∧
  (traceWith env sig b₀ (k + 1)).cpu.Event_Blocked.NMI_BLOCKED = true

def NmiOnStackAt (prof : InterruptProfile) (env : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (k : Nat) : Prop :=
  prof.nmiStack.contains (regRsp (traceWith env sig b₀ (k + 1)).cpu)

def InterruptMasking (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ k → interruptFlag (traceWith env sig b₀ k).cpu = 0#1

def NmiOnOwnStack (art : KernelArtifact) (prof : InterruptProfile) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ (k + 1) →
      NmiDeliveredAt env sig b₀ k →
      NmiOnStackAt prof env sig b₀ k

def NmiReturns (art : KernelArtifact) (prof : InterruptProfile) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    ∀ k : Nat, CoveredPrefix env sig b₀ (k + 1) →
      let s := traceWith env sig b₀
      let o := obsWith env sig b₀
      let b := s k
      let d := s (k + 1)
      NmiDeliveredAt env sig b₀ k →
      ∃ j : Nat, 0 < j ∧ j ≤ prof.maxNmiSteps ∧ CoveredPrefix env sig b₀ (k + j) ∧
        let c := s (k + j)
        CpuNicQuiet (o k) ∧ (o k).uartWrites = [] ∧
        CpuNoMmioReads w env (steppedWith env sig b₀ k) ∧
        ((storesAt env (steppedWith env sig b₀ k)).map Prod.fst).Perm (nmiFrameAddresses prof) ∧
        regRsp d.cpu = BitVec.ofNat 64 (prof.nmiStack.base.toNat + prof.nmiStack.size - 40) ∧
        d.cpu.RIP = KernelLinkMap.pinned.nmiIretqPc ∧
        NmiSavedFrameAt prof b.cpu d.cpu.external ∧
        (∀ t, k < t → t < k + j →
          storesAt env (steppedWith env sig b₀ t) = [] ∧
          CpuNicQuiet (o t) ∧ (o t).uartWrites = [] ∧
          CpuNoMmioReads w env (steppedWith env sig b₀ t)) ∧
        c.cpu.Event_Blocked.NMI_BLOCKED = false ∧
        ResumesAs b.cpu c.cpu ∧
        ∀ pa : BitVec 64,
          ¬ NmiFrameBytes prof pa →
          ¬ NicAsyncDmaMemory art w pa →
          PhysicalMemory.read c.cpu.external pa = PhysicalMemory.read b.cpu.external pa

def FiniteNmiProgress (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState),
    Booted art w env b₀ →
    (∃ N : Nat, ∀ k ≥ N, sig k ≠ some .nmi) →
    (∃ k : Nat, CoveredPrefix env sig b₀ k ∧
      (traceWith env sig b₀ k).cpu.CPL = 3 ∧
      art.layout.activeSlotOfCR3 (traceWith env sig b₀ k).cpu.CR3 = some 0) ∧
    ((∀ n, CoveredPrefix env sig b₀ n) → ∀ k : Nat,
      (∃ t, k ≤ t ∧
        (traceWith env sig b₀ t).cpu.CPL = 3 ∧
        (art.layout.activeSlotOfCR3 (traceWith env sig b₀ t).cpu.CR3).isSome) ∨
      (∀ horizon : Nat, ∃ t, horizon < t ∧
        (traceWith env sig b₀ t).cpu.CPL = 0 ∧
        (traceWith env sig b₀ t).cpu.RIP = art.idlePollRip))

end Kernel.Proofs.Checked
