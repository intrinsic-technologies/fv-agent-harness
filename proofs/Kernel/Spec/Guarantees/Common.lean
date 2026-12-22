import Kernel.Spec.Statement
import Kernel.Spec.Execution

/-!
Target: AWS `c6i.metal`, 256 GiB, ENA. Threat model: the hardware provider does not tamper with
the processor and does not read or modify memory except through `Platform.step`. Observers see
only `StepObs`, never raw RAM. The provider and network peers control incoming frames, hardware
timing and interrupts/NMIs. Halting or resetting the machine externally is outside any theorem.
-/

namespace Kernel.Spec.Guarantees

open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement

def Booted (art : KernelArtifact) (w : InitialWorld) (env : PlatformEnv)
    (b₀ : PlatformState) : Prop :=
  w.ValidFor art.layout art.netCfg ∧
  EnvValid art.layout env ∧
  bootState art w env = some b₀

def NicMemory (art : KernelArtifact) (w : InitialWorld) (pa : BitVec 64) : Prop :=
  art.layout.nicDma.contains pa ∨
  (⟨w.nicMmioBase, enaBarSize⟩ : PhysRange).contains pa

/-- ENA writes asynchronously only here; the device model does not enforce this. On real
`c6i.metal`, `ACQ_TAIL` (`+0x30`) is never updated by ENA and reads `0` on direct BAR0 access. -/
def NicAsyncDmaMemory (art : KernelArtifact) (_w : InitialWorld) (pa : BitVec 64) : Prop :=
  art.layout.nicDma.contains pa

theorem nicAsyncDmaMemory_subset_nicMemory {art : KernelArtifact} {w : InitialWorld}
    (_hw : ValidNicMmioBase w.nicMmioBase) {pa : BitVec 64}
    (h : NicAsyncDmaMemory art w pa) : NicMemory art w pa :=
  .inl h

def UartMemory (pa : BitVec 64) : Prop :=
  Uart.page.contains pa

def MmioMemory (w : InitialWorld) (pa : BitVec 64) : Prop :=
  (⟨w.nicMmioBase, enaBarSize⟩ : PhysRange).contains pa ∨ UartMemory pa

def CpuNoMmioReads (w : InitialWorld) (env : PlatformEnv) (b : PlatformState) : Prop :=
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  ∃ cpu₁ uw₁,
    Uart.runCpu b.cpu (env.uartStatus b.stepNum) = (some (.next cpu₁), uw₁) ∧
    ∀ (st : UInt8) (other : Ram),
      SameBacking other b.cpu.external →
      AgreeOutside (MmioMemory w) other b.cpu.external →
      ∃ cpu₂,
        Uart.runCpu { b.cpu with external := other } st = (some (.next cpu₂), uw₁) ∧
        { cpu₁ with external := cpu₂.external } = cpu₂ ∧
        AgreeOutside (MmioMemory w) cpu₁.external cpu₂.external ∧
        AgreeOn (MmioMemory w) cpu₂.external other

def DeclaredMemory (art : KernelArtifact) (w : InitialWorld) (pa : BitVec 64) : Prop :=
  art.layout.kernelCode.contains pa ∨
  art.layout.bootTables.contains pa ∨
  art.layout.pageTables.contains pa ∨
  art.layout.ramfsPool.contains pa ∨
  (∃ i : Fin 16, (art.layout.slotRange i).contains pa) ∨
  NicMemory art w pa ∨ UartMemory pa

/-- The processor writes these bytes on a trap from ring 3; `kernelStackTop` is `RSP0` and
`debugStackTop` is `IST1`. -/
def TrapFrameBytes (L : LayoutConfig) (pa : BitVec 64) : Prop :=
  (⟨kernelStackTop L - 48#64, 48⟩ : PhysRange).contains pa ∨
  (⟨debugStackTop L - 48#64, 48⟩ : PhysRange).contains pa

/-- GDT at `+0`, IDT at `+0x1000`, and TSS + 8 KiB+1 IOPB at `+0x2000`, `0x4069` bytes in total. -/
def DescriptorTables (L : LayoutConfig) : PhysRange :=
  ⟨L.bootTables.base, 0x4069⟩

def KernelStacks (L : LayoutConfig) (pa : BitVec 64) : Prop :=
  L.bootTables.contains pa ∧ ¬ (DescriptorTables L).contains pa

def HiddenSlotData (art : KernelArtifact) (i : Fin 16) (pa : BitVec 64) : Prop :=
  art.layout.kernelCode.contains pa ∨
  KernelStacks art.layout pa ∨
  art.layout.ramfsPool.contains pa ∨
  ∃ j : Fin 16, j ≠ i ∧ (art.layout.slotRange j).contains pa

def OtherSlotsPageTables (art : KernelArtifact) (i : Fin 16) (pa : BitVec 64) : Prop :=
  ∃ j : Fin 16, j ≠ i ∧ (art.layout.slotTables j).contains pa

def HiddenFromSlot (art : KernelArtifact) (i : Fin 16) (pa : BitVec 64) : Prop :=
  HiddenSlotData art i pa ∨ OtherSlotsPageTables art i pa

def interruptFlag (s : X86.State Ram) : BitVec 1 :=
  BitVec.extractLsb' 9 1 s.RFLAGS

def SystemRegistersEq (s s' : X86.State Ram) : Prop :=
  s'.CR0 = s.CR0 ∧ s'.CR3 = s.CR3 ∧ s'.CR4 = s.CR4 ∧ s'.XCR0 = s.XCR0 ∧
  s'.IA32_EFER = s.IA32_EFER ∧ s'.IA32_STAR = s.IA32_STAR ∧
  s'.IA32_LSTAR = s.IA32_LSTAR ∧ s'.IA32_FMASK = s.IA32_FMASK ∧
  s'.GDTR = s.GDTR ∧ s'.IDTR = s.IDTR ∧ s'.TR = s.TR ∧ s'.LDTR = s.LDTR ∧
  s'.DR7 = s.DR7

def KernelGate (art : KernelArtifact) (rip : BitVec 64) : Prop :=
  rip = art.lstarRip ∨ ∃ v : Fin 32, rip = art.idtEntries v

abbrev TraceStates := Nat → PlatformState
abbrev TraceEvents := Nat → StepObs

def prefixEvents {α : Type} (f : Nat → List α) (n : Nat) : List α :=
  (List.range n).flatMap f

def prefixEventCount {α : Type} (f : Nat → List α) (n : Nat) : Nat :=
  (prefixEvents f n).length

/-- Stores of the same value are recorded. This log never enters `StepObs`. -/
def storesAt (env : PlatformEnv) (s : PlatformState) : List (BitVec 64 × UInt8) :=
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings s.tsc
  Uart.stores s.cpu (env.uartStatus s.stepNum)

def GapIndependent (env : PlatformEnv) (b : PlatformState) (region : BitVec 64 → Prop) : Prop :=
  ∀ m : Ram, SameBacking m b.cpu.external → AgreeOutside region m b.cpu.external →
    (UserGap env b ↔ UserGap env { b with cpu := { b.cpu with external := m } })

def FirstUser (state : TraceStates) (n : Nat) : Prop :=
  (state n).cpu.CPL = 3 ∧ ∀ j < n, (state j).cpu.CPL ≠ 3

theorem FirstUser.covered {env : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {n : Nat}
    (h : FirstUser (traceWith env sig b) n) : CoveredPrefix env sig b n :=
  fun j hj hg => h.2 j hj (gap_at_user hg)

theorem FirstUser.unique {state : TraceStates} {m n : Nat}
    (hm : FirstUser state m) (hn : FirstUser state n) : m = n := by
  by_cases hlt : m < n
  · exact False.elim (hn.2 m hlt hm.1)
  · by_cases hgt : n < m
    · exact False.elim (hm.2 n hgt hn.1)
    · omega

end Kernel.Spec.Guarantees
