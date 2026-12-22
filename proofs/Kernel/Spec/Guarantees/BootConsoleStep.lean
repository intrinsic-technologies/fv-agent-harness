import Kernel.Spec.Guarantees.Definitions
import Kernel.Spec.Guarantees.NicStatus

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

def uartStatusPoll (x y : PlatformState) : Bool :=
  let lm := KernelLinkMap.pinned
  x.cpu.CPL == 0 && x.cpu.RIP == lm.uartStatusPollPc && y.cpu.RIP == lm.uartStatusPollNextPc

/-- `mask` `0x40` is TEMT and `0x20` is THRE in the UART line-status register (`LSR`). -/
def uartReadyFor (e : PlatformEnv) (state : TraceStates) (obs : TraceEvents)
    (n : Nat) (mask : UInt8) : Prop :=
  ∃ j < n, uartStatusPoll (state j) (state (j + 1)) = true ∧
    regRdx (state j).cpu = Uart.page.base + 5#64 ∧
    (regRdi (state j).cpu).toNat % 256 = mask.toNat ∧
    let status := e.uartStatus (state j).stepNum
    status ≠ 0xff ∧ status &&& mask ≠ 0 ∧
      (∀ k, j ≤ k → k < n → (obs k).uartWrites = [])

def BootConsoleStep (d : Destination) (w : InitialWorld) (env : PlatformEnv)
    (state : TraceStates) (obs : TraceEvents) (n : Nat) (nextCovered : Prop) : Prop :=
  let lm := KernelLinkMap.pinned
  let writes := prefixEvents (fun k => (obs k).uartWrites) n
  (nextCovered → (obs n).uartWrites ≠ [] →
    (state n).cpu.CPL = 0 ∧ ∀ j ≤ n, (state j).cpu.CPL ≠ 3) ∧
  (writes ≠ [] → ∃ j < n, ∃ hv online count,
    (state j).cpu.RIP = lm.bootReportEntryPc ∧ (state j).cpu.CPL = 0 ∧
    count = (ramReadU16 (state j).cpu.external lm.adminCountAddr).toNat ∧ count ≤ 11 ∧
    PublishedStatus state obs j online ∧
    (∀ s : X86.State Ram, ∀ subleaf, ∃ regs,
      (env.staticBindings.processor.cpuidBinding.call 1 subleaf).run s = (.ok regs, s) ∧
      regs.2.2.1.getLsbD 31 = hv) ∧
    writes.IsPrefix (bootReport d w.deviceMac hv online count)) ∧
  (nextCovered → writes = [] → (obs n).uartWrites ≠ [] → uartReadyFor env state obs n 0x40) ∧
  (nextCovered → ∀ u ∈ (obs n).uartWrites, u.transmits = true →
    (obs n).uartWrites = [u] ∧ (state n).cpu.RIP = lm.uartTxWritePc ∧
    uartReadyFor env state obs n 0x20)

end Kernel.Spec.Guarantees.Definitions
