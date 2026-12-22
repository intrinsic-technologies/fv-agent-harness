import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Checked.FirstUser
import Kernel.Proofs.Checked.Interrupts
import Kernel.Proofs.Checked.Tx
import Kernel.Spec.Guarantees.Transport
import Kernel.Spec.PinnedKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

namespace Transport
open Kernel.Spec.Guarantees.Transport

def protectedStep (env : PlatformEnv) (b : PlatformState) : Prop :=
  let region := c6iMetalLayout.slotRange 0
  (∀ p v, (p, v) ∈ storesAt env b → ¬ region.contains p) ∧
  (∀ c o, Kernel.Proofs.Checked.Platform.step env b = .next c o →
    AgreeOn region.contains c.cpu.external b.cpu.external) ∧
  ∀ m : Ram,
    SameBacking m b.cpu.external →
    AgreeOutside region.contains m b.cpu.external →
    StepResultAgreesOutside region.contains (Kernel.Proofs.Checked.Platform.step env b)
      (Kernel.Proofs.Checked.Platform.step env { b with cpu := { b.cpu with external := m } }) ∧
    ∃ a c, retiredMemory env b = some a ∧
      retiredMemory env { b with cpu := { b.cpu with external := m } } = some c ∧
      AgreeOutside region.contains a c

def stepObligation (lm : KernelLinkMap) (art : KernelArtifact) (w : InitialWorld)
    (env : PlatformEnv) (s : TraceStates) (o : TraceEvents)
    (t : Nat → PlatformState) (stores : Nat → List (BitVec 64 × UInt8)) (k : Nat)
    (covered : Nat → Prop) : Prop :=
  (FirstUser s k → initialTopology lm s k) ∧
  Kernel.Spec.Guarantees.Tx.txFramesCounterVal lm (s k) ≤ 1048576 ∧
  Kernel.Spec.Guarantees.Tx.txBytesCounterVal lm (s k) ≤ 1073741824 ∧
  emissions s o k ∧
  receiveCopy lm art s k stores covered ∧
  ((s k).cpu.CPL = 3 →
    (∃ i, active (s k) i ∧ procField lm (s k) i lm.procStateOff = 1 ∧
      userMappingsConfined (s k) i ∧
      ramReadU32 (s k).cpu.external lm.currentSlotAddr = i.val.toUInt32) ∧
    (active (s k) 0 → service lm s k ∧ notReplaced lm s k 0) ∧
    pipeChannelTopology lm s k ∧
    (∀ i, live lm (s k) i → (i.val < 3 → original lm s k i) ∧
      (procField lm (s k) i lm.procNetCapOff ≠ 0 → i = 0 ∧ original lm s k 0))) ∧
  ((∃ j ≤ k, (s j).cpu.CPL = 3) →
    (service lm s k ∧ (s k).cpu.CPL = 3) ∨
    (∃ j nr, request lm art s j k nr) ∨ blockedRetry lm art s k ∨
    (GapIndependent env (t k) (c6iMetalLayout.slotRange 0).contains ∧
      (covered (k + 1) → protectedStep env (t k)))) ∧
  (covered (k + 1) →
    Kernel.Spec.Guarantees.Tx.txFramesCounterVal lm (s k) ≤ Kernel.Spec.Guarantees.Tx.txFramesCounterVal lm (s (k + 1)) ∧
    Kernel.Spec.Guarantees.Tx.txBytesCounterVal lm (s k) ≤ Kernel.Spec.Guarantees.Tx.txBytesCounterVal lm (s (k + 1)) ∧
    Kernel.Proofs.Checked.Tx.authority lm art w s o k covered ∧
    (∀ e ∈ Kernel.Spec.Guarantees.Tx.txDoorbellWrites (o k), publication lm art w s o k e) ∧
    denial lm art s k covered ∧
    ((s k).cpu.CPL = 3 →
      Kernel.Spec.Guarantees.Tx.txFramesCounterVal lm (s (k + 1)) = Kernel.Spec.Guarantees.Tx.txFramesCounterVal lm (s k) ∧
      Kernel.Spec.Guarantees.Tx.txBytesCounterVal lm (s (k + 1)) = Kernel.Spec.Guarantees.Tx.txBytesCounterVal lm (s k) ∧
      CpuNicQuiet (o k) ∧ (o k).uartWrites = []) ∧
    ((∃ j ≤ k, (s j).cpu.CPL = 3) →
      ioStores lm art s k (stores k) ∧
      (∀ e ∈ (o k).mmioWrites, e.offset = Kernel.Spec.Ena.Reg.rxSqDb →
        (s k).cpu.RIP = lm.rxDoorbellPc ∧ ∃ j, request lm art s j k 35)))

end Transport

def NetworkTransportIsolation (art : KernelArtifact) (sig : SignalSchedule) : Prop :=
  let lm := KernelLinkMap.pinned
  art.layout = c6iMetalLayout ∧
  ∀ w env b, Booted art w env b →
    let s := traceWith env sig b
    let o := obsWith env sig b
    Kernel.Spec.Guarantees.Tx.txFramesCounterVal lm b = 0 ∧ Kernel.Spec.Guarantees.Tx.txBytesCounterVal lm b = 0 ∧
    ∀ k, CoveredPrefix env sig b k →
      Kernel.Proofs.Checked.Transport.stepObligation lm art w env s o (steppedWith env sig b)
        (fun n => storesAt env (steppedWith env sig b n)) k (CoveredPrefix env sig b)

def selectedNetworkTransportIsolation : Prop :=
  ∀ sig : SignalSchedule, NetworkTransportIsolation Kernel.Proofs.selectedKernel sig

end Kernel.Proofs.Checked
