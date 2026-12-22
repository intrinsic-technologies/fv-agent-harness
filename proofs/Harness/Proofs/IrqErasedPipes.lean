import Harness.Proofs.MultiTurnReplay
import Harness.Proofs.IrqPipe
import Harness.Proofs.IrqFiniteSimulation
import Harness.Proofs.IrqErasedView
import Harness.Proofs.IrqMaskedPrefix
import Harness.Proofs.IrqFiniteReplay
import Harness.Proofs.IrqReleasePipes

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq
open _root_.JobChannel.Harness JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent.Pipes (Tape HoldsBytes SameRing coreBytes)
open JobChannel.HTTPS.Agent.Core (CPU Walk Unobserved coreAppend stream)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {v : View} {k n : Nat} {log : Tape}

theorem FiniteSimulation.peek (sim : FiniteSimulation v (k+n)) (prior : CompiledSeries v k log n)
    (start : Open (v.state k).cpu.external)
    (realStart : Open (v.real.state (v.cut k)).cpu.external) (d : Pipe) (len : Nat) :
    (JobChannel.HTTPS.Agent.Pipes.current v.real (v.cut k) (relCut v k n) d).peek len =
      (Pipes.current v k n d).peek len := by
  have checked := CompiledSeries.checked prior ⟨sim.kernel.booted⟩ start
  unfold JobChannel.HTTPS.Agent.Pipes.current Pipes.current
  rw [sim.histories checked realStart (Nat.le_refl n) d]
  apply SameRing.payload
  unfold JobChannel.HTTPS.Agent.Pipes.slot Pipes.slot
  rw [(sim.relative k n).1]
  exact SameRing.of_ram (fun x low => (sim.agree (k+n) (Nat.le_refl _)).low x (by omega)) d

private theorem pipeEntry {root ret buf asked : Word} {d : Pipe} {wr : Bool}
    (prefixAt : ∀ {m}, v.Covered m → FiniteSimulation v m)
    (h : Irq.Low.Syscall v n root ret d wr buf asked) :
    FiniteSimulation v n := by
  letI := Irq.Low.binding v n
  have cov : v.Covered n := (Irq.Low.Entering.dest (Irq.Low.Syscall.toEntering h)).covered
  exact prefixAt cov

private theorem pipeReturned {t u : Nat} {root ret ans : Word} {d : Pipe}
    {evt : JobChannel.HTTPS.Agent.Pipes.Transfer} (prefixAt : ∀ {m}, v.Covered m → FiniteSimulation v m)
    (h : Pipes.Receipt v k n t u root ret ans d evt) :
    FiniteSimulation v (k+u) := by
  letI := Irq.Low.binding v (k+u)
  have cov : v.Covered (k+u) := (Irq.Low.Restored.dest (Pipes.Receipt.returned h)).covered
  exact prefixAt cov

theorem scheduledPipes_prefix (kernel : ScheduledKernel v.real)
    (prefixAt : ∀ {n}, v.Covered n → FiniteSimulation v n) : ScheduledPipes v := by
  constructor
  · intro k n log d root ret buf asked data prior opened cross call w route src rows
    have init := pipeEntry prefixAt call
    have ready := init.openAtCut (Nat.le_add_right _ _) opened
    obtain ⟨flow,receipt⟩ := Irq.Low.Transfer.HybridCopy.Crossing.writePipe cross call
      ⟨kernel.booted⟩ w route (src.move (init.agree _ (Nat.le_refl _)).symm.high)
    have sim := pipeReturned prefixAt receipt
    obtain ⟨checked,tape,changes⟩ := sim.receipt prior receipt rows ready opened
    refine ⟨?_,checked,tape,?_⟩
    · rw [init.registers _ (Nat.le_refl _)]
      exact sim.flow flow
    · simpa only [JobChannel.HTTPS.Agent.Pipes.Transfer.out,↓reduceIte] using (changes d).1
  · intro k n log d root ret buf asked len prior opened cross call w route rows
    have init := pipeEntry prefixAt call
    have ready := init.openAtCut (Nat.le_add_right _ _) opened
    obtain ⟨flow,received⟩ := Irq.Low.Transfer.HybridCopy.Crossing.readPipe cross call
      ⟨kernel.booted⟩ w route
    rw [init.peek prior ready opened d len] at rows ⊢
    have receipt := Irq.Low.Received.result received
    have sim := pipeReturned prefixAt receipt
    obtain ⟨checked,tape,changes⟩ := sim.receipt prior receipt rows ready opened
    refine ⟨?_,HoldsBytes.move (Irq.Low.Received.bytes received)
      (sim.agree _ (Nat.le_refl _)).high,checked,tape,?_⟩
    · rw [init.registers _ (Nat.le_refl _)]
      exact sim.flow flow
    · simpa only [JobChannel.HTTPS.Agent.Pipes.Transfer.incoming,↓reduceIte] using (changes d).2

namespace Erased

variable {r : JobChannel.HTTPS.Agent.KernelRun} {start : Nat} {c : IrqClock r start}
  {s : CPU} {signals : List Signal}

open JobChannel.HTTPS.Agent.Pipes (actor)
open JobChannel.HTTPS.Agent.Low.Transfer (userAt homeOf)
variable {d : Pipe} {buf : Word} {data : List UInt8} {old : Option (Fin 16)} {liveR liveW : Nat → Bool} {ask bufW askW : Word}

end Erased
end JobChannel.HTTPS.Agent.Low.Irq
