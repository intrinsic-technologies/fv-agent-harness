import Harness.Proofs.NicSysTxStart

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
namespace JobChannel.HTTPS.Agent.Low.NicSys
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

variable {id len buf proc : Word}

variable {slot : Fin 16} {ans : Word} {cfg : FilterConfig}

abbrev txBuffer : Word := 0x1620000

theorem txBufBound (ok : LengthOk len) :
    Dma txBuffer ∧ txBuffer.toNat + len.toNat ≤ 0x1630000 := by
  have := ok.2
  exact ⟨by unfold Dma; decide,by change 0x1620000 + _ ≤ _; omega⟩

def TxReject (sp x : Word) :=
  StackPart sp x ∨ (0x1620000 ≤ x.toNat ∧ x.toNat < 0x1620800)

def TxInner (sp : Word) (paid : Bool) (x : Word) :=
  StackPart sp x ∨ (paid = true ∧ Budget x)

theorem txRoom (deep : stackFloor + 0x100 ≤ sp.toNat) (room : Room sp) : Room (sp-32) := by
  have stackMin := stackFloor_min
  have off : (sp-32).toNat = sp.toNat - 32 := room.off 32 (by decide)
  have := room.2
  exact ⟨by omega, by omega⟩

end JobChannel.HTTPS.Agent.Low.NicSys
