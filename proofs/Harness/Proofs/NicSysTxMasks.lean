import Harness.Proofs.NicSysTxBuffer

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

theorem txRejectOk : Allowed sp (TxReject sp) := by
  intro x hx
  rcases hx with stk|buf
  · exact .inl stk
  exact .inr (.inr (.inr (.inl (by unfold Dma; omega))))

theorem txInnerOk {paid : Bool} : Allowed sp (TxInner sp paid) := by
  intro x hx
  rcases hx with stk|pay
  · exact .inl stk
  exact .inr (.inr (.inl pay.2))

theorem txRejected : ∀ x, TxInner sp false x → TxReject sp x := by
  intro x hx
  rcases hx with stk|pay
  · exact .inl stk
  exact False.elim (Bool.false_ne_true pay.1)

theorem txStack (room : Room sp) : ∀ x, octets (sp-32) x → StackPart sp x := by
  have stackMin := stackFloor_min
  have := room.1
  have off : (sp-32).toNat = sp.toNat - 32 := room.off 32 (by decide)
  intro x hx; unfold octets at hx; unfold StackPart; omega

end JobChannel.HTTPS.Agent.Low.NicSys
