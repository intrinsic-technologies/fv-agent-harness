import Harness.Proofs.NicSysTxMasks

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

structure TxRegs (r : KernelRun) (k : Nat) (root sp ret len : Word) : Prop where
  body : TxBody r k root sp ret
  size : R r k 3 = len

theorem TxRegs.step (z : TxRegs r k root sp ret len) (o : Ordinary r)
    (t : Trace r k l noneAt) (ptr : R r l 4 = R r k 4)
    (bp : R r l 5 = R r k 5) (size : R r l 3 = R r k 3) :
    TxRegs r l root sp ret len :=
  ⟨z.body.next o t emptyOk (ptr.trans z.body.ptr) (bp.trans z.body.bp),size.trans z.size⟩

theorem TxBody.afterCall (b : TxBody r k root sp ret) (o : Ordinary r) (t : Trace r k l P)
    (ok : Allowed sp P) (ptr : R r l 4 = sp-32+8) (bp : R r l 5 = R r k 5) :
    TxBody r l root sp ret :=
  b.next o t ok (ptr.trans (by rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl))
    (bp.trans b.bp)

def Copied (cp : CopyDmaCb r root) (k l : Nat) (proc buf len : Word) (ok : Bool) :=
  k+4 ≤ l ∧ cp.transfer false (k+4) l proc buf txBuffer len ok

end JobChannel.HTTPS.Agent.Low.NicSys
