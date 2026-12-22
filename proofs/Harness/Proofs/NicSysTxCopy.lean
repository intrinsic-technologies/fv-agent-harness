import Harness.Proofs.NicSysTxRegs

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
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

theorem txCopy (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2094ee)
    (cp : CopyDmaCb r root) (z : Picked r k root sp ret proc buf len) (deep : stackFloor + 0x100 ≤ sp.toNat) (ok : LengthOk len) :
    ∃ l good, Reached r l root 0x2094fe ∧ Trace r k l (TxReject sp) ∧
      TxRegs r l root sp ret len ∧ R r l 0 = (if good then 0 else fault) ∧
      Copied cp k l proc buf len good := by
  have stackMin := stackFloor_min
  have room := z.body.room
  have off32 : (sp-32).toNat = sp.toNat - 32 := room.off 32 (by decide)
  have ⟨lo,hi⟩ := room
  have dma := txBufBound ok
  have s2094ee := op2094ee o h
  have s2094f1 := op2094f1 o s2094ee.dest
  have s2094f6 := op2094f6 o s2094f1.dest
  obtain ⟨s2094f9,g2094f9⟩ := op2094f9 o s2094f6.dest (a := sp-32)
    (by rw [s2094f6.other 4 (by decide),s2094f1.other 4 (by decide),s2094ee.other 4 (by decide),z.body.ptr,BitVec.sub_sub]; rfl)
    (env.cell s2094f6.dest (by unfold DriverPC; decide) (sp-32) (by omega) (by omega))
  have caller : Caller r (k+4) (sp-32) 0x2094fe :=
    ⟨s2094f9.ptr,s2094f9.top,txRoom deep room,by decide⟩
  obtain ⟨j,good,back,moved⟩ := cp.run (sp := sp-32) (ret := 0x2094fe) (proc := proc)
    (buf := buf) (frame := txBuffer) (len := len) false s2094f9.dest caller
    ((s2094f9.regs 7 (by decide)).trans ((s2094f6.other 7 (by decide)).trans ((s2094f1.other 7 (by decide)).trans ((s2094ee.other 7 (by decide)).trans (z.p)))))
    ((s2094f9.regs 6 (by decide)).trans ((s2094f6.other 6 (by decide)).trans (s2094f1.val)))
    ((s2094f9.regs 2 (by decide)).trans ((s2094f6.other 2 (by decide)).trans ((s2094f1.other 2 (by decide)).trans ((s2094ee.val).trans (z.buffer)))))
    ((s2094f9.regs 1 (by decide)).trans ((s2094f6.val).trans (((s2094f1.other 3 (by decide)).trans ((s2094ee.other 3 (by decide)).trans (z.size))))))
    dma.1 dma.2
  have post : Trace r (k+4) j (TxReject sp) := by
    apply back.trace.allow
    have max := ok.2
    intro x hx
    rcases hx with stk|⟨_,buf⟩
    · left; unfold StackPart at *; omega
    · right
      change 0x1620000 ≤ x.toNat ∧ x.toNat < 0x1620000 + len.toNat at buf
      omega
  have pre : Trace r k (k+4) (TxReject sp) :=
    ((s2094ee.trace.trans s2094f1.trace).trans s2094f6.trace).beforeStep (g2094f9.allow fun x hx => .inl (txStack room x hx))
  have tr := pre.trans post
  have body := z.body.afterCall o tr txRejectOk back.stack
    (back.saved.bp.trans ((s2094f9.regs 5 (by decide)).trans ((s2094f6.other 5 (by decide)).trans ((s2094f1.other 5 (by decide)).trans (s2094ee.other 5 (by decide))))))
  exact ⟨j,good,back.dest,tr,⟨body,back.saved.bx.trans ((s2094f9.regs 3 (by decide)).trans ((s2094f6.other 3 (by decide)).trans ((s2094f1.other 3 (by decide)).trans ((s2094ee.other 3 (by decide)).trans (z.size)))))⟩,back.val,back.trace.order,moved⟩

end JobChannel.HTTPS.Agent.Low.NicSys
