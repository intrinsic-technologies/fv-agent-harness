import Harness.Proofs.DirectSite

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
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

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {pa va : Word} {mem : Ram}

theorem highLoad (o : Ordinary r) (h : Reached r k root 0x206e70)
    (map : Mapped r k root) (ok : Upper (r.state k).cpu.external pa)
    (addr : input (stage r k) = pa + directOffset) :
    Changed r k root 0x206e74 7 ((memLoad (r.state k).cpu.external pa 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  rw [←stage_ram] at ok
  let s := stage r k
  let value := fun _ : Cpu => (memLoad s.external pa 8).setWidth 32
  let next := BitVec.add s.RIP 4#64
  let t := X86Proofs.afterStep s 4 fun t =>
    writeResult (dataAccess t "load") (.reg 7 : Operand 32) (value t) next
  have fix : fixedPart t = fixedPart s := fixedPart_afterStep_load s 4 7 value next
  have edge : Fetched r k root t 0x206e74 :=
    ⟨loadOp h map ok addr,h.ready.change fix rfl,
      (afterStep_load_rip h.ready.toReady 4 (.reg 7) value next).trans
        (by unfold next s; rw [h.pc]; rfl),rfl,fix,h.covered⟩
  refine Fetched.change edge o ?_ (fun j ne =>
    (AgreesExcept.afterStep_load s 4 7 value next).agree (.reg j) (by simp; exact ne) rfl)
  change (Operand.reg 7 : Operand 64).read t = _
  unfold t
  rw [Operand.read_afterStep]
  simp only [Operand.read_writeResult_self32,value,s,ok.load,stage_ram]
  exact BitVec.setWidth_setWidth (by decide)

theorem highStore (h : Reached r k root 0x206e74) (map : Mapped r k root)
    (ok : Upper (r.state k).cpu.external pa) (addr : output (stage r k) = pa + directOffset) :
    ∃ t, @Store (binding r k) root (stage r k) t 0x206e78 pa 8 ((reg (stage r k) 7).setWidth 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  rw [←stage_ram] at ok
  let s := stage r k
  let byte := (reg s 7).setWidth 8
  let next := BitVec.add s.RIP 4#64
  let t := X86Proofs.afterStep s 4 fun t =>
    {withNextIP (dataAccess t "store") next with external := memStore t.external pa byte}
  have fix : fixedPart t = fixedPart s := fixedPart_afterStep_store s 4 pa byte next
  refine ⟨t,⟨⟨storeOp h map ok addr,h.ready.afterStore byte ok.safe fix rfl,
    (afterStep_store_rip h.ready.toReady 4 pa byte next).trans
      (by unfold next s; rw [h.pc]; rfl),rfl,store_ram _ _ _,ok.silent _,fix⟩,?_⟩⟩
  intro j
  exact (AgreesExcept.afterStep_store s 4 pa byte next).agree (.reg j) (by simp) rfl

end Direct
end JobChannel.HTTPS.Agent.Low
