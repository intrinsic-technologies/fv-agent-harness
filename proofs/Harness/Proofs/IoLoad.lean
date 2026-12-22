import Harness.Proofs.DispatchOps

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
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
variable {r : KernelRun} {k : Nat} {root p : Word}

theorem ioLoad32 {a : Word} (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (dst : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x8b :: am.modrm dst :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 4) :
    Changed r k root (p + num (3 + am.tail.length))
      (gprNumber 0 (rexR rex.toBitVec) dst) ((memLoad (r.state k).cpu.external a 32).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h (p + num (3 + am.tail.length))
    (mov_r32_m32_effect_step_data p rex hr dst am hv hx hb)
    (mov_r32_m32_effect_exact_data p rex hr dst am hv hx hb)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  have val : reg t (gprNumber 0 (rexR rex.toBitVec) dst) =
      (memLoad (stage r k).external (am.addr (stage r k) (p + num (3 + am.tail.length))) 32).setWidth 64 := e.writes
  rw [Backed.load (n := 32) b,stage_ram] at val
  exact Fetched.change step o val fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low
