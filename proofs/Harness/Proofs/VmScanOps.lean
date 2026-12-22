import Harness.Proofs.VmFixedMap
import Harness.Proofs.TransferMemcpyOps
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

theorem scanSaveMode (o : Ordinary r) (h : Here r k root 0x20b80c)
    (addr : R r k 5 + 0xffffffffffffffcc = a) (ok : loc a 4) :
    Write r k root 0x20b810 a ((R r k 12).setWidth 32) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xcc))
  have eq : am.addr (stage r k) 0x20b810 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x20b810 a ((R r k 12).setWidth 32) := by
    rw [←eq]
    exact store h.dest 0x20b810 ((R r k 12).setWidth 32) wr
      (mov_m32_r32_effect_step_data 0x20b80c 0x44 (by decide) 4 am (by decide) rfl rfl)
      (mov_m32_r32_effect_exact_data 0x20b80c 0x44 (by decide) 4 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes20b80c) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem scanSaveAddr (o : Ordinary r) (h : Here r k root 0x20b810)
    (addr : R r k 5 + 0xffffffffffffffc0 = a) (ok : loc a 8) :
    Write r k root 0x20b814 a (R r k 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xc0))
  have eq : am.addr (stage r k) 0x20b814 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x20b814 a (R r k 14) := by
    rw [←eq]
    exact store h.dest 0x20b814 (R r k 14) wr
      (mov_m64_r64_effect_step_data 0x20b810 0x4c (by decide) 6 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x20b810 0x4c (by decide) 6 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes20b810) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem scanSaveLen (o : Ordinary r) (h : Here r k root 0x20b81e)
    (addr : R r k 5 + 0xffffffffffffffb8 = a) (ok : loc a 8) :
    Write r k root 0x20b822 a (R r k 13) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 5 (.d8 0xb8))
  have eq : am.addr (stage r k) 0x20b822 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x20b822 a (R r k 13) := by
    rw [←eq]
    exact store h.dest 0x20b822 (R r k 13) wr
      (mov_m64_r64_effect_step_data 0x20b81e 0x4c (by decide) 5 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x20b81e 0x4c (by decide) 5 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes20b81e) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem scanLoadMode (o : Ordinary r) (h : Here r k root 0x20b8e6)
    (addr : R r k 5 + 0xffffffffffffffcc = a) (ok : loc a 4) :
    Put r k root 0x20b8ea 12 ((D r k a 32).setWidth 64) ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 5 (.d8 0xcc)
  have eq : am.addr (stage r k) 0x20b8ea = a := addr
  have backing := (h.bank.wr ok).toBacked
  rw [stage_ram] at backing
  have rd := backing.busData
  rw [←eq] at rd
  obtain ⟨t,step,e⟩ := plain h.dest 0x20b8ea
    (mov_r32_m32_effect_step_data 0x20b8e6 0x44 (by decide) 4 am (by decide) rfl rfl)
    (mov_r32_m32_effect_exact_data 0x20b8e6 0x44 (by decide) 4 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes20b8e6) rfl rfl
  have val : reg t 12 = (memLoad (stage r k).external (am.addr (stage r k) 0x20b8ea) 32).setWidth 64 := e.writes
  rw [Backed.load (n := 32) rd,eq,stage_ram] at val
  refine ⟨put h.bank (Fetched.change step o val ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

theorem scanLoadAddr (o : Ordinary r) (h : Here r k root 0x20b8e2)
    (addr : R r k 5 + 0xffffffffffffffc0 = a) (ok : loc a 8) :
    Put r k root 0x20b8e6 14 (D r k a 64) ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 5 (.d8 0xc0)
  have eq : am.addr (stage r k) 0x20b8e6 = a := addr
  have backing := (h.bank.wr ok).toBacked
  rw [stage_ram] at backing
  have rd := backing.busData
  rw [←eq] at rd
  obtain ⟨t,step,e⟩ := plain h.dest 0x20b8e6
    (mov_r64_m64_effect_step_data 0x20b8e2 0x4c (by decide) 6 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20b8e2 0x4c (by decide) 6 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes20b8e2) rfl rfl
  have val : reg t 14 = memLoad (stage r k).external (am.addr (stage r k) 0x20b8e6) 64 := e.writes
  rw [Backed.load (n := 64) rd,eq,stage_ram] at val
  refine ⟨put h.bank (Fetched.change step o val ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

theorem scanLoadLen (o : Ordinary r) (h : Here r k root 0x20b8de)
    (addr : R r k 5 + 0xffffffffffffffb8 = a) (ok : loc a 8) :
    Put r k root 0x20b8e2 13 (D r k a 64) ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 5 (.d8 0xb8)
  have eq : am.addr (stage r k) 0x20b8e2 = a := addr
  have backing := (h.bank.wr ok).toBacked
  rw [stage_ram] at backing
  have rd := backing.busData
  rw [←eq] at rd
  obtain ⟨t,step,e⟩ := plain h.dest 0x20b8e2
    (mov_r64_m64_effect_step_data 0x20b8de 0x4c (by decide) 5 am (by decide) rfl rfl)
    (mov_r64_m64_effect_exact_data 0x20b8de 0x4c (by decide) 5 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes20b8de) rfl rfl
  have val : reg t 13 = memLoad (stage r k).external (am.addr (stage r k) 0x20b8e2) 64 := e.writes
  rw [Backed.load (n := 64) rd,eq,stage_ram] at val
  refine ⟨put h.bank (Fetched.change step o val ?_),?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by simp) rfl

end VmClock
end JobChannel.HTTPS.Agent.Low
