import Harness.Proofs.HugeRange
import X86Proofs.Instructions.Add.Generated.MImm32.Triple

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

theorem installHugeEntry (o : Ordinary r) (h : Here r k root 0x207a47)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (lt : i < 16384) (loc : a = hugePde slot i)
    (addr : R r k 14 + (R r k 3 <<< 3) + 0 = a) (rd : Backed (M r k) a 8) :
    Write r k root 0x207a4b a (R r k 12) ∧ kernelPaths slot (M r (k+1)) ∧ Backed (M r (k+1)) a 8 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := leafFetch root slot
  letI := leafData root slot
  let am : AddrMode := .sib 14 (some 3) 3 .none
  have eq : am.addr (stage r k) 0x207a4b = a := addr
  obtain ⟨safe,far⟩ : leafWrite slot a 8 ∧ ∀ j < 8, remoteByte (a + num j) := by
    rw [loc]; exact hugeLeafAddress slot lt
  have table : LowTables (fixedTable slot) root ceiling (stage r k).external.ram := by
    rw [stage_ram]; exact paths root base
  have valid : DataWritable (stage r k) (am.addr (stage r k) 0x207a4b) 8 := by
    rw [eq]; exact ⟨rd.limit,rd.busData,safe⟩
  have out : ∃ t, Store root (stage r k) t 0x207a4b a (R r k 12) := by
    have wr := rd.busData
    rw [←eq] at wr ⊢
    exact leafStore h.dest 0x207a4b (R r k 12) wr table
      (mov_m64_r64_effect_step_data 0x207a47 0x4d (by decide) 4 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x207a47 0x4d (by decide) 4 am (by decide) rfl rfl)
      ⟨h.dest.pc,valid⟩ (by unfold am; exact bytes207a47) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact commitLeaf o h.bank h.dest.covered paths rd safe far st

private theorem addHugeCount (o : Ordinary r) (h : Here r k root 0x207a4b)
    (procPtr : R r k 15 = proc slot) :
    Write r k root 0x207a56 (field slot 760) (D r k (field slot 760) 64 + 512) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 15 (.d32 760)
  have addr : am.addr (stage r k) 0x207a56 = field slot 760 := by
    change R r k 15 + 760 = _
    rw [procPtr]
    exact (show ∀ s : Fin 16, proc s + 760 = field s 760 from by decide +kernel) slot
  have wr := h.bank.wr (fieldLoc slot (off := 760) (size := 8) (by decide))
  have out : ∃ t, Store root (stage r k) t 0x207a56 (field slot 760) (D r k (field slot 760) 64 + 512) := by
    rw [←addr] at wr ⊢
    let x := am.addr (stage r k) 0x207a56
    have load : memLoad (stage r k).external x 64 = D r k x 64 := by
      rw [Backed.load (n := 64) wr.toBacked,stage_ram]
    exact store h.dest 0x207a56 (D r k x 64 + 512) wr
      (add_m64_imm32_effect_step_data 0x207a4b 0x49 (by decide) am (by decide) rfl rfl 0x200)
      (add_m64_imm32_effect_exact_data 0x207a4b 0x49 (by decide) am (by decide) rfl rfl 0x200)
      ⟨h.dest.pc,wr.valid root,wr.toBacked⟩ (by unfold am; exact bytes207a4b)
      ((Lift.applyWrites_mem_external (stage r k) x
        (memLoad (stage r k).external x 64 + 512)).trans (by rw [load]))
      rfl (fun j => by rw [addMImm32Effect_components]; simp)
  obtain ⟨t,st⟩ := out
  have loc := fieldNat slot (j := 760) (by decide)
  exact write o h.bank h.dest.covered st (by omega) (by decide) (by decide)

theorem hugeMapCommit (o : Ordinary r) (h : Here r k root 0x207a47)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (lt : i < 16384) (loc : a = hugePde slot i)
    (addr : R r k 14 + (R r k 3 <<< 3) + 0 = a) (rd : Backed (M r k) a 8)
    (procPtr : R r k 15 = proc slot) :
    PageChange r k root 0x207a56 slot a (R r k 12) (D r k (field slot 760) 64 + 512) := by
  obtain ⟨first,tab,live⟩ := installHugeEntry o h base paths lt loc addr rd
  have far : ∀ j < 8, remoteByte (a + num j) := by rw [loc]; exact (hugeLeafAddress slot lt).2
  have c := addHugeCount o first.atEnd ((first.regs 15).trans procPtr)
  rw [countSame far first slot] at c
  exact joinChange far first tab live c

theorem clearHugeEntry (o : Ordinary r) (h : Here r k root 0x207b61)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (lt : i < 16384) (loc : a = hugePde slot i)
    (addr : R r k 2 + (R r k 9 <<< 3) + 0 = a) (rd : Backed (M r k) a 8) :
    Write r k root 0x207b69 a (0 : Word) ∧ kernelPaths slot (M r (k+1)) ∧ Backed (M r (k+1)) a 8 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := leafFetch root slot
  letI := leafData root slot
  let am : AddrMode := .sib 2 (some 9) 3 .none
  have eq : am.addr (stage r k) 0x207b69 = a := addr
  obtain ⟨safe,far⟩ : leafWrite slot a 8 ∧ ∀ j < 8, remoteByte (a + num j) := by
    rw [loc]; exact hugeLeafAddress slot lt
  have table : LowTables (fixedTable slot) root ceiling (stage r k).external.ram := by
    rw [stage_ram]; exact paths root base
  have valid : DataWritable (stage r k) (am.addr (stage r k) 0x207b69) 8 := by
    rw [eq]; exact ⟨rd.limit,rd.busData,safe⟩
  have out : ∃ t, Store root (stage r k) t 0x207b69 a (0 : Word) := by
    have wr := rd.busData
    rw [←eq] at wr ⊢
    exact leafStore h.dest 0x207b69 (0 : Word) wr table
      (mov_m64_imm32_effect_step_data 0x207b61 0x4a (by decide) am (by decide) rfl rfl 0)
      (mov_m64_imm32_effect_exact_data 0x207b61 0x4a (by decide) am (by decide) rfl rfl 0)
      ⟨h.dest.pc,valid⟩ (by unfold am; exact bytes207b61) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp [movM64Imm32Effect])
  obtain ⟨t,st⟩ := out
  exact commitLeaf o h.bank h.dest.covered paths rd safe far st

private theorem dropHugeCount (o : Ordinary r) (h : Here r k root 0x207b69)
    (procPtr : R r k 7 = proc slot) :
    Write r k root 0x207b74 (field slot 760) (D r k (field slot 760) 64 + 0xfffffffffffffe00) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 7 (.d32 760)
  have addr : am.addr (stage r k) 0x207b74 = field slot 760 := by
    change R r k 7 + 760 = _
    rw [procPtr]
    exact (show ∀ s : Fin 16, proc s + 760 = field s 760 from by decide +kernel) slot
  have wr := h.bank.wr (fieldLoc slot (off := 760) (size := 8) (by decide))
  have out : ∃ t, Store root (stage r k) t 0x207b74 (field slot 760) (D r k (field slot 760) 64 + 0xfffffffffffffe00) := by
    rw [←addr] at wr ⊢
    let x := am.addr (stage r k) 0x207b74
    have load : memLoad (stage r k).external x 64 = D r k x 64 := by
      rw [Backed.load (n := 64) wr.toBacked,stage_ram]
    exact store h.dest 0x207b74 (D r k x 64 + 0xfffffffffffffe00) wr
      (add_m64_imm32_effect_step_data 0x207b69 0x48 (by decide) am (by decide) rfl rfl 0xfffffe00)
      (add_m64_imm32_effect_exact_data 0x207b69 0x48 (by decide) am (by decide) rfl rfl 0xfffffe00)
      ⟨h.dest.pc,wr.valid root,wr.toBacked⟩ (by unfold am; exact bytes207b69)
      ((Lift.applyWrites_mem_external (stage r k) x
        (memLoad (stage r k).external x 64 + 0xfffffffffffffe00)).trans (by rw [load]))
      rfl (fun j => by rw [addMImm32Effect_components]; simp)
  obtain ⟨t,st⟩ := out
  have loc := fieldNat slot (j := 760) (by decide)
  exact write o h.bank h.dest.covered st (by omega) (by decide) (by decide)

theorem hugeUnmapCommit (o : Ordinary r) (h : Here r k root 0x207b61)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (lt : i < 16384) (loc : a = hugePde slot i)
    (addr : R r k 2 + (R r k 9 <<< 3) + 0 = a) (rd : Backed (M r k) a 8)
    (procPtr : R r k 7 = proc slot) :
    PageChange r k root 0x207b74 slot a 0 (D r k (field slot 760) 64 - 512) := by
  rw [BitVec.sub_eq_add_neg]
  change PageChange r k root 0x207b74 slot a 0 (D r k (field slot 760) 64 + 0xfffffffffffffe00)
  obtain ⟨first,tab,live⟩ := clearHugeEntry o h base paths lt loc addr rd
  have far : ∀ j < 8, remoteByte (a + num j) := by rw [loc]; exact (hugeLeafAddress slot lt).2
  have c := dropHugeCount o first.atEnd ((first.regs 7).trans procPtr)
  rw [countSame far first slot] at c
  exact joinChange far first tab live c

end VmClock
end JobChannel.HTTPS.Agent.Low
