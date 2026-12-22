import Harness.Proofs.WideByte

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

def input (s : Cpu) := reg s 6 + reg s 1
def output (s : Cpu) := reg s 0 + reg s 1

theorem inputAddr (s : Cpu) (p : Word) :
    (AddrMode.sib 6 (some 1) 0 .none).addr s p = input s := by
  change reg s 6 + (reg s 1 <<< 0) + 0 = _
  rw [BitVec.shiftLeft_zero,show ∀ x : Word, x + 0 = x by simp]; rfl

theorem outputAddr (s : Cpu) (p : Word) :
    (AddrMode.sib 0 (some 1) 0 .none).addr s p = output s := by
  change reg s 0 + (reg s 1 <<< 0) + 0 = _
  rw [BitVec.shiftLeft_zero,show ∀ x : Word, x + 0 = x by simp]; rfl

structure Upper (mem : Ram) (pa : Word) : Prop where
  lo : 2^32 ≤ pa.toNat
  hi : pa.toNat < 2^38
  live : (mem[pa]?).isSome

theorem Upper.span (h : Upper m.ram pa) (eq : va = pa + directOffset) : Span m va pa 1 := by
  refine ⟨eq,h.lo,h.hi,?_⟩
  intro i lt
  rw [show i = 0 by omega,present,show pa + BitVec.ofNat 64 0 = pa by simp]
  exact h.live

theorem Upper.safe (h : Upper mem pa) : Safe pa 1 := by
  intro i hi hit
  have top : (pa + BitVec.ofNat 64 i).toNat < 0x21a00000 := hit.2
  rw [show i = 0 by omega,show pa + BitVec.ofNat 64 0 = pa by simp] at top
  have := h.lo
  omega

theorem Upper.load (h : Upper m.ram pa) : memLoad m pa 8 = memLoad m.ram pa 8 := by
  have ne : pa ≠ Uart.page.base + 5 := by
    have := h.lo
    intro eq
    rw [eq] at this
    exact (by decide : ¬ 2^32 ≤ (Uart.page.base + 5).toNat) this
  have same : memByte m pa = memByte m.ram pa := by
    simp only [memByte,PhysicalMemory.read,beq_iff_eq,ne,ite_false]
  unfold memLoad
  rw [show List.range (8 / 8) = [0] by rfl,List.foldl_cons,List.foldl_cons,
    show pa + BitVec.ofNat 64 0 = pa by simp,same,List.foldl_nil,List.foldl_nil]

theorem Upper.silent (h : Upper m.ram pa) (v : BitVec 8) :
    (memStore m pa v).writesRev = m.writesRev := by
  have lt : ¬pa.toNat < Uart.page.base.toNat + Uart.page.size :=
    Nat.not_lt_of_ge (Nat.le_trans (by decide) h.lo)
  unfold memStore
  rw [show List.range (8 / 8) = [0] by rfl,List.foldl_cons,List.foldl_nil,
    show pa + BitVec.ofNat 64 0 = pa by simp]
  simp only [PhysicalMemory.write,decide_eq_false lt,Bool.and_false,Bool.false_eq_true,ite_false]

section
variable [b : Bindings]

theorem loadOp {C : Prop} (h : At root s 0x206e70 C) (map : Enabled root s)
    (ok : Upper s.external.ram pa) (addr : input s = pa + directOffset) :
    X86.Machine.step s = some (.next (X86Proofs.afterStep s 4 fun t =>
      writeResult (dataAccess t "load") (.reg 7 : Operand 32)
        ((memLoad s.external pa 8).setWidth 32) (BitVec.add s.RIP 4#64))) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have link : Slice 0x206e70 [0x0f,0xb6,0x3c,0x0e] := (by constructor; decide; decide; kernel_rfl)
  have seen := (link.fetch (s := s) h.code).bytesAt
  rw [←h.pc] at seen
  refine movzx32_step h.ready map [] (by simp)
    (by decide) rfl rfl rfl rfl 7 (.sib 6 (some 1) 0 .none) (by decide)
    ⟨(fun h => by contradiction),rfl,rfl,rfl,rfl,rfl⟩ ⟨h.ready.dsCode,h.ready.dsData⟩
    seen (by rw [h.pc]; decide) ?_
  exact ok.span ((inputAddr s (BitVec.add s.RIP 4#64)).trans addr)

theorem storeOp {C : Prop} (h : At root s 0x206e74 C) (map : Enabled root s)
    (ok : Upper s.external.ram pa) (addr : output s = pa + directOffset) :
    X86.Machine.step s = some (.next (X86Proofs.afterStep s 4 fun t =>
      {withNextIP (dataAccess t "store") (BitVec.add s.RIP 4#64) with
        external := memStore t.external pa ((reg s 7).setWidth 8)})) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have link : Slice 0x206e74 [0x40,0x88,0x3c,0x08] := (by constructor; decide; decide; kernel_rfl)
  have seen := (link.fetch (s := s) h.code).bytesAt
  rw [←h.pc] at seen
  refine mov8_step h.ready map [0x40]
    (by intro q hq; simp only [List.mem_singleton] at hq; subst q; exact .inl (by unfold RexPrefix; decide))
    (by decide) rfl rfl rfl 7 (.sib 0 (some 1) 0 .none) (by decide)
    ⟨(fun h => by contradiction),rfl,rfl,rfl,rfl,rfl⟩ (.inl rfl) ⟨h.ready.dsCode,h.ready.dsData⟩
    seen (by rw [h.pc]; decide) ?_
  exact ok.span ((outputAddr s (BitVec.add s.RIP 4#64)).trans addr)
end

end Direct
end JobChannel.HTTPS.Agent.Low
