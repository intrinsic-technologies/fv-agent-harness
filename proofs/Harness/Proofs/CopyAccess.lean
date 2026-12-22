import Harness.Proofs.DirectAccess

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

def Place (x : Word) :=
  0x629980 ≤ x.toNat ∧ x.toNat < 0x629980 + 4096 ∨
  2^32 ≤ x.toNat ∧ x.toNat < 2^38

def virtualAt (x : Word) : Word := if x.toNat < 2^32 then x else x + directOffset

theorem Place.bounds (h : Place x) : 0x629980 ≤ x.toNat ∧ x.toNat < 2^38 := by
  unfold Place at h
  omega

theorem Place.writable (h : Place x) (lo : x.toNat < 2^32) (live : (mem[x]?).isSome) :
    Writable mem x 1 := by
  unfold Place at h
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,?_⟩
  · intro i lt
    simpa [show i = 0 by omega] using live
  · intro i lt hit
    have high := hit.1
    rw [show i = 0 by omega,show x + BitVec.ofNat 64 0 = x by simp] at high
    have : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
    omega

theorem lowLoad (o : Ordinary r) (h : Reached r k root 0x206e70)
    (eq : input (stage r k) = x) (rd : Backed (stage r k).external.ram x 1) :
    Changed r k root 0x206e74 7 ((memLoad (stage r k).external x 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq,←inputAddr (stage r k) 0x206e74] at rd ⊢
  obtain ⟨t,step,e⟩ := plain h 0x206e74
    (movzx_r32_m8_effect_step_data 0x206e70 7 (.sib 6 (some 1) 0 .none) (by decide) rfl rfl)
    (movzx_r32_m8_effect_exact_data 0x206e70 7 (.sib 6 (some 1) 0 .none) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ (by constructor; decide; decide; kernel_rfl) rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

theorem lowStore (h : Reached r k root 0x206e74) (eq : output (stage r k) = x)
    (wr : Writable (stage r k).external.ram x 1) :
    ∃ t, @Store (binding r k) root (stage r k) t 0x206e78 x 8 ((reg (stage r k) 7).setWidth 8) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq,←outputAddr (stage r k) 0x206e78] at wr ⊢
  exact store h 0x206e78 ((reg (stage r k) 7).setWidth 8) wr
    (mov_m8_r8_rex_effect_step_data 0x206e74 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) rfl rfl)
    (mov_m8_r8_rex_effect_exact_data 0x206e74 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none) (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ (by constructor; decide; decide; kernel_rfl) (by exact Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM8R8Effect])

theorem readInput (o : Ordinary r) (h : Reached r k root 0x206e70)
    (map : Mapped r k root) (a : Place x) (eq : input (stage r k) = virtualAt x)
    (live : ((r.state k).cpu.external[x]?).isSome) :
    Changed r k root 0x206e74 7 ((memLoad (r.state k).cpu.external x 8).setWidth 64) := by
  by_cases lo : x.toNat < 2^32
  · rw [virtualAt,ite_eq_left lo] at eq
    rw [←stage_ram] at live ⊢
    have rd := (a.writable lo live).toBacked
    rw [←Backed.load (n := 8) rd]
    exact lowLoad o h eq rd
  · rw [virtualAt,ite_eq_right lo] at eq
    exact highLoad o h map ⟨Nat.le_of_not_lt lo,a.bounds.2,live⟩ eq

theorem writeOutput (h : Reached r k root 0x206e74)
    (map : Mapped r k root) (a : Place x) (eq : output (stage r k) = virtualAt x)
    (live : ((r.state k).cpu.external[x]?).isSome) :
    ∃ t, @Store (binding r k) root (stage r k) t 0x206e78 x 8 ((reg (stage r k) 7).setWidth 8) := by
  by_cases lo : x.toNat < 2^32
  · rw [virtualAt,ite_eq_left lo] at eq
    rw [←stage_ram] at live
    exact lowStore h eq (a.writable lo live)
  · rw [virtualAt,ite_eq_right lo] at eq
    exact highStore h map ⟨Nat.le_of_not_lt lo,a.bounds.2,live⟩ eq

end Direct
end JobChannel.HTTPS.Agent.Low
