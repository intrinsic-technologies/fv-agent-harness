import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import Harness.Proofs.NicSysTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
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

def BarMap (r : KernelRun) (k : Nat) (a : Word) : Prop :=
  letI := binding r k
  ∃ model : MemoryModel Uart.Bus,
    letI := model
    ∃ access : DataModel Uart.Bus,
      letI := access
      model.toMemoryLayout = layout ∧ ReadyToStep (stage r k) ∧ DataWritable (stage r k) a 4

def Bar (a : Word) := 0xa8000000 ≤ a.toNat ∧ a.toNat + 4 ≤ 0xa8002000

private theorem barSilent (m : Uart.Bus) (a : Word) (v : BitVec 32) (ha : Bar a) :
    (memStore m a v).writesRev = m.writesRev := by
  unfold memStore
  have all : ∀ i ∈ List.range (32/8), (a + BitVec.ofNat 64 i).toNat < Uart.page.base.toNat := by
    intro i hi
    have lt : i < 4 := List.mem_range.mp hi
    have := ha.2
    change _ < 0xea600000
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  revert all
  induction List.range (32/8) generalizing m with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,ih _ (fun j mem => all j (List.mem_cons_of_mem _ mem))]
    have lt := Nat.not_le_of_gt (all i List.mem_cons_self)
    simp only [PhysicalMemory.write,decide_eq_false lt,Bool.false_and,Bool.false_eq_true,ite_false]

theorem ringBar (o : Ordinary r) (h : Reached r k root p) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (src : BitVec 3)
    (part : Slice p (0x89 :: am.modrm src :: am.tail))
    (addr : am.addr (stage r k) (p + BitVec.ofNat 64 (2 + am.tail.length)) = a)
    (bar : Bar a) (map : BarMap r k a) :
    Written r k root (p + BitVec.ofNat 64 (2 + am.tail.length)) a
      ((R r k (gprNumber 0 0 src)).setWidth 32) := by
  letI := binding r k
  obtain ⟨model,access,layoutEq,ready,wr⟩ := map
  letI := model
  letI := access
  have code : @CodeIn Uart.Bus _ model.toMemoryLayout (codeRange p (0x89 :: am.modrm src :: am.tail)) (stage r k) := by
    rw [layoutEq]
    exact part.fetch h.code
  have pre : DataStorePre p (fun s => am.addr s (p + BitVec.ofNat 64 (2 + am.tail.length))) 4 (stage r k) :=
    ⟨h.pc,by rw [addr]; exact wr⟩
  obtain ⟨t,st,_,e⟩ := mov_m32_r32_low_effect_step_data p src am hv hx hb _ ready code pre
  have exactMem := mov_m32_r32_low_effect_exact_data p src am hv hx hb _ ready code pre t st
  have mem : t.external = memStore (stage r k).external a
      ((R r k (gprNumber 0 0 src)).setWidth 32) := by
    rw [←addr]
    exact exactMem.trans (Lift.applyWrites_mem_external _ _ _)
  have safe : Safe a 4 := by
    intro j hj table
    have low := bar.1
    have hi := bar.2
    have bound : (a + BitVec.ofNat 64 j).toNat < 0x21a00000 := table.2
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at bound
    omega
  refine written (t := t) o h.covered ⟨⟨st, h.ready.afterStore _ safe e.agrees.rest mem, e.rip,mem,?_,?_,e.agrees.rest⟩,?_⟩ ?_
  · rw [mem,store_ram]
  · rw [mem,barSilent _ _ _ bar]
  · intro j
    exact e.agrees.agree (.reg j) (by simp [movM32R32LowEffect]) rfl
  · have := bar.2; change a.toNat + 4 ≤ 2^32; omega

end JobChannel.HTTPS.Agent.Low.NicSys
