import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import Harness.Proofs.Pipe2Ops
import Harness.Proofs.CopyPages

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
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

namespace StackCopy
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow)
open Loop Transfer
open Startup Startup.Window
variable {mem mem' : Ram} {l u j entry : Nat} {P : Word → Prop}
variable {buf hub : Word} {who : Fin 16} {live : Present}

def localByte (base : Word) (i : Nat) : Word := base + num i

structure LocalBuffer (m : Ram) (base : Word) (n : Nat) : Prop where
  lo : 0x1200000 ≤ base.toNat
  hi : base.toNat+n ≤ 0x1600000
  present : ∀ i < n, (m[localByte base i]?).isSome

theorem LocalBuffer.addr (b : LocalBuffer mem hub n) (lt : i < n) :
    (localByte hub i).toNat = hub.toNat + i :=
  Pipes.small_add (a := hub) (i := i) (by have := b.hi; omega)

theorem LocalBuffer.move (b : LocalBuffer (r.state k).cpu.external hub n) (fl : Flow r k l P) :
    LocalBuffer (r.state l).cpu.external hub n := by
  have := b.hi
  exact ⟨b.lo,b.hi,fun i lt => fl.live _ (.inl (by rw [b.addr lt]; omega)) (b.present i lt)⟩

theorem LocalBuffer.sep (b : LocalBuffer mem hub n) (span : Span live buf.toNat n) (who : Fin 16)
    (hi : i < n) (hj : j < n) : localByte hub i ≠ userByte who buf j := by
  intro eq
  have addr := b.addr hi
  have bounds := userByte_bounds who span hj
  have := b.hi
  rw [eq] at addr
  omega

theorem loadBytes {left right : Word} {bits : Nat}
    (eq : ∀ j < bits/8, mem[left + num j]? = mem'[right + num j]?) :
    memLoad mem left bits = memLoad mem' right bits := by
  have each : ∀ i ∈ List.range (bits/8), memByte mem (left + BitVec.ofNat 64 i) =
      memByte mem' (right + BitVec.ofNat 64 i) :=
    fun i hi => congrArg (fun o : Option UInt8 => o.getD 0) (eq i (List.mem_range.mp hi))
  unfold memLoad
  generalize (0 : BitVec bits) = init
  revert each
  induction List.range (bits/8) generalizing init with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,List.foldl_cons,all i List.mem_cons_self]
    exact ih _ fun j mem => all _ (List.mem_cons_of_mem _ mem)

theorem LocalBuffer.part (b : LocalBuffer mem hub n) (i size : Nat) (le : i+size ≤ n)
    (addr : hub + num i = a) : LocalBuffer mem a size := by
  have h := b.hi
  have t : a.toNat = hub.toNat+i := by
    rw [←addr,num,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  refine ⟨by have := b.lo; omega,by omega,?_⟩
  intro j hj
  rw [localByte,←addr,BitVec.add_assoc,num_add]
  exact b.present (i+j) (by omega)

theorem LocalBuffer.word (b : LocalBuffer mem hub 4) : StackOut mem hub :=
  ⟨b.lo,b.hi,b.present⟩

theorem LocalBuffer.cell (b : LocalBuffer mem hub 8) : Cell mem hub :=
  ⟨b.lo,b.hi,b.present⟩

structure InputArray (r : KernelRun) (entry l : Nat) (hub buf : Word) (who : Fin 16) (n : Nat) : Prop where
  area : LocalBuffer (r.state l).cpu.external hub n
  contents : ∀ j < n, (r.state l).cpu.external[localByte hub j]? =
    (r.state entry).cpu.external[userByte who buf j]?

theorem InputArray.word (h : InputArray r entry l hub buf who n) (i bits : Nat) (le : i+bits/8 ≤ n) :
    memLoad (r.state l).cpu.external (hub + num i) bits =
      memLoad (r.state entry).cpu.external (userAt (homeOf who) buf + num i) bits := by
  apply loadBytes
  intro j hj
  rw [BitVec.add_assoc,BitVec.add_assoc,num_add]
  exact h.contents (i+j) (by omega)

theorem InputArray.keep (h : InputArray r entry l hub buf who n) (fl : Flow r l u P)
    (sep : ∀ i < n, ¬ P (localByte hub i)) : InputArray r entry u hub buf who n := by
  refine ⟨h.area.move fl,fun i hi => ?_⟩
  have := h.area.hi
  exact (fl.frame _ (.inl (by rw [h.area.addr hi]; omega)) (sep _ hi)).trans (h.contents i hi)

open Channel in
theorem compareRax (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : rexX (0x49#8) = am.rexX) (hb : rexB (0x49#8) = am.rexB)
    (part : Slice p (0x49 :: 0x3b :: am.modrm 0 :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 8) :
    Retained r k root (p + num (3 + am.tail.length)) ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) 0) (memLoad (r.state k).cpu.external a 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (3 + am.tail.length))
    (cmp_r64_m64_effect_step_data p 0x49 (by decide) 0 am hv hx hb)
    (cmp_r64_m64_effect_exact_data p 0x49 (by decide) 0 am hv hx hb)
    ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (reg (stage r k) 0) (memLoad (stage r k).external
      (am.addr (stage r k) (p + num (3 + am.tail.length))) 64) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 64) b, stage_ram]

end StackCopy
end JobChannel.HTTPS.Agent.Low
