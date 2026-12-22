import Harness.Proofs.CopyArguments
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple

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

open X86Proofs.VM Loop
namespace Transfer
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

structure LocalSpace (m : Ram) (sp : Word) : Prop where
  base : Cell m sp
  index : Cell m (sp+8)
  answer : Cell m (sp+16)
  room : Space m sp 2

theorem LocalSpace.ofReserve (h : Space mem (sp+24) 5) : LocalSpace mem sp := by
  have e (a b c : Word) (eq : a + -b = c) : sp + a - b = sp + c := by
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,eq]
  rw [Space,e 24 8 16 (by decide),Space,e 16 8 8 (by decide),Space,BitVec.add_sub_cancel] at h
  exact ⟨h.2.2.1,h.2.1,h.1,h.2.2.2⟩

theorem LocalSpace.keep {P : Word → Prop} (h : LocalSpace (r.state k).cpu.external sp)
    (fl : Flow r k l P) : LocalSpace (r.state l).cpu.external sp :=
  ⟨fl.cell h.base,fl.cell h.index,fl.cell h.answer,h.room.move fun _ => fl.cell⟩

theorem LocalSpace.addr (h : LocalSpace mem sp) :
    (sp+12).toNat = sp.toNat+12 ∧ (sp+16).toNat = sp.toNat+16 ∧
    (sp+24).toNat = sp.toNat+24 ∧ sp.toNat+24 ≤ 0x1600000 := by
  have first := stepUp h.base
  have second := stepUp h.index
  have third := stepUp h.answer
  rw [BitVec.add_assoc,show (8 : Word)+8 = 16 by decide,first,Nat.add_assoc] at second
  rw [BitVec.add_assoc,show (16 : Word)+8 = 24 by decide,second,Nat.add_assoc] at third
  have endAt := h.answer.hi
  rw [second] at endAt
  refine ⟨Pipes.small_add (i := 12) (by omega),second,third,?_⟩
  omega

theorem LocalSpace.write (h : LocalSpace mem sp) : Writable mem (sp+12) 4 := by
  obtain ⟨a,_,_,hi⟩ := h.addr
  have low := h.base.lo
  refine ⟨⟨by omega,by unfold ceiling; omega,?_⟩,?_⟩
  · intro i lt
    have live := h.index.live (4+i) (by omega)
    rw [BitVec.ofNat_add,←BitVec.add_assoc,BitVec.add_assoc sp 8,
      show (8 : Word) + BitVec.ofNat 64 4 = 12 by decide] at live
    exact live
  · intro i lt hit
    have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
    have lower := Nat.le_trans bd hit.1
    rw [Pipes.small_add (by omega)] at lower
    omega

def SpillBytes (x : Word) (size : Nat) (b : Word) : Prop :=
  x.toNat ≤ b.toNat ∧ b.toNat < x.toNat + size

structure Spilled (r : KernelRun) (k : Nat) (root q x : Word) {bits : Nat} (v : BitVec bits) : Prop where
  dest : Reached r (k+1) root q
  regs : ∀ j, reg (stage r (k+1)) j = reg (stage r k) j
  flow : Flow r k (k+1) (SpillBytes x (bits/8))
  loaded : memLoad (r.state (k+1)).cpu.external x bits = v

theorem spillStep {cpu : Cpu} (o : Ordinary r) (covered : r.Covered k)
    (h : @Store (binding r k) root (stage r k) cpu q x n v)
    (hi : x.toNat + n/8 ≤ 0x1600000) (width : n = 32 ∨ n = 64) :
    Spilled r k root q x v := by
  letI := binding r k
  have eff : EffectAt r k root cpu q x v := h.toWriteEdge
  have step : quietResult r k cpu := eff.processor o.booted
  have after := Pipes.afterStore o.booted covered eff
  have held := eff.held o covered hi
  have keep (a : Word) (ha : Direct.Protected a) (off : ¬SpillBytes x (n/8) a) :
      (r.state (k+1)).cpu.external[a]? = (r.state k).cpu.external[a]? := by
    rcases ha with low | high
    · rw [after a low]
      refine memStore_getElem?_of_ne _ _ _ _ ?_
      intro j hj eq
      have addr := Pipes.small_add (a := x) (i := j) (by omega)
      rw [eq] at addr
      unfold SpillBytes at off
      omega
    · exact held.ram a high
  refine ⟨step.atNext o h.ready h.pc covered,?_,⟨by omega,?_,held.fixed,?_,keep,?_⟩,?_⟩
  · intro j
    rw [step.next o]
    exact h.regs j
  · intro j lo top
    rw [show j = k by omega]
    exact eff.noIssue o.booted hi
  · intro j lo top a low off
    rw [show j = k by omega]
    exact keep a (.inl (by omega)) off
  · intro a ha live
    rcases ha with low | high
    · rw [after a low]; exact memStore_isSome _ _ _ _ live
    · rw [held.ram a high]; exact live
  · refine Eq.trans ?_ (memLoad_memStore (r.state k).cpu.external x (by omega) (by omega) v)
    apply memLoad_congr
    intro i lt
    exact congrArg (fun o : Option UInt8 => o.getD 0)
      (after _ (by rw [Pipes.small_add (by omega)]; omega))

theorem Spilled.stack (s : Spilled r k root q x v) (low : 0x1200000 ≤ x.toNat)
    (high : x.toNat + n/8 ≤ sp.toNat) : Flow r k (k+1) (StackPart sp) :=
  s.flow.allow fun _ hit => ⟨Nat.le_trans low hit.1,Nat.lt_of_lt_of_le hit.2 high⟩

theorem writeIndex (o : Ordinary r) (h : Reached r k root (atCheckedPC d 0x2059e5))
    (bp : reg (stage r k) 5 + 0xffffffffffffffcc = sp+12)
    (ax : reg (stage r k) 0 = num who.val) (slot : LocalSpace (r.state k).cpu.external sp) :
    Spilled r k root (atCheckedPC d 0x2059e8) (sp+12) (BitVec.ofNat 32 who.val) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let ip := atCheckedPC d 0x2059e5
  let am : AddrMode := .base 5 (.d8 0xcc)
  have addr : am.addr (stage r k) (ip + BitVec.ofNat 64 (2+am.tail.length)) = sp+12 := bp
  have part : Slice ip (0x89 :: am.modrm 0 :: am.tail) := by
    unfold ip am; cases d; exact b2059e5; exact b205c08
  have w : Writable (stage r k).external.ram (sp+12) 4 := by rw [stage_ram]; exact slot.write
  have eq : lo (stage r k) 0 = BitVec.ofNat 32 who.val := by
    rw [lo,ax]
    exact (by decide : ∀ j : Fin 16, (num j.val).setWidth 32 = BitVec.ofNat 32 j.val) who
  obtain ⟨cpu,st⟩ := store h (atCheckedPC d 0x2059e8) (BitVec.ofNat 32 who.val) w
    (mov_m32_r32_low_effect_step_data ip 0 am (by decide) rfl rfl)
    (mov_m32_r32_low_effect_exact_data ip 0 am (by decide) rfl rfl)
    ⟨h.pc,by rw [addr]; exact w.valid root⟩ part
    (by rw [←addr,←eq]; exact Lift.applyWrites_mem_external _ _ _)
    (by cases d <;> rfl) (by intro j; simp [movM32R32LowEffect])
  have := slot.addr
  exact spillStep o h.covered st (by omega) (.inl rfl)

theorem writeFault (o : Ordinary r) (h : Reached r k root (atOffset d 0x205992))
    (bp : reg (stage r k) 5 + 0xffffffffffffffd0 = sp+16)
    (slot : LocalSpace (r.state k).cpu.external sp) :
    Spilled r k root (atOffset d 0x20599a) (sp+16) (0xfffffffffffffff2#64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let ip := atOffset d 0x205992
  let am : AddrMode := .base 5 (.d8 0xd0)
  have addr : storeAddrAt ip am (7+am.tail.length) (stage r k) = sp+16 := bp
  have part : Slice ip (0x48 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0xfffffff2)) := by
    unfold ip am; cases d; exact b205992; exact b205bb2
  have w := slot.answer.stage.writable
  obtain ⟨cpu,st⟩ := store h (atOffset d 0x20599a) (0xfffffffffffffff2#64) w
    (mov_m64_imm32_effect_step_data ip 0x48 (by decide) am (by decide) rfl rfl 0xfffffff2)
    (mov_m64_imm32_effect_exact_data ip 0x48 (by decide) am (by decide) rfl rfl 0xfffffff2)
    ⟨h.pc,by rw [addr]; exact w.valid root⟩ part
    (by rw [←addr]; exact Lift.applyWrites_mem_external _ _ _)
    (by cases d <;> rfl) (by intro j; simp [movM64Imm32Effect])
  exact spillStep o h.covered st slot.answer.hi (.inr rfl)

theorem writeSuccess (o : Ordinary r) (h : Reached r k root (atCheckedPC d 0x2059ea))
    (bp : reg (stage r k) 5 + 0xffffffffffffffd0 = sp+16)
    (ax : reg (stage r k) 0 = 0) (slot : LocalSpace (r.state k).cpu.external sp) :
    Spilled r k root (atCheckedPC d 0x2059ee) (sp+16) (0 : Word) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let ip := atCheckedPC d 0x2059ea
  let am : AddrMode := .base 5 (.d8 0xd0)
  have addr : storeAddrAt ip am (3+am.tail.length) (stage r k) = sp+16 := bp
  have part : Slice ip (0x48 :: 0x89 :: am.modrm 0 :: am.tail) := by
    unfold ip am; cases d; exact b2059ea; exact b205c0d
  have w := slot.answer.stage.writable
  obtain ⟨cpu,st⟩ := store h (atCheckedPC d 0x2059ee) (0 : Word) w
    (mov_m64_r64_effect_step_data ip 0x48 (by decide) 0 am (by decide) rfl rfl)
    (mov_m64_r64_effect_exact_data ip 0x48 (by decide) 0 am (by decide) rfl rfl)
    ⟨h.pc,by rw [addr]; exact w.valid root⟩ part
    (by rw [←addr,←ax]; exact Lift.applyWrites_mem_external _ _ _)
    (by cases d <;> rfl) (by intro j; simp)
  exact spillStep o h.covered st slot.answer.hi (.inr rfl)

theorem toLoop (o : Ordinary r) (h : Reached r k root (atCheckedPC d 0x2059ee)) :
    Retained r k root (atLoop d 0x2059f5) := by
  cases d
  · exact jump8 o (p := 0x2059ee) h 5 b2059ee (by decide)
  · exact jump8 o (p := 0x205c11) h 0x12 b205c11 (by decide)

end Transfer
end JobChannel.HTTPS.Agent.Low
