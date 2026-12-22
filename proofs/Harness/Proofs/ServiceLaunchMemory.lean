import Harness.Proofs.ServiceLaunchKeys
import Harness.Proofs.ServiceLaunchPadding
import Harness.Proofs.ServiceLaunchWipes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

abbrev sizeAddr : Word := dstAddr + 8
abbrev dstEnd : Nat := 0x100de7db0

variable [DataModel σ] {p : ByteArray} {i j n lo hi top : Nat} {vs : List Word}
  {x : Word} {f : Nat → UInt8}

structure Inputs (s : X86.State σ) (p : ByteArray) : Prop where
  size : p.size = 4096
  page : Source s srcAddr p
  source : WritableRange s srcAddr 4096
  dest : WritableRange s dstAddr 1036
  mac : DataReadable s dstAddr 1
  len : DataWritable s sizeAddr 4

theorem Inputs.next (h : Inputs s p) (ch : Binary.Change s t lo hi)
    (off : hi ≤ srcAddr.toNat ∨ srcEnd ≤ lo) : Inputs t p :=
  ⟨h.size,h.page.move ch off,h.source.move ch,h.dest.move ch,ch.read h.mac,ch.write h.len⟩

theorem Inputs.move (h : Inputs s p) (ch : Binary.Change s t lo hi)
    (off : srcEnd ≤ lo) : Inputs t p := h.next ch (.inr off)

theorem Contains.next (h : Contains s.external x n f) (ch : Binary.Change s t lo hi)
    (off : x.toNat + n ≤ lo ∨ hi ≤ x.toNat) (fit : x.toNat+n ≤ 2^64) :
    Contains t.external x n f := by
  intro i lt
  have addr : (bump x i).toNat = x.toNat + i := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [ch.other _ (by omega)]
  exact h i lt

structure Delta (s t : X86.State σ) (top : Nat) : Prop where
  change : Binary.Change s t dstAddr.toNat top
  other : ∀ a : Word, (a.toNat < dstAddr.toNat ∨ dstEnd ≤ a.toNat) →
    (a.toNat < srcAddr.toNat ∨ srcEnd ≤ a.toNat) →
    (a.toNat < top - 16 ∨ top ≤ a.toNat) →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

theorem Delta.same (mem : t.external = s.external) : Delta s t top :=
  ⟨.still mem,fun _ _ _ _ => by rw [mem]⟩

theorem Delta.join (a : Delta s t top) (b : Delta t u top) : Delta s u top :=
  ⟨a.change.then b.change,fun x d p f => (b.other x d p f).trans (a.other x d p f)⟩

theorem Delta.dest (ch : Binary.Change s t lo hi)
    (l : dstAddr.toNat ≤ lo) (r : hi ≤ dstEnd) (high : srcEnd ≤ top) : Delta s t top :=
  ⟨ch.expand l (Nat.le_trans r (Nat.le_trans (by decide) high)),fun x d _ _ => ch.other x (by omega)⟩

theorem Delta.page (ch : Binary.Change s t srcAddr.toNat srcEnd)
    (high : srcEnd ≤ top) : Delta s t top :=
  ⟨ch.expand (by decide) high,fun x _ p _ => ch.other x p⟩

theorem Delta.stack (ch : Binary.Change s t (top-16) top)
    (high : srcEnd+16 ≤ top) : Delta s t top :=
  ⟨ch.expand (Nat.le_trans (by decide : dstAddr.toNat ≤ srcEnd) (by omega)) (Nat.le_refl _),
    fun x _ _ k => ch.other x k⟩

variable [Separate σ]

theorem writeLength (h : Frame s 0x1a1d 0 vs) (dst : gpr s 2 = dstAddr)
    (len : gpr s 0 = BitVec.ofNat 64 n) (fit : n ≤ 1024) (write : DataWritable s sizeAddr 4)
    (high : srcEnd ≤ (stackPtr s).toNat) :
    ∃ t, stepTo s t ∧ Frame t 0x1a20 0 vs ∧ gpr t = gpr s ∧
      Binary.Change s t sizeAddr.toNat (sizeAddr.toNat+4) ∧
      (memLoad t.external sizeAddr 32).toNat = n ∧ Resident t.external sizeAddr (le32 n) := by
  have code := (h.site consumePin).part [0x89,0x42,0x08] rfl rfl
  have run := mov_m32_r32_low_effect_step_data (σ := σ) 0x100001a1d 0
    (.base 2 (.d8 8)) (by decide) (by decide) (by decide)
  have precise := mov_m32_r32_low_effect_exact_data (σ := σ) 0x100001a1d 0
    (.base 2 (.d8 8)) (by decide) (by decide) (by decide)
  have slot : DataWritable s (gpr s 2 + 8) 4 := by rw [dst]; exact write
  obtain ⟨t,st,r,e⟩ := run s h.ready code ⟨h.rip,slot⟩
  have m := precise s h.ready code ⟨h.rip,slot⟩ t st
  rw [movM32R32LowEffect,storeResult] at m
  change t.external = memStore s.external (gpr s 2 + 8) (dword s 0) at m
  rw [dst] at m
  have n32 : (dword s 0).toNat = n := by
    rw [dword,len,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  have ch : Binary.Change s t sizeAddr.toNat (sizeAddr.toNat+4) :=
    Binary.store m (Nat.le_trans write.low MemoryLayout.limit_le)
  have regs : gpr t = gpr s := by
    refine funext fun j => e.agrees.agree (.reg j) ?_ rfl
    simp [movM32R32LowEffect]
  refine ⟨t,st,⟨h.next ch (by decide),h.wide,r,e.rip,
    h.bank.next (congrFun regs 4) ch (Nat.le_trans (by decide) high)⟩,regs,ch,?_,?_⟩
  · rw [m,memLoad_memStore_of_accessible _ sizeAddr (by decide) (by decide)
      (dword s 0) write.mem write.low,n32]
  · rw [m,← n32]
    intro i lt
    change i < 4 at lt
    have hit := memStore_read_self s.external sizeAddr (dword s 0) (by decide)
      write.mem write.low i lt
    refine hit.trans (congrArg some ?_)
    unfold storedByte
    rw [Nat.shiftRight_eq_div_pow]
    match i with
    | 0 => rw [Nat.mul_zero,Nat.pow_zero,Nat.div_one]; rfl
    | 1 | 2 | 3 => rfl
    | _+4 => omega

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
