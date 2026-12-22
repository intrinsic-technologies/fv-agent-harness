import Harness.Proofs.Broker.Code
import Harness.Proofs.SpecSupport.Channel.Broker.Bytes

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

section
omit [Bindings] translation events [MemoryModel σ]
variable {origin : X86.State σ} {n lim : Nat}

def Stable (origin s : X86.State σ) := Keep origin s Scratch

theorem Stable.start (s : X86.State σ) : Stable s s := fun _ _ => rfl

theorem Stable.same (h : Stable origin s) (e : gpr t = gpr s) : Stable origin t :=
  fun j ok => by rw [e]; exact h j ok

theorem Stable.write (h : Stable origin s) {i : Reg} {v : Word}
    (e : gpr t = setReg (gpr s) i v) (free : i ∈ Scratch := by decide) : Stable origin t := by
  intro j ok
  have ne : j ≠ i := fun eq => ok (eq.symm ▸ free)
  rw [e]; simp only [setReg,ne,↓reduceIte]
  exact h j ok

theorem Stable.stack (h : Stable origin s) : stackPtr s = stackPtr origin := h 4 (by decide)

theorem Stable.saved (h : Stable origin s) : ∀ j ∈ preserved, gpr s j = gpr origin j := by
  intro j ok
  apply h
  simp [preserved] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def sizeWord (n : Nat) := BitVec.ofNat 32 n

theorem nat_size (h : n < 2^32) : (sizeWord n).toNat = n := Nat.mod_eq_of_lt h

theorem word_size {x : Word32} (h : x.toNat = n) : x = sizeWord n := by
  subst n
  rw [sizeWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem minus_size (h : lim ≤ n) (small : lim < 2^32) :
    sizeWord n - sizeWord lim = sizeWord (n-lim) :=
  BitVec.ofNat_sub_ofNat_of_le _ _ small h

theorem size_sub4 (x : Word32) :
    (x.setWidth 64 + -4#64).setWidth 32 = x - sizeWord 4 := by
  rw [BitVec.setWidth_add _ _ (by decide),low32,BitVec.sub_eq_add_neg]
  rfl

theorem size_sub1 (x : Word32) :
    (x.setWidth 64 + -1#64).setWidth 32 = x - sizeWord 1 := by
  rw [BitVec.setWidth_add _ _ (by decide),low32,BitVec.sub_eq_add_neg]
  rfl

theorem size_add4 (n : Nat) :
    ((sizeWord n).setWidth 64 + 4).setWidth 32 = sizeWord (n+4) := by
  rw [BitVec.setWidth_add _ _ (by decide),low32]
  exact (BitVec.ofNat_add _ _).symm

theorem size_bounded (small : n < 2^32) (lo : 5 ≤ lim) (hi : lim ≤ 1048576) :
    (sizeWord n - sizeWord 1).toNat < (sizeWord lim - sizeWord 4).toNat ↔
      0 < n ∧ n+4 ≤ lim := by
  rw [minus_size (by omega : 4 ≤ lim) (by decide),nat_size (by omega)]
  by_cases zero : n = 0
  · subst n
    change 4294967295 < lim-4 ↔ _
    omega
  rw [minus_size (by omega : 1 ≤ n) (by decide),nat_size (by omega)]
  omega

structure SizeRegs (origin s : X86.State σ) (n : Nat) : Prop where
  keep : Stable origin s
  fail : dword s 0 = reject
  dec : dword s 1 = sizeWord n - sizeWord 1
  len : dword s 2 = sizeWord n

theorem SizeRegs.same (h : SizeRegs origin s n) (e : gpr t = gpr s) : SizeRegs origin t n :=
  ⟨h.keep.same e,by rw [dword,e]; exact h.fail,by rw [dword,e]; exact h.dec,
    by rw [dword,e]; exact h.len⟩

theorem SizeRegs.write (h : SizeRegs origin s n) {i : Reg} {v : Word}
    (e : gpr t = setReg (gpr s) i v) (free : i ∈ Scratch ∧ i ∉ ([0,1,2] : List Reg) := by decide) :
    SizeRegs origin t n := by
  obtain ⟨f,g⟩ := free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at g
  refine ⟨h.keep.write e f,?_,?_,?_⟩
  · rw [dword,e]; simp only [setReg,Ne.symm g.1,↓reduceIte]; exact h.fail
  · rw [dword,e]; simp only [setReg,Ne.symm g.2.1,↓reduceIte]; exact h.dec
  · rw [dword,e]; simp only [setReg,Ne.symm g.2.2,↓reduceIte]; exact h.len

end

def SizeExit (origin s : X86.State σ) (v : Word32) :=
  (Cursor lengthCode origin s 0x471 ∨ Cursor lengthCode origin s 0x485 ∨
    Cursor lengthCode origin s 0x492) ∧ Stable origin s ∧ dword s 0 = v

end Binary

end JobChannel.Broker.Linked
