import Kernel.Proofs.ProcessSetupMkdirCopy
import Kernel.Proofs.UserMapRunValues

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.PageTable
open SlotModel.FsRun.Resolve
open Direct.UserCopy.Str (Outcome Nonzero byte pa)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x y : View} {m n : Ram} {k : Nat} {v : Addr}

theorem Source.frame (src : Source m) (tree : UserState.Tree m 1)
    (pages : Frame (SlotInit.pages 1) m n)
    (slot : Frame (c6iMetalLayout.slotRange 1).contains m n) : Source n := by
  intro j hj
  have bound : j < 10 := hj
  have addr : (bump (0x10002c0d0+j)).toNat = 0x10002c0d0+j := addr_nat (by omega)
  have value := src j hj
  rw [← addr] at value ⊢
  obtain ⟨hit,get⟩ := (UserMap.value_iff tree _ _).mp value
  apply (UserMap.value_iff (tree.frame pages) _ _).mpr
  rw [(UserMap.translate_frame _ pages).1]
  exact ⟨hit,(slot _ (userByteAddress_in_slot (UserMap.translate_byte tree hit))).trans get⟩

def Translated (y : View) : Prop :=
  ∀ j (hj : j < binPath.length), pa 1 y j ≠ 0 ∧ byte 1 y j = binPath[j]

theorem Source.translated (src : Source y.ram) (tree : UserState.Tree y.ram 1)
    (addr : y.regs[2] = 0x10002c0d0) : Translated y := by
  intro j hj
  have bound : j < 10 := hj
  have eq : (y.regs[2]+bump j).toNat = 0x10002c0d0+j := by
    rw [addr]
    exact addr_sum 0x10002c0d0 j (by change 0x10002c0d0 + j < 2^64; omega)
  have value := src j hj
  rw [← eq] at value
  obtain ⟨hit,get⟩ := (UserMap.value_iff tree _ _).mp value
  refine ⟨hit,?_⟩
  unfold byte pa
  rw [get]
  rfl

theorem Translated.nul (h : Translated y) : byte 1 y 9 = 0 := (h 9 (by decide)).2

theorem Translated.before (h : Translated y) : Nonzero 1 y 9 := by
  have nz : ∀ i : Fin 9, binPath[i.val]'(show i.val < 10 by omega) ≠ 0 := by decide +kernel
  intro j hj
  rw [(h j (by change j < 10; omega)).2]
  exact nz ⟨j,hj⟩

theorem Translated.result (h : Translated y) (cap : y.regs[1] = 256)
    (out : Outcome 1 y k v) : k = 10 ∧ v = bump 9 := by
  cases out with
  | full nz => exact (nz 9 (by rw [cap]; decide) h.nul).elim
  | miss _ _ nz absent =>
    have le : k ≤ 9 := Nat.le_of_not_gt fun lt => nz 9 lt h.nul
    exact ((h k (by change k < 10; omega)).1 absent).elim
  | nul j _ nz nul =>
    have le : j ≤ 9 := Nat.le_of_not_gt fun lt => nz 9 lt h.nul
    have ge : 9 ≤ j := Nat.le_of_not_gt fun lt => h.before j lt nul
    obtain rfl : j = 9 := by omega
    exact ⟨rfl,rfl⟩

theorem copyBin : CopyBin := by
  intro x y z s ret call st target caller buf layout tree back arg src post
  have stack := call.frame st
  have high := st.hi
  have pages : Frame (SlotInit.pages 1) x.ram y.ram := by
    have low := (BootPT.slot_bounds 1).1
    apply stack.mono
    intro p hp
    unfold SlotInit.pages Window at hp
    unfold Window
    omega
  have slot : Frame (c6iMetalLayout.slotRange 1).contains x.ram y.ram := by
    apply stack.mono
    intro p hp
    have := (UserState.slot_high hp).1
    unfold Window
    omega
  have moved := src.frame tree pages slot
  have exactBytes := moved.translated (tree.frame pages) (call.path.trans arg)
  have copy := call.copied st buf target post
  obtain ⟨k,pr,out⟩ := post.result
  obtain ⟨rfl,len⟩ := exactBytes.result call.count out
  have written (j : Nat) (hj : j < binPath.length) :
      peek z.ram (x.regs[2]+bump j) = some binPath[j] := by
    rw [← call.buf,← (exactBytes j hj).2]
    exact (pr.bytes j hj).2.2
  refine ⟨copy,len,⟨by decide,written 9 (by decide),?_⟩,?_⟩
  · intro j hj
    have bound : j < binPath.length := by change j < 10; omega
    exact ⟨_,written j bound,(exactBytes j bound).2 ▸ exactBytes.before j hj⟩
  · intro j hj
    exact PrepParams.byte_load (written j hj)

end Kernel.Proofs.Direct.ProcessSetup
