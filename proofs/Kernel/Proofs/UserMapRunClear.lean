import Kernel.Proofs.UserMapRunClearSites
import Kernel.Proofs.SlotContents

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def leaves (s : Fin 16) := Window (table s 3).toNat 0x40000

theorem leaves_workspace (s : Fin 16) : Inside Workspace (table s 3) 0x40000 := by
  have lo := (SlotInit.bounds s 3 (by decide)).1
  have base := (table_geometry s (p := 3) (by decide)).1
  have last := table_geometry s (p := 66) (by decide)
  exact ⟨by omega, by omega, fun p l h => by unfold Workspace; omega⟩

def next (i : Nat) : Addr := if i = 32768 then 0x205684 else 0x205670

structure Clearing (s : Fin 16) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = next i
  ptr : y.regs[1] = table s 3
  index : y.regs[2] = bump i
  regs : KeepsRegs [2] x.regs y.regs
  filled : ZeroPage.initialized (table s 3) i y.ram
  outside : Frame (fun p => ¬ leaves s p) x.ram y.ram

variable {s : Fin 16} {x y : View} {i : Nat}

theorem cycle (hi : i < 32768) (h : Clearing s x i y) : Cert 4 y (Clearing s x (i+1)) := by
  have pc : y.pc = 0x205670 := h.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have safe := leaves_workspace s
  have bounds := safe.1
  have write : Inside Workspace (table s 3 + BitVec.ofNat 64 (8*i)) 8 := safe.sub _ _ (by omega)
  apply Cert.atPc pc
  direct_step ip205670
  · simp only [h.ptr,h.index,scaled]; exact write
  reg_step ip205678 with [h.index,bump_next]
  reg_step ip20567b with [h.index,bump_next]
  direct_jcc ip205682 to 0x205670 else 0x205684
  apply Cert.done
  simp only [h.ptr,scaled]
  have addr : (ZeroPage.offset (table s 3) i).toNat = (table s 3).toNat + 8*i :=
    addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 32768) (i+1) hi (by decide) 0x205670 0x205684
  · simp [h.ptr]
  · simp
  · intro j hj ne
    have hj' : 2 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact h.regs j hj ne
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (ZeroPage.offset (table s 3) j).toNat = (table s 3).toNat + 8*j :=
        addr_sum _ _ (by omega)
      exact (h.filled j lt).past (ZeroPage.offset (table s 3) i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (ZeroPage.offset (table s 3) i) 0#64 h.outside (by omega)
      fun _ out lo up => out (by unfold leaves Window; omega)

abbrev Cleared (s : Fin 16) (x y : View) := Clearing s x 32768 y

theorem clear (s : Fin 16) (pc : x.pc = 0x205670) (ptr : x.regs[1] = table s 3)
    (index : x.regs[2] = 0) : Cert (4*32768) x (Cleared s x) :=
  Cert.iterate (Clearing s x) (fun lt => cycle lt) (i := 0) 32768 rfl
    ⟨pc,ptr,index,KeepsRegs.refl _ _,fun _ h => by omega,Frame.refl _⟩

theorem leaf_address (s : Fin 16) {p : Nat} (lo : 3 ≤ p) (hi : p < 67) (j : Fin 512) :
    cell s p j = ZeroPage.offset (table s 3) ((p-3)*512+j.val) := by
  have base := (table_geometry s (p := 3) (by decide)).1
  have pos := cell_geometry s hi j
  rw [addr_eq,ZeroPage.offset,addr_sum _ _ (by omega)]
  omega

theorem Cleared.leaf (h : Cleared s x y) {p : Nat} (lo : 3 ≤ p) (hi : p < 67) (j : Fin 512) :
    WordAt y.ram (cell s p j) 0 := by
  rw [leaf_address s lo hi j]
  exact h.filled _ (by omega)

theorem Cleared.installed (h : Cleared s x y)
    (head : ∀ p, p < 3 → ∀ j, WordAt x.ram (cell s p j)
      (initialWord s 0x1a02023 SlotInit.shared p j)) : SlotInit.Installed s y.ram := by
  intro p hp j
  by_cases small : p < 3
  · refine (head p small j).frame h.outside ?_
    intro k hk
    have base := (table_geometry s (p := 3) (by decide)).1
    have pos := cell_geometry s hp j
    unfold leaves Window
    rw [addr_sum _ _ (by omega)]
    omega
  · have zero : initialWord s 0x1a02023 SlotInit.shared p j = 0 := by
      simp [initialWord,nextPage,show p ≠ 0 by omega,show p ≠ 1 by omega,show p ≠ 2 by omega]
    rw [zero]
    exact h.leaf (by omega) hp j

end Kernel.Proofs.Direct.UserMap
