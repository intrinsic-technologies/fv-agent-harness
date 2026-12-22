import Kernel.Proofs.Loop
import Kernel.Proofs.ZeroSites

namespace Kernel.Proofs.Direct.ZeroPage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def offset (a : Addr) (i : Nat) : Addr := a + BitVec.ofNat 64 (8*i)

def next (i : Nat) : Addr := if i = 512 then 0x206f84 else 0x206f70

def initialized (base : Addr) (i : Nat) (m : Ram) :=
  ∀ j, j < i → WordAt m (offset base j) 0

def away (a : Addr) (p : Addr) := ¬ Window a.toNat 4096 p

structure Loop (a : Addr) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = next i
  arg : y.regs[0] = a
  index : y.regs[1] = bump i
  regs : KeepsRegs [0,1] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  exit : i = 512 → y.flags = (cmpSpec 512#64 512#64).store x.flags
  filled : initialized a i y.ram
  outside : Frame (away a) x.ram y.ram

variable {a : Addr} {x y : View} {i : Nat}

theorem cycle (safe : Inside Workspace a 4096) (hi : i < 512)
    (h : Loop a x i y) : Cert 4 y (Loop a x (i+1)) := by
  have pc : y.pc = 0x206f70 := h.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have bounds := safe.1
  have area : Inside Workspace (offset a i) 8 := safe.sub _ _ (by omega)
  have write : Inside Workspace (a + BitVec.ofNat 64 (8*i)) 8 := area
  apply Cert.atPc pc
  direct_step ip206f70
  · simp only [h.arg,h.index,scaled]; exact write
  reg_step ip206f78 with [h.index,bump_next]
  reg_step ip206f7b with [h.index,bump_next]
  direct_jcc ip206f82 to 0x206f70 else 0x206f84
  apply Cert.done
  simp only [h.arg,scaled]
  obtain ⟨f,fl⟩ := h.flags
  have addr : (offset a i).toNat = a.toNat + 8*i := addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 512) (i+1) hi (by decide) 0x206f70 0x206f84
  · simp [h.arg]
  · simp
  · intro j hj ne
    have hj' : 1 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact h.regs j hj ne
  · rw [fl,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro e
    rw [fl,Form.overwrite,e]
    rfl
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (offset a j).toNat = a.toNat + 8*j := addr_sum _ _ (by omega)
      exact (h.filled j lt).past (offset a i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (offset a i) 0#64 h.outside (by omega)
      fun _ out lo up => out (by unfold Window; omega)

end Kernel.Proofs.Direct.ZeroPage
