import Kernel.Proofs.BorrowFormsChain
import Kernel.Proofs.RegistryPCMixed
import Kernel.Proofs.BorrowFormsCopy
import Kernel.Proofs.BorrowFormsGuard

namespace Kernel.Proofs.Direct.Console.Masked
open X86 X86.Helpers X86.Machine X86Proofs NicExec Borrow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {x : View} {i : Nat}

def WithControl (x : View) (Q : View → Prop) (y : View) : Prop :=
  Q y ∧ clearStatusFlags y.flags = clearStatusFlags x.flags

theorem advance_mac (pc : x.pc = 0x208c1d) (cx : x.regs[1] = bump i) (hi : i < 6) :
    GuardCert 3 x (WithControl x (Backedge x i 6 0x208c11 0x208c24)) := by
  apply GuardCert.atPc pc
  guard_step ip208c1d with [cx]
  guard_step ip208c1f with []
  refine GuardCert.jcc ip208c22 0x208c11 0x208c24 (by decide +kernel) rfl (by decide) rfl
    (.done ⟨⟨?_,?_,?_,rfl⟩,?_⟩)
  · simp only [StatusFlags.ofRFLAGS_store]
    exact next_pc _ _ hi (by decide)
  · rw [Vector.getElem_set_self]
    exact step_index hi
  · intro j hj k
    simp at k
    simp [Ne.symm k]
  · simp only [clearStatusFlags_store]

theorem online (pc : x.pc = 0x208c04) : GuardCert 2 x (WithControl x (OnlinePost x)) := by
  apply GuardCert.atPc pc
  let v := x.regs[0].setWidth 32
  let rs := Vector.set x.regs 0 ((negSpec v).1.setWidth 64)
  let fs := (negSpec v).2.store x.flags
  refine .issue ip208c04 rfl trivial (fun _ => .nil) (fun _ => ?_)
  change GuardCert 1 ⟨0x208c06,rs,fs,x.ram⟩ _
  refine .issue ip208c06 rfl trivial (fun _ => .nil) (fun _ => .done ⟨⟨rfl,rfl,?_,?_⟩,?_⟩)
  · let a := rs[0].setWidth 32
    change (Vector.set rs 0 ((sbbSpec (StatusFlags.ofRFLAGS fs).CF a a).1.setWidth 64))[0] = _
    rw [Vector.getElem_set_self,self_mask]
    unfold fs
    rw [StatusFlags.ofRFLAGS_store]
    change (if decide (v ≠ 0) then (0xffffffff : BitVec 32) else 0).setWidth 64 =
      if v = 0 then 0 else 0xffffffff
    by_cases h : v = 0#32 <;> simp [h]
  · intro j hj ne
    simp at ne
    change (Vector.set rs 0 _)[j] = _
    rw [Vector.getElem_set_ne _ _ (Ne.symm ne)]
    exact Vector.getElem_set_ne _ _ (Ne.symm ne)
  · simp only [Effect.apply,Form.sbb32,Form.alu,fs,clearStatusFlags_store]

end Kernel.Proofs.Direct.Console.Masked

namespace Kernel.Proofs.Registry.PC
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_mixed Borrow.stage_start
registry_mixed Console.Masked.advance_mac
registry_mixed Console.Masked.online

end Kernel.Proofs.Registry.PC
