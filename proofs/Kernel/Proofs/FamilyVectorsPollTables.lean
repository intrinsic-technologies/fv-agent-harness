import Kernel.Proofs.FamilyVectorsPollLoop
import Kernel.Proofs.FsRunActive
import Kernel.Proofs.FsRunEmpty
import Kernel.Proofs.FamilyVectorsPollRetry

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t : Addr} {k : Nat} {m : Ram}

theorem slot_addr (i : Fin 16) (d : Fin 32) :
    fieldAddr i (0x308 + 4*d.val) = fdAddr KernelLinkMap.pinned i d := by
  apply BitVec.eq_of_toNat_eq
  rw [field_nat i (by omega),FsRecovery.descriptor_nat]
  omega

open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved) in
theorem AtRetryHandler.pollInvalid {sp : Addr} {xs a : View} (h : AtRetryHandler i sp xs a)
    (st : sp = 0x123fec8 ∨ sp = 0x123fea8) (nr : procWord i xs.ram 14 = 30)
    (words : ∀ j, j < 22 → saved a (512+8*j) = procWord i xs.ram j)
    (big : 32 < (count a).toNat) :
    Cert 4 a (fun z => z.pc = 0x20858a ∧ z.regs[4] = sp + 8 ∧ z.regs[0] = invalid ∧
      KeepsRegs [0,4] a.regs z.regs ∧ z.ram = a.ram) := by
  have pc : a.pc = 0x208680 := by rw [h.pc,nr]; rfl
  have cntEq : a.regs[2] = count a := h.second.trans (words 10 (by decide)).symm
  apply (SysTransition.poll_size (x := a) pc).bind (m := 1)
  intro z p
  have atRet : z.pc = 0x2088c5 := by rw [p.pc,cntEq,ite_eq_left big]
  have top : z.sp = sp := (p.keep 4 (by decide) (by decide)).trans h.spAt
  have inside : Inside Inputs sp 8 := by
    have hs : Stack sp := by
      rcases st with rfl | rfl
      · exact ⟨by decide,by decide⟩
      · exact ⟨by decide,by decide⟩
    have := hs.lo
    have := hs.hi
    exact ⟨by omega,by omega,fun p lo hi => Workspace.input (.inr (.inl ⟨by omega,by omega⟩))⟩
  refine Cert.retTo ip2088c5 0x20858a (by decide) atRet (top.symm ▸ inside)
    (by rw [p.ram,top,h.ret]) (.done ⟨rfl,?_,?_,?_,p.ram⟩)
  · change (Vector.set z.regs 4 (z.sp+8))[4] = _
    rw [Vector.getElem_set_self,top]
  · change (Vector.set z.regs 4 (z.sp+8))[0] = _
    rw [Vector.getElem_set_ne _ _ (by decide),p.ax]
  · intro j hj clean
    have ne : 4 ≠ j := by simp at clean; omega
    change (Vector.set z.regs 4 (z.sp+8))[j] = _
    rw [Vector.getElem_set_ne _ _ ne,p.keep j hj (by simp at clean ⊢; omega)]

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.AtRetryHandler.pollInvalid
end Kernel.Proofs.Direct.SlotModel.StackCopy
