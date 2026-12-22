import Kernel.Proofs.PrepMapSafeSites
import Kernel.Proofs.PrepMapStack
import Kernel.Proofs.PrepRamGuards

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {l : Loader} {x y : View} {m : Ram} {a ret : Addr} {n : Nat}
variable {r : PhysRange}

theorem Stack.slot (h : Stack m) (lo : 0x123fee0 ≤ a.toNat) (hi : a.toNat+n ≤ 0x1240000) :
    PrepCert.Store m a n := by
  apply PrepRam.stack_store_of_backed _ (by omega) hi
  intro p hp
  apply h
  change a.toNat ≤ p.toNat ∧ p.toNat < a.toNat+n at hp
  change 0x123fee0 ≤ p.toNat ∧ p.toNat < 0x1240000
  omega

structure SafeReturn (x : View) (a : Addr) (r : PhysRange) (ret : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fef0
  ax : y.regs[0] = 1
  keep : KeepsRegs [0,1,4,6] x.regs y.regs
  mem : y.ram = saveSpan x.ram x.regs[5] a r

theorem SafeReturn.stored (h : SafeReturn x a r ret y) (slot : Slot a) : Stored y.ram a r :=
  h.mem.symm ▸ saveSpan_stored slot _ _ _

namespace Safe

theorem finish {pc next : Addr}
    (pop : PrepCert.Site pc (PrepCert.Form.pop 0x5d))
    (leave : PrepCert.Site next PrepCert.Form.ret) (fall : pc + 1 = next)
    (slot : Slot a) (stack : Stack x.ram) (text : inText ret)
    (saved : memLoad x.ram 0x123fee8 64 = ret)
    (ip : y.pc = pc) (sp : y.regs[4] = 0x123fee0) (ax : y.regs[0] = 1)
    (keep : KeepsRegs [0,1,4,5,6] x.regs y.regs)
    (mem : y.ram = saveSpan x.ram x.regs[5] a r) :
    PrepCert.Cert w l 2 y (SafeReturn x a r ret) := by
  have stack' : Stack y.ram := mem.symm ▸ stack.save _ _ _
  have bp : memLoad y.ram 0x123fee0 64 = x.regs[5] := by
    rw [mem,saveSpan_bp slot]
  have rd : memLoad y.ram 0x123fee8 64 = ret := by rw [mem,saveSpan_ret slot,saved]
  have pc' := (congrArg (· + 1) ip).trans fall
  have rsp : y.regs[4]+8 = 0x123fee8 := by rw [sp]; rfl
  let rs : Regs := Vector.set (Vector.set y.regs 4 (y.regs[4]+8)) 5
    (memLoad y.ram y.regs[4] 64)
  have sp' : rs[4] = 0x123fee8 := by
    simp [rs]
    exact rsp
  have text' : inText (y.pc+1) := by rw [pc']; exact leave.bytes.1
  refine .issue pop ip ?_ fun _ => ⟨text',trivial,?_⟩
  · change PrepCert.Read y.ram y.regs[4] 8
    rw [sp]; exact (stack'.slot (by decide) (by decide)).1
  · change PrepCert.Cert w l 1 ⟨y.pc+1,rs,y.flags,y.ram⟩ _
    have top : memLoad y.ram rs[4] 64 = ret := by rw [sp',rd]
    refine .issue leave pc' ?_ fun _ => ⟨?_,trivial,.done ⟨top,?_,?_,?_,mem⟩⟩
    · change PrepCert.Read y.ram rs[4] 8 ∧ (memLoad y.ram rs[4] 64).toNat < 2^30
      rw [top,sp']
      exact ⟨(stack'.slot (by decide) (by decide)).1,Nat.lt_trans text.2 (by decide)⟩
    · change inText (memLoad y.ram rs[4] 64)
      rw [top]; exact text
    · change (Vector.set rs 4 (rs[4]+8))[4] = 0x123fef0
      rw [Vector.getElem_set_self,sp']; rfl
    · change (Vector.set rs 4 (rs[4]+8))[0] = 1
      simp [rs,ax]
    · intro j hj fresh
      change (Vector.set rs 4 (rs[4]+8))[j] = x.regs[j]
      by_cases rbp : j = 5
      · subst j
        simp [rs,sp]
        exact bp
      · have ne4 : 4 ≠ j := by simp at fresh; omega
        have ne5 : 5 ≠ j := Ne.symm rbp
        simpa [rs,Vector.getElem_set,ne4,ne5] using
          keep j hj (by simp at fresh ⊢; omega)

end Safe

end Kernel.Proofs.Direct.PrepMap
