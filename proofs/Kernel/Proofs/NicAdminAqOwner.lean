import Kernel.Proofs.NicAdminAqHeader
import Kernel.Proofs.NicAdminMark

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {a : Addr} {h : Nat} {flag : BitVec 8}

theorem ownerOffset (pc : x.pc = 0x209def) (hh : h < 13)
    (tag : x.regs[13] = bump h) (di : x.regs[7] = a)
    (buf : Inside Workspace a 64) (byte : memLoad x.ram (a+3) 8 = flag) :
    GuardPath 3 x (fun y => y.pc = 0x209df9 ∧ y.regs[0].setWidth 8 = flag ∧
      y.regs[1] = bump (h*64) ∧ KeepsRegs [0,1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardPath.atPc pc
  path_reg ip209def with [Form.read8,di]
  · exact (buf.sub 3 1 (by decide)).mono fun _ hp => .inl hp
  path_reg ip209df3 with [Form.move32X,tag]
  path_reg ip209df6 with [PrepPci.shl32]
  refine GuardPath.done ⟨rfl,?_,?_,?_,rfl⟩
  · simpa using byte
  · simp only [Vector.getElem_set_self]
    exact shifted hh _ _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem ownerAddress (hh : h < 13) (si : x.regs[6] = 0x1601000)
    (cx : x.regs[1] = bump (h*64)) :
    x.ea (.sib 6 (some 1) 0 (.d8 3)) 4 = Tx.adminSqEntryAddr h + 3 := by
  change x.regs[6] + (x.regs[1] <<< (0 : Nat)) + 3#64 = _
  rw [si,cx,BitVec.shiftLeft_zero,BitVec.add_comm 0x1601000]
  exact congrArg (fun p => p + 3#64) (entryAdd hh)

theorem ownerStore (pc : x.pc = 0x209df9) (hh : h < 13) (si : x.regs[6] = 0x1601000)
    (cx : x.regs[1] = bump (h*64)) (al : x.regs[0].setWidth 8 = flag) :
    GuardPath 1 x (fun y => y.pc = 0x209dfd ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (Tx.adminSqEntryAddr h + 3) flag) := by
  have addr := ownerAddress hh si cx
  refine GuardPath.issue (.inr dma209df9) pc ?_ fun _ => ?_
  · change Inside Dma (x.ea (.sib 6 (some 1) 0 (.d8 3)) 4) 1
    rw [addr]
    exact (adminInside h).sub 3 1 (by decide)
  · apply GuardPath.done
    refine ⟨?_,rfl,?_⟩
    · change x.pc + 4 = 0x209dfd
      rw [pc]; rfl
    · change memStore x.ram (x.ea (.sib 6 (some 1) 0 (.d8 3)) 4)
        (x.regs[0].setWidth 8) = _
      rw [addr,al]

structure Published (h : Nat) (flag : BitVec 8) (x y : View) : Prop where
  pc : y.pc = 0x209dfd
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = memStore x.ram (Tx.adminSqEntryAddr h + 3) flag

theorem putOwner (pc : x.pc = 0x209def) (hh : h < 13) (si : x.regs[6] = 0x1601000)
    (tag : x.regs[13] = bump h) (di : x.regs[7] = a)
    (buf : Inside Workspace a 64) (byte : memLoad x.ram (a+3) 8 = flag) :
    GuardPath 4 x (Published h flag x) := by
  refine (ownerOffset pc hh tag di buf byte).bind (m := 1) ?_
  rintro y ⟨yp,al,cx,yr,ym⟩
  refine (ownerStore yp hh ((yr 6 (by decide) (by decide)).trans si) cx al).weaken ?_
  rintro z ⟨zp,zr,zm⟩
  exact ⟨zp,by rw [zr]; exact yr,by rw [zm,ym]⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
