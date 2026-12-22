import Kernel.Proofs.NicBarHeaderCode
import Kernel.Proofs.NicBarGroupOps

namespace Kernel.Proofs.Direct.NicBar.Header
open X86 X86.Helpers X86.Machine X86Proofs
open EntryRestore.Nic.Link (counter Output scaled_nat)
open LoaderBoundary.Direction (Guard mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {p : Addr} {op : UInt8} {r : Regs}

def word (v : Addr) := (v.setWidth 32).setWidth 64
def copyIndex (op : UInt8) (r : Regs) := Vector.set r 7 (word r[counter op])
def narrow (v : Addr) := ((v.setWidth 32) &&& 15).setWidth 64
def indexed (op : UInt8) (r : Regs) :=
  let u := copyIndex op r
  Vector.set u 7 (narrow u[7])
def toData (r : Regs) := Vector.set r 2 (word r[7])
def addressed (r : Regs) :=
  Vector.set (toData r) 2 (EntryRestore.Nic.Link.scaled (toData r)[2])

theorem indexed_keep (op : UInt8) (r : Regs) : KeepsRegs [7] r (indexed op r) := by
  intro j h other
  simp at other
  simp only [indexed,copyIndex,Vector.getElem_set_ne _ _ (Ne.symm other)]

theorem indexed_slot (op : UInt8) (r : Regs) :
    (indexed op r)[7].toNat = r[counter op].toNat % 16 := by
  have low (a : BitVec 32) : a &&& 15 = (a.setWidth 4).setWidth 32 := by bv_kernel
  simp only [indexed,copyIndex,Vector.getElem_set_self,narrow,word,low,BitVec.toNat_setWidth]
  omega

theorem addressed_keep (r : Regs) : KeepsRegs [2] r (addressed r) := by
  intro j h other
  simp at other
  simp only [addressed,toData,Vector.getElem_set_ne _ _ (Ne.symm other)]

theorem addressed_slot (small : r[7].toNat < 16) :
    (addressed r)[2].toNat = 64*r[7].toNat := by
  have val : (toData r)[2].toNat = r[7].toNat := by
    simp only [toData,Vector.getElem_set_self,word,BitVec.toNat_setWidth]
    omega
  rw [addressed,Vector.getElem_set_self,scaled_nat (toData r)[2] (by omega),val]

theorem Sites.indexedGuard (code : Sites p op) (ip : x.pc = p) :
    Guard 2 x (Output (p+2+3) (indexed op x.regs) x.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite code.copy (show 0 < 2 by decide)
      (show (some 0x89 : Option UInt8) ≠ some 0x55 by decide))
      (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun q => ?_
  have moved : ((Form.move32 (indexByte op)).eval ⟨p,x.regs,x.flags,x.ram⟩ q).regs =
      copyIndex op x.regs := by
    rcases code.which with rfl|rfl <;> rfl
  change Guard 1 ⟨p+2,((Form.move32 (indexByte op)).eval ⟨p,x.regs,x.flags,x.ram⟩ q).regs,
    x.flags,x.ram⟩ _
  rw [moved]
  exact .issue (mark _ _ _ (payloadSite code.index (by decide) (by decide))
    (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil)
      fun _ => .done ⟨rfl,rfl,rfl⟩

theorem scaleGuard (mov : Site p (Form.move32 0xfa)) (mul : Site (p+2) (PrepPci.shl32 0xe2 6))
    (ip : x.pc = p) :
    Guard 2 x (Output (p+2+3) (addressed x.regs) x.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite mov (by decide) (by decide))
      (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Guard 1 ⟨p+2,toData x.regs,x.flags,x.ram⟩ _
  exact .issue (mark _ _ _ (payloadSite mul (by decide) (by decide))
    (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil)
      fun _ => .done ⟨rfl,rfl,rfl⟩

theorem Sites.beforeOwner (code : Sites p op) (ip : x.pc = p) :
    Guard 4 x (Output (ownerPc p) (addressed (indexed op x.regs)) x.ram) := by
  apply (code.indexedGuard ip).bind (m := 2)
  rintro v ⟨pc,regs,mem⟩
  have cert := scaleGuard code.move code.scale pc
  rw [regs,mem] at cert
  exact cert

end Kernel.Proofs.Direct.NicBar.Header
