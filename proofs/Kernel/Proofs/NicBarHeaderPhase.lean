import Kernel.Proofs.NicBarHeaderIndex

namespace Kernel.Proofs.Direct.NicBar.Header
open X86 X86.Helpers X86.Machine X86Proofs
open EntryRestore.Nic.Link (counter Output)
open LoaderBoundary.Direction (Guard mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {p : Addr} {op : UInt8} {r : Regs}

def lowBit (v : Addr) := ((v.setWidth 32) &&& 1).setWidth 64
def copiedFlags (r : Regs) := Vector.set r 2 (word r[8])
def ownerBit (r : Regs) := Vector.set (copiedFlags r) 2 (lowBit (copiedFlags r)[2])
def copiedCount (op : UInt8) (r : Regs) := Vector.set r 6 (word r[counter op])
def shifted (op : UInt8) (r : Regs) :=
  let a := copiedCount op r
  Vector.set a 6 (((a[6].setWidth 32) >>> 4).setWidth 64)
def countBit (op : UInt8) (r : Regs) :=
  Vector.set (shifted op r) 6 (lowBit (shifted op r)[6])
def compared (op : UInt8) (r : Regs) := countBit op (ownerBit r)

theorem lowBit_nat (a : Addr) : (lowBit a).toNat = a.toNat % 2 := by
  have low (v : BitVec 32) : v &&& 1 = (v.setWidth 1).setWidth 32 := by bv_kernel
  simp only [lowBit,low,BitVec.toNat_setWidth]
  omega

theorem compared_keep (op : UInt8) (r : Regs) :
    KeepsRegs [2,6] r (compared op r) := by
  intro j hj ne
  simp at ne
  simp (disch := omega) only [compared,countBit,shifted,copiedCount,ownerBit,copiedFlags,
    Vector.getElem_set_ne]

theorem compared_owner (op : UInt8) (r : Regs) :
    (compared op r)[2].toNat = r[8].toNat % 2 := by
  simp only [compared,countBit,shifted,copiedCount,ownerBit,copiedFlags,
    Vector.getElem_set_ne _ _ (show 6 ≠ 2 by decide),Vector.getElem_set_self,
    lowBit_nat,word,BitVec.toNat_setWidth]
  omega

theorem Sites.compared_count (code : Sites p op) (r : Regs) :
    (compared op r)[6].toNat = r[counter op].toNat / 16 % 2 := by
  have kept : (ownerBit r)[counter op] = r[counter op] := by
    rcases code.which with rfl|rfl
    · change (ownerBit r)[3] = r[3]
      simp [ownerBit,copiedFlags]
    · change (ownerBit r)[0] = r[0]
      simp [ownerBit,copiedFlags]
  simp only [compared,countBit,shifted,copiedCount,Vector.getElem_set_self,
    lowBit_nat,word,kept,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

theorem Sites.ownerBitGuard (code : Sites p op) (ip : x.pc = checkPc p) :
    Guard 2 x (Output (checkPc p+3+3) (ownerBit x.regs) x.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite code.flags (by decide) (by decide))
    (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun _ => ?_
  change Guard 1 ⟨checkPc p+3,copiedFlags x.regs,x.flags,x.ram⟩ _
  exact .issue (mark _ _ _ (payloadSite code.mask (by decide) (by decide))
    (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil)
      fun _ => .done ⟨rfl,rfl,rfl⟩

theorem Sites.phaseGuard (code : Sites p op) (ip : x.pc = checkPc p+3+3) :
    Guard 3 x (Output (checkPc p+3+3+2+3+3) (countBit op x.regs) x.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  let a : View := ⟨checkPc p+3+3,x.regs,x.flags,x.ram⟩
  refine .issue (mark _ _ _ (payloadSite code.count (show 0 < 2 by decide)
      (show (some 0x89 : Option UInt8) ≠ some 0x55 by decide))
      (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun q => ?_
  have moved : ((Form.move32 (phaseByte op)).eval a q).regs = copiedCount op x.regs := by
    rcases code.which with rfl|rfl <;> rfl
  change Guard 2 ⟨checkPc p+3+3+2,((Form.move32 (phaseByte op)).eval a q).regs,x.flags,x.ram⟩ _
  rw [moved]
  refine .issue (mark _ _ _ (payloadSite code.shift (by decide) (by decide))
    (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil) fun t => ?_
  let b : View := ⟨checkPc p+3+3+2,copiedCount op x.regs,x.flags,x.ram⟩
  let flags := ((FsRecovery.Inode.shr32 0xee 4).eval b t).flags
  change Guard 1 ⟨checkPc p+3+3+2+3,shifted op x.regs,flags,x.ram⟩ _
  exact .issue (mark _ _ _ (payloadSite code.phase (by decide) (by decide))
    (by intro v _; exact dfBit_store _ v.flags)) rfl trivial (fun _ => .nil)
      fun _ => .done ⟨rfl,rfl,rfl⟩

abbrev busy (op : UInt8) (r : Regs) := r[8].toNat % 2 ≠ r[counter op].toNat / 16 % 2

theorem Sites.cmp (code : Sites p op) (r : Regs) :
    condHolds 5 (cmpSpec ((compared op r)[6].setWidth 32) ((compared op r)[2].setWidth 32)) =
      true ↔ busy op r := by
  rw [neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne]
  have eq (a b : BitVec 32) : (a = b) ↔ a.toNat = b.toNat :=
    ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  unfold busy Ne
  rw [eq,BitVec.toNat_setWidth,BitVec.toNat_setWidth,code.compared_count,compared_owner]
  omega

theorem Sites.compareGuard (code : Sites p op) (ip : x.pc = checkPc p) :
    Guard 6 x (fun y => Output (jumpPc p) (compared op x.regs) x.ram y ∧
      (condHolds 5 (StatusFlags.ofRFLAGS y.flags) = true ↔ busy op x.regs)) := by
  apply (code.ownerBitGuard ip).bind (m := 4)
  rintro v ⟨pc,regs,ram⟩
  apply (code.phaseGuard pc).bind (m := 1)
  rintro u ⟨pc',regs',ram'⟩
  rw [regs] at regs'
  rw [ram] at ram'
  refine .issue (mark _ _ _ (payloadSite code.compare (by decide) (by decide))
    (by intro v _; exact dfBit_store _ v.flags)) pc' trivial (fun _ => .nil)
      fun _ => .done ⟨⟨?_,regs',ram'⟩,?_⟩
  · exact congrArg (fun a : Addr => a+2) pc'
  · change condHolds 5 (StatusFlags.ofRFLAGS
      ((cmpSpec (u.regs[6].setWidth 32) (u.regs[2].setWidth 32)).store u.flags)) = true ↔ _
    rw [StatusFlags.ofRFLAGS_store,regs']
    exact code.cmp x.regs

end Kernel.Proofs.Direct.NicBar.Header
