import Kernel.Proofs.BorrowFormsPollStackSites
import Kernel.Proofs.UserCopyRunSlotStack
import Kernel.Proofs.BorrowFormsPollDispatch

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Stack (t : Addr) : Prop where
  lo : 0x12201b8 ≤ t.toNat
  hi : t.toNat ≤ 0x123fff0

variable {t ret : Addr} {x y : View}

theorem Stack.down (st : Stack t) (k : Nat) (hk : k ≤ 440) :
    (t - bump k).toNat = t.toNat - k := by
  have val : (bump k).toNat = k := addr_nat (by omega)
  have le : bump k ≤ t := BitVec.le_def.mpr (by rw [val]; have := st.lo; omega)
  rw [BitVec.toNat_sub_of_le le,val]

theorem Stack.inside (st : Stack t) (k n : Nat) (hk : k ≤ 440) (fit : n ≤ k+8) :
    Inside Workspace (t - bump k) n := by
  have := st.lo
  have := st.hi
  unfold Inside
  rw [st.down k hk]
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.saves (st : Stack t) : Inside Workspace (t-48) 56 :=
  st.inside 48 56 (by decide) (by decide)

theorem saveSites : Direct.UserCopy.SaveSites 0x208691 :=
  ⟨ip208691.bytes,ip208692.bytes,ip208695.bytes,ip208697.bytes,
    ip208699.bytes,ip20869b.bytes,ip20869d.bytes⟩

theorem popSites : Direct.UserCopy.PopSites 0x2088bb :=
  ⟨ip2088bb.bytes,ip2088bc.bytes,ip2088be.bytes,ip2088c0.bytes,
    ip2088c2.bytes,ip2088c4.bytes,ip2088c5.bytes⟩

theorem save (st : Stack t) (pc : x.pc = 0x208691) (sp : x.regs[4] = t) :
    Cert 7 x (Direct.UserCopy.Pushed 0x208691 (t-48) x) :=
  UserCopy.saveAt saveSites pc (by rw [sp,BitVec.sub_add_cancel]) st.saves

theorem saved_words (st : Stack t) (word : memLoad x.ram t 64 = ret) :
    Direct.UserCopy.Words (t-48) ret x (Direct.UserCopy.saved (t-48) x) :=
  UserCopy.saved_words st.saves (by rw [BitVec.sub_add_cancel]; exact word)

structure Exit (t ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = t+8
  ax : z.regs[0] = y.regs[0]
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  ram : z.ram = y.ram

theorem unreserve (pc : y.pc = 0x2088b4) (sp : y.regs[4] = t-344) :
    Cert 1 y (fun z => z.pc = 0x2088bb ∧ z.regs[4] = t-48 ∧
      z.regs[0] = y.regs[0] ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip2088b4 with [sp]
  apply Cert.done
  refine ⟨rfl,?_,by simp,rfl⟩
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem restore (st : Stack t) (low : ret.toNat < 2^30)
    (pc : y.pc = 0x2088b4) (sp : y.regs[4] = t-344)
    (w : Direct.UserCopy.Words (t-48) ret x y.ram) : Cert 8 y (Exit t ret x y) := by
  apply (unreserve pc sp).bind (m := 7)
  rintro z ⟨ip,stack,ax,mem⟩
  apply (UserCopy.restoreAt (x := x) popSites ip stack st.saves low (mem.symm ▸ w)).weaken
  intro u r
  refine ⟨r.pc,?_,(r.regs 0 (by decide) (by decide)).trans ax,r.bx,r.bp,r.r12,r.r13,
    r.r14,r.r15,r.mem.trans mem⟩
  rw [r.sp]
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

structure BeforeRead (t : Addr) (x y : View) : Prop where
  pc : y.pc = 0x2086c6
  sp : y.regs[4] = t-344
  bp : y.regs[5] = t-8
  di : y.regs[7] = x.regs[7]
  si : y.regs[6] = t-344
  dx : y.regs[2] = x.regs[6]
  cx : y.regs[1] = x.regs[2] <<< 3
  bx : y.regs[3] = x.regs[6]
  r12 : y.regs[12] = x.regs[1]
  r13 : y.regs[13] = x.regs[2]
  r14 : y.regs[14] = x.regs[7]
  r15 : y.regs[15] = x.regs[2] <<< 3
  ram : y.ram = Direct.UserCopy.saved (t-48) x

theorem prepare (p : Direct.UserCopy.Pushed 0x208691 (t-48) x y) :
    Cert 9 y (BeforeRead t x) := by
  have pc : y.pc = 0x20869e := p.pc
  have bp : y.regs[5] = t-8 := by rw [p.bp]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have di := p.regs 7 (by decide) (by decide)
  have si := p.regs 6 (by decide) (by decide)
  have dx := p.regs 2 (by decide) (by decide)
  have cx := p.regs 1 (by decide) (by decide)
  apply Cert.atPc pc
  slot_step ip20869e with [Form.subImm32,p.sp]
  slot_step ip2086a5 with [cx]
  slot_step ip2086a8 with [dx]
  slot_step ip2086ab with [si]
  slot_step ip2086ae with [di]
  slot_step ip2086b1 with [dx]
  slot_step ip2086b9 with [bp]
  slot_step ip2086c0 with []
  slot_step ip2086c3 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,p.mem⟩
  all_goals simp [bp,di,BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
