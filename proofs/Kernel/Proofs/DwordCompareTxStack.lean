import Kernel.Proofs.DwordCompareStackSites

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {a ret : Addr} {x y : View} {r : Regs} {m n : Ram} {len : Nat}

structure Area (a : Addr) (len : Nat) : Prop where
  lo : 0x1220000 ≤ a.toNat
  hi : a.toNat + len ≤ 0x1240000

theorem Area.inside (h : Area a len) : Inside Workspace a len :=
  ⟨Nat.le_trans h.hi (by decide),Nat.le_trans (by decide) h.lo,
    fun _ p q => .inr (.inl ⟨Nat.le_trans h.lo p,Nat.lt_of_lt_of_le q h.hi⟩)⟩

theorem Area.word (area : Area a len) (base off : Nat)
    (start : base ≤ off) (fit : off + 8 ≤ len) :
    Inside (Window (a.toNat + base) (len - base)) (a + BitVec.ofNat 64 off) 8 := by
  have lo := area.lo
  have hi := area.hi
  unfold Inside Window
  rw [addr_sum _ _ (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩

theorem Area.store {b : Addr} {size : Nat} (h : Area a len) (v : Addr)
    (before : Frame (fun p => ¬ Window a.toNat size p) n m)
    (start : a.toNat ≤ b.toNat) (within : b.toNat + 8 ≤ a.toNat + size) (fit : size ≤ len) :
    Frame (fun p => ¬ Window a.toNat size p) n (memStore m b v) := by
  have hi := h.hi
  refine Frame.afterWrite _ _ _ before (by omega) ?_
  intro p hp l u
  exact hp ⟨by omega,by omega⟩

def txStack (x : View) (a : Addr) : Ram :=
  memStore (memStore (memStore x.ram (a+16) x.regs[5]) (a+8) x.regs[3]) a x.regs[0]

structure TxSaved (r : Regs) (a ret : Addr) (m : Ram) : Prop where
  bx : memLoad m (a+8) 64 = r[3]
  bp : memLoad m (a+16) 64 = r[5]
  fetch : memLoad m (a+24) 64 = ret

theorem TxSaved.frame (h : TxSaved r a ret m) (area : Area a 32)
    (fr : Frame (Window (a.toNat+8) 24) m n) : TxSaved r a ret n :=
  ⟨(fr.load (n := 64) (area.word 8 8 (by decide) (by decide))).trans h.bx,
   (fr.load (n := 64) (area.word 8 16 (by decide) (by decide))).trans h.bp,
   (fr.load (n := 64) (area.word 8 24 (by decide) (by decide))).trans h.fetch⟩

theorem txSaved (area : Area a 32) (fetch : memLoad x.ram (a+24) 64 = ret) :
    TxSaved x.regs a ret (txStack x a) := by
  have hi := area.hi
  have e8 : (a+8#64).toNat = a.toNat+8 := addr_sum a 8 (by omega)
  have e16 : (a+16#64).toNat = a.toNat+16 := addr_sum a 16 (by omega)
  have e24 : (a+24#64).toNat = a.toNat+24 := addr_sum a 24 (by omega)
  constructor <;> direct_readback [txStack]
  exact fetch

theorem txFrame (x : View) (area : Area a 32) :
    Frame (fun p => ¬ Window a.toNat 24 p) x.ram (txStack x a) := by
  have hi := area.hi
  have e8 : (a+8).toNat = a.toNat+8 := addr_sum a 8 (by omega)
  have e16 : (a+16).toNat = a.toNat+16 := addr_sum a 16 (by omega)
  unfold txStack
  refine area.store _ (area.store _ (area.store _ (Frame.refl _) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
  all_goals omega

structure TxPushed (x : View) (a ret : Addr) (y : View) : Prop where
  pc : y.pc = 0x2094b6
  sp : y.regs[4] = a
  bp : y.regs[5] = a+16
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = txStack x a
  saved : TxSaved x.regs a ret y.ram
  frame : Frame (fun p => ¬ Window a.toNat 24 p) x.ram y.ram

theorem txEnter (pc : x.pc = 0x2094b0) (sp : x.regs[4] = a+24) (area : Area a 32)
    (fetch : memLoad x.ram (a+24) 64 = ret) : Cert 4 x (TxPushed x a ret) := by
  have s24 : a+24#64-8#64 = a+16#64 := by
    rw [show a+24#64 = a+16#64+8#64 from (BitVec.add_assoc a 16 8).symm,BitVec.add_sub_cancel]
  have s16 : a+16#64-8#64 = a+8#64 := by
    rw [show a+16#64 = a+8#64+8#64 from (BitVec.add_assoc a 8 8).symm,BitVec.add_sub_cancel]
  apply Cert.atPc pc
  slot_step ip2094b0 with [sp,s24]
  · exact area.inside.sub 16 8 (by decide)
  slot_step ip2094b1 with []
  slot_step ip2094b4 with [s16]
  · exact area.inside.sub 8 8 (by decide)
  slot_step ip2094b5 with [BitVec.add_sub_cancel]
  · simpa using area.inside.sub 0 8 (by decide)
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,txSaved area fetch,txFrame x area⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

structure TxRestored (r : Regs) (top dest : Addr) (x y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = top
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  value : y.regs[0] = x.regs[0]
  keep : KeepsRegs [3,4,5] x.regs y.regs
  ram : y.ram = x.ram

theorem txExit (pc : x.pc = 0x2095b8) (sp : x.regs[4] = a) (area : Area a 32)
    (target : ret.toNat < 2^30) (h : TxSaved r a ret x.ram) :
    Cert 4 x (TxRestored r (a+32) ret x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip2095b8 with [sp]
  slot_step ip2095bc with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_step ip2095bd with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  refine Cert.retTo ip2095be ret target rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 24 8 (by decide)
  · exact h.fetch
  apply Cert.done
  refine ⟨rfl,by simp [BitVec.add_assoc],?_,?_,by simp,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

end Kernel.Proofs.Direct.SlotModel.DwordCompare
