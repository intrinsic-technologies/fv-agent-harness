import Kernel.Proofs.NicAdminOrdinal
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {h : Nat} {a : Addr} {m : Ram}

def patch (m : Ram) (a : Addr) (h : Nat) : Ram :=
  memStore (memStore m a (BitVec.ofNat 16 h)) (a+3) (memLoad m (a+3) 8 ||| 1#8)

def preserved (a p : Addr) : Prop := ¬ Window a.toNat 2 p ∧ p ≠ a+3

theorem patch_frame (buf : Inside Workspace a 64) (h : Nat) (m : Ram) :
    Frame (preserved a) m (patch m a h) := by
  have bound := buf.1
  have off : (a+3).toNat = a.toNat+3 := addr_sum a 3 (by omega)
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
    (by omega) ?_
  · exact fun _ hp lo hi => hp.1 ⟨lo,hi⟩
  · intro p hp lo hi
    exact hp.2 (BitVec.eq_of_toNat_eq (by omega))

theorem patch_owner (m : Ram) (a : Addr) (h : Nat) :
    memLoad (patch m a h) (a+3) 8 = memLoad m (a+3) 8 ||| 1#8 :=
  read_back _ _ _ (by decide) (by decide)

theorem ownerByte (v : BitVec 8) : (v &&& 0xfe#8) + 1#8 = v ||| 1#8 := by
  have all : ∀ i : Fin 256, (BitVec.ofNat 8 i.val &&& 0xfe#8) + 1#8 =
      BitVec.ofNat 8 i.val ||| 1#8 := by decide +kernel
  simpa using all ⟨v.toNat,v.isLt⟩

theorem ownerLow (v : BitVec 8) (r : Addr) :
    (((mergeGPR 8 (v &&& 0xfe#8) r).setWidth 32 + 1#32).setWidth 64).setWidth 8 =
      v ||| 1#8 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
    BitVec.setWidth_add _ _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32),
    PrepParams.low_byte]
  exact ownerByte _

theorem tagStore (pc : x.pc = 0x209da4) (di : x.regs[7] = a)
    (tag : x.regs[13] = bump h) (buf : Inside Workspace a 64) (high : 0x62a9dc ≤ a.toNat) :
    GuardCert 1 x (fun y => y.pc = 0x209da8 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram a (BitVec.ofNat 16 h)) := by
  have lim := buf.1
  refine GuardCert.issue ip209da4 pc ?_ (fun _ => ?_) fun _ => ?_
  · direct_regs [store16X,NetRun.dma16X,di]
    simpa using buf.sub 0 2 (by decide)
  · direct_regs [store16X,NetRun.dma16X,di]
    apply SafeJournal.store <;> unfold Separate <;> simp <;> omega
  · direct_regs [store16X,NetRun.dma16X,di,tag,pc,bump,BitVec.setWidth_ofNat_of_le]
    exact .done ⟨rfl,rfl,rfl⟩

theorem phaseValue (pc : x.pc = 0x209da8) (di : x.regs[7] = a) (bx : x.regs[3] = 1)
    (buf : Inside Workspace a 64) :
    GuardCert 3 x (fun y => y.pc = 0x209db0 ∧ y.regs[0].setWidth 8 =
      (memLoad x.ram (a+3) 8 ||| 1#8) ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  guard_step ip209da8 with [Form.read8,di]
  · exact (buf.sub 3 1 (by decide)).mono fun _ hp => .inl hp
  guard_step EntryRestore.Nic.ip209dac with [EntryRestore.Nic.andAl,PrepParams.byteAlu,UserMap.and_value]
  guard_step ip209dae with [Form.add32,PrepMap.add32,bx]
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact ownerLow _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem phaseStore (pc : x.pc = 0x209db0) (di : x.regs[7] = a)
    (buf : Inside Workspace a 64) (high : 0x62a9dc ≤ a.toNat) :
    GuardCert 1 x (fun y => y.pc = 0x209db3 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (a+3) (x.regs[0].setWidth 8)) := by
  have lim := buf.1
  refine GuardCert.issue ip209db0 pc ?_ (fun _ => ?_) fun _ => ?_
  · direct_regs [Form.store8,di]
    exact buf.sub 3 1 (by decide)
  · direct_regs [Form.store8,di]
    have off : (a+3#64).toNat = a.toNat+3 := addr_sum a 3 (by omega)
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat,off] <;> omega
  · direct_regs [Form.store8,di,pc]
    exact .done ⟨rfl,rfl,rfl⟩

theorem shifted (hh : h < 13) (f : StatusFlags) (of af : Bool) :
    ((shlSpec f of af 6 ((bump h).setWidth 32)).1.setWidth 64) = bump (h*64) := by
  change (((BitVec.ofNat 64 h).setWidth 32 <<< 6).setWidth 64) = _
  rw [BitVec.setWidth_ofNat_of_le (by decide),BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 32 h * BitVec.ofNat 32 64).setWidth 64 = _
  rw [← BitVec.ofNat_mul,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  rfl

theorem slotOffset (pc : x.pc = 0x209db3) (tag : x.regs[13] = bump h) (hh : h < 13) :
    GuardCert 2 x (fun y => y.pc = 0x209db9 ∧ y.regs[0] = bump (h*64) ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  guard_step ip209db3 with [Form.move32X,tag]
  guard_step ip209db6 with [PrepPci.shl32]
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact shifted hh _ _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

structure Marked (a : Addr) (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209db9
  offset : y.regs[0] = bump (h*64)
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = patch x.ram a h

theorem mark (pc : x.pc = 0x209da4) (di : x.regs[7] = a) (tag : x.regs[13] = bump h)
    (bx : x.regs[3] = 1) (hh : h < 13) (buf : Inside Workspace a 64)
    (high : 0x62a9dc ≤ a.toNat) : GuardCert 7 x (Marked a h x) := by
  refine (tagStore pc di tag buf high).bind (m := 6) ?_
  rintro y ⟨yp,yr,ym⟩
  refine (phaseValue yp (by rw [yr,di]) (by rw [yr,bx]) buf).bind (m := 3) ?_
  rintro z ⟨zp,flag,zr,zm⟩
  rw [yr] at zr
  have ptr := (zr 7 (by decide) (by decide)).trans di
  refine (phaseStore zp ptr buf high).bind (m := 2) ?_
  rintro t ⟨tp,tr,tm⟩
  have ord : t.regs[13] = bump h := by rw [tr,zr 13 (by decide) (by decide),tag]
  refine (slotOffset tp ord hh).weaken ?_
  rintro u ⟨up,off,ur,um⟩
  rw [tr] at ur
  refine ⟨up,off,zr.trans ur,?_⟩
  have lim := buf.1
  have sep : Separate a (16/8) (a+3) (8/8) := by
    have addr : (a+3).toNat = a.toNat+3 := addr_sum a 3 (by omega)
    unfold Separate
    omega
  rw [um,tm,flag,zm,ym,read_past _ _ _ _ _ sep]
  rfl

end Kernel.Proofs.Direct.NicAdmin.Submit
