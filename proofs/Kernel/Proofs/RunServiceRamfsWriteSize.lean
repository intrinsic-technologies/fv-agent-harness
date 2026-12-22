import Kernel.Proofs.RunServiceRamfsWriteCopy

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {s off v ip : Addr} {i k : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

def sizePC (m : Ram) (i : Nat) (pos : Addr) : Addr :=
  if pos.toNat ≤ (inoSize m i).toNat then 0x20378c else 0x203789

def endCost (m : Ram) (i : Nat) (off : Addr) (k : Nat) : Nat :=
  3 + (if bump k = 0 then 8 else 4 +
    (if (off+bump k).toNat ≤ (inoSize m i).toNat then 9 else 10))

def endValue (k : Nat) : Addr := if bump k = 0 then noSpace else bump k

theorem modelSize (fr : Frame Metadata m r) (hi : i < 256) :
    inoSize r i = inoSize m i := by
  have := inodeAddr_bounds hi
  apply fr.load
  apply Inside.plus (k := 8) (by omega) (by omega)
  exact fun _ _ _ => .inr (by omega)

theorem testCount (regs : LoopRegs x s k y) (pc : y.pc = 0x203771) :
    SCert 3 y (fun t => LoopRegs x s k t ∧ t.ram = y.ram ∧
      t.pc = (if bump k = 0 then 0x20378f else 0x20377d) ∧ t.regs[0] = noSpace) := by
  apply SCert.atPc pc
  s_step ip203771 with [regs.done]
  s_step ip203774 with []
  refine Rules.jcc ip20377b 0x20378f 0x20377d (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,beq_iff_eq]
  refine .done ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl,rfl,?_⟩
  · simpa using regs.sp
  · simpa using regs.bp
  · simpa using regs.bx
  · simpa using regs.r14
  · intro j hj high
    simpa (disch := omega) using regs.upper j hj high
  · simpa using regs.done
  · simpa using regs.limit
  · simp [noSpace]

structure CountRegs (x : View) (s : Addr) (k : Nat) (y : View) : Prop where
  sp : y.regs[4] = s+16
  count : y.regs[12] = bump k
  upper : Upper x y

structure SizeRegs (x : View) (s : Addr) (i k : Nat) (m : Ram) (y : View) : Prop
    extends CountRegs x s k y where
  ax : y.regs[0] = inodeAddr i+8
  bx : y.regs[3] = x.regs[6]+bump k
  pc : y.pc = sizePC m i (x.regs[6]+bump k)

theorem testSize (a : Writer x s i) (h : LoopRegs x s k y) (pc : y.pc = 0x20377d)
    (loc : Locals x s i y.ram) (fr : Frame Metadata m y.ram) :
    SCert 4 y (fun t => SizeRegs x s i k m t ∧ t.ram = y.ram) := by
  have ptr : memLoad y.ram (s + 48#64) 64 = inodeAddr i + 8#64 := loc.sizePtr
  have load : memLoad y.ram (inodeAddr i + 8#64) 64 = inoSize m i := modelSize fr a.hi
  apply SCert.atPc pc
  s_step ip20377d with [h.bx,h.done]
  s_step ip203780 with [h.bp,BitVec.add_assoc,ptr]
  · exact a.stack.inputs.sub 48 8 (by decide)
  s_step ip203784 with [Direct.Form.cmpRegMem64,Direct.Form.memCmp,
    Direct.PrepMap.Compare.regMem64,load]
  · exact ((Direct.FsRecovery.Inode.inode a.hi).sub 8 8 (by decide)).mono fun _ => .inl
  refine Rules.jcc ip203787 0x20378c 0x203789 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_jbe,decide_eq_true_eq]
  refine .done ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,rfl⟩
  · simpa using h.sp
  · simpa using h.done
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high
  · first | (simp; done) | simpa using loc.sizePtr
  · simp
  · rfl

theorem returnValue (safe : Away w K) (pc : y.pc = 0x20378f) (sp : y.regs[4] = s+16)
    (st : Stack s) (ax : y.regs[0] = v) (words : Words x s y.ram) (upper : Upper x y)
    (state : ColdGuardWrite.State w y.ram) (ch : Changed w s i x.ram y.ram) :
    Track w C K 8 y (ColdGuardWrite.Exit w x s i v) := by
  refine (fromStack safe (Local.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite.restore
    pc sp st ax words upper)).weaken fun z post => ?_
  have eq := post.ram
  rw [← eq] at state ch post
  exact ⟨ch,post,state⟩

theorem returnCount (safe : Away w K) (pc : y.pc = 0x20378c) (h : CountRegs x s k y)
    (st : Stack s) (words : Words x s y.ram) (state : ColdGuardWrite.State w y.ram)
    (ch : Changed w s i x.ram y.ram) :
    Track w C K 9 y (ColdGuardWrite.Exit w x s i (bump k)) := by
  apply HighCert.ATrackTP.atPc pc
  tame_stepP ip20378c with [h.count]
  refine returnValue safe rfl ?_ st ?_ words ?_ state ch
  · simpa using h.sp
  · simp
  · intro j hj high
    simpa (disch := omega) using h.upper j hj high

theorem extendSize (safe : Away w K) (a : Writer x s i) (fit : k ≤ x.regs[1].toNat)
    (h : SizeRegs x s i k m y) (pc : y.pc = 0x203789) (words : Words x s y.ram)
    (cur : Current w x s i m y.ram) :
    Track w C K 10 y (ColdGuardWrite.Exit w x s i (bump k)) := by
  have room := a.room
  have bound : (x.regs[6]+bump k).toNat ≤ 0x800000 := by
    unfold bump
    rw [addr_sum _ _ (by omega)]
    omega
  have := inodeAddr_bounds a.hi
  have addr : (inodeAddr i + 8).toNat = (inodeAddr i).toNat+8 :=
    fieldAddr_toNat a.hi (c := 8) (by decide)
  refine metaStore64 (n := 9) safe (a := inodeAddr i + 8) (next := 0x20378c)
    ip203789 (tame_auto ip203789 rfl mxField_rfl) pc rfl ?_ h.bx (by omega) (by omega) ?_
  · direct_regs [h.ax]
  refine returnCount safe rfl ⟨h.sp,h.count,h.upper⟩ a.stack ?_
    (cur.state.size a.hi a.ordinary _ bound) (cur.changed.trans (Changed.size a.hi _))
  have := a.stack.lo
  apply words.frame a.stack
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp _ _
  unfold Window at hp
  omega

theorem finish (safe : Away w K) (a : Writer x s i) (fit : k ≤ x.regs[1].toNat)
    (h : Ended w x s i k m y) :
    Track w C K (endCost m i x.regs[6] k) y (ColdGuardWrite.Exit w x s i (endValue k)) := by
  unfold endCost endValue
  refine (fromStack safe (testCount h.regs h.pc)).bind ?_
  rintro t ⟨regs,mem,pc,ax⟩
  have loc := h.locals
  have cur := h.toCurrent
  rw [← mem] at loc cur
  by_cases zero : bump k = 0
  · rw [ite_eq_left zero,ite_eq_left zero]
    exact returnValue safe (pc.trans (ite_eq_left zero)) regs.sp a.stack ax loc.words
      regs.upper cur.state cur.changed
  rw [ite_eq_right zero,ite_eq_right zero]
  refine (fromStack safe (testSize a regs (pc.trans (ite_eq_right zero)) loc cur.model)).bind ?_
  rintro z ⟨size,ram⟩
  rw [← ram] at cur loc
  by_cases small : (x.regs[6]+bump k).toNat ≤ (inoSize m i).toNat
  · rw [ite_eq_left small]
    exact returnCount safe (size.pc.trans (ite_eq_left small)) size.toCountRegs
      a.stack loc.words cur.state cur.changed
  rw [ite_eq_right small]
  exact extendSize safe a fit size (size.pc.trans (ite_eq_right small)) loc.words cur

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
