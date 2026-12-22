import Kernel.Proofs.SysCallAdminSites
import Kernel.Proofs.SysCallTxCompleteEntry
import Kernel.Proofs.NicAdminStartSubmit
import Kernel.Proofs.AssemblyDriverCheckedAvoid

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.NicAdmin.Submit (Spilled Arguments Indexed Marked Start patch
  firstPass ownerLow shifted)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View} {h : Nat}

abbrev Area (q : Addr) : Prop := Window 0x123fe00 0xd0 q

theorem avoidArea (hK : ∀ q, K q → ¬ Area q) (b : Addr) {n : Nat}
    (lo : 0x123fe00 ≤ b.toNat) (hi : b.toNat + n/8 ≤ 0x123fed0) (v : BitVec n) :
    Avoids K (Write.store b v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp k
    exact hK p k (by unfold Area Window; unfold Window at hp; omega)

theorem areaInside {b : Addr} {n : Nat} (lo : 0x123fe00 ≤ b.toNat) (hi : b.toNat + n ≤ 0x123fed0) :
    Inside Workspace b n :=
  ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem spillA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x209d70)
    (sp : x.regs[4] = 0x123fe48) : OtherCert K 8 x (Spilled 0x123fe48 x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip209d70 rfl unchanged rfl) with [sp]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ ip209d71 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ ip209d74 rfl unchanged rfl) with []
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ ip209d76 rfl unchanged rfl) with []
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ ip209d78 rfl unchanged rfl) with []
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ ip209d7a rfl unchanged rfl) with []
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ ip209d7c rfl unchanged rfl) with []
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ ip209d7d rfl unchanged rfl) with [Form.subImm8,Form.sub_value]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  case refine_3 =>
    intro j hj ok
    simp at ok
    simp [Ne.symm ok.1,Ne.symm ok.2]
  all_goals simp [Direct.EntryRestore.Nic.Wait.spill]

theorem tailAddr : (0x209d8f : Addr) + 7 + (0x420c4a#32).signExtend 64 = 0x62a9e0 := by
  decide +kernel

theorem loadTailA {Q : View → Prop} (pc : x.pc = 0x209d8f) (hh : h < 13)
    (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h)
    (next : Q ⟨0x209d96,x.put 0 (bump h),x.flags,x.ram⟩) : OtherCert K 1 x Q := by
  have zero : (BitVec.ofNat 16 h).setWidth 64 = bump h :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  refine AvoidCert.issue (markOther _ _ ip209d8f rfl unchanged rfl) pc ?_ (fun _ => .nil)
    fun _ => ?_
  · change Inside Inputs (x.pc + 7 + (0x420c4a#32).signExtend 64) 2
    rw [pc,tailAddr]
    exact ⟨by decide,by decide,fun p l u => Workspace.input (.inl ⟨by simp at l; omega,
      by simp at u; omega⟩)⟩
  · apply AvoidCert.done
    change Q ⟨x.pc + 7,x.put 0 ((memLoad x.ram
      (x.pc + 7 + (0x420c4a#32).signExtend 64) 16).setWidth 64),x.flags,x.ram⟩
    rw [pc,tailAddr,tail,zero]
    exact next

theorem argumentsA (pc : x.pc = 0x209d81) (hh : h < 13)
    (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h) :
    OtherCert K 5 x (Arguments h x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip209d81 rfl unchanged rfl) with [Form.move32X]
  slot_avoid_step (markOther _ _ ip209d84 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ ip209d87 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ ip209d8a rfl unchanged rfl) with []
  refine loadTailA rfl hh tail ?_
  refine ⟨rfl,by simp [View.put],by simp [View.put],by simp [View.put],
    by simp [View.put],by simp [View.put],?_,rfl⟩
  intro j hj keep
  simp at keep
  obtain ⟨a,b,c,d,f⟩ := keep
  simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm f]

theorem indexA (pc : x.pc = 0x209d96) (hh : h < 13) (ax : x.regs[0] = bump h) :
    OtherCert K 5 x (Indexed h x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip209d96 rfl unchanged rfl) with [Form.move32X,ax]
  slot_avoid_step (markOther _ _ ip209d99 rfl unchanged rfl) with [Form.imm83,Form.immGroup,
    Form.ImmMode.code,Form.ImmMode.width,Form.ImmMode.word,Form.ImmMode.rm,UserMap.and_value]
  slot_avoid_step (markOther _ _ ip209d9d rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ ip209d9f rfl unchanged rfl) with [PrepPci.testAl,ax]
  slot_avoid_step (markOther _ _ ip209da1 rfl unchanged rfl) with [Form.setByte,
    PrepCert.Form.setByte,PrepParams.byteWrite]
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simpa using (firstPass hh).1
  · have flag (af : Bool) (a b : BitVec 8) :
        condHolds 4#4 (testSpec af a b) = ((a &&& b) == 0#8) := rfl
    simp [flag,(firstPass hh).2]
    <;> rfl
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem inputArea {b : Addr} {n : Nat} (lo : 0x123fe00 ≤ b.toNat) (hi : b.toNat + n ≤ 0x123fed0) :
    Inside Inputs b n :=
  (areaInside lo hi).mono fun _ hp => Workspace.input hp

theorem tagStoreA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x209da4)
    (di : x.regs[7] = 0x123fe90) (tag : x.regs[13] = bump h) :
    OtherCert K 1 x (fun y => y.pc = 0x209da8 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x123fe90 (BitVec.ofNat 16 h)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip209da4 rfl unchanged rfl) with [FsRun.Fcntl.store16X,di,tag,
    bump,BitVec.setWidth_ofNat_of_le]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  exact .done ⟨rfl,rfl,rfl⟩

theorem phaseValueA (pc : x.pc = 0x209da8) (di : x.regs[7] = 0x123fe90) (bx : x.regs[3] = 1) :
    OtherCert K 3 x (fun y => y.pc = 0x209db0 ∧ y.regs[0].setWidth 8 =
      (memLoad x.ram (0x123fe90+3) 8 ||| 1#8) ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip209da8 rfl unchanged rfl) with [Form.read8,di]
  · exact inputArea (by decide) (by decide)
  slot_avoid_step (markOther _ _ ip209dac rfl unchanged rfl) with [EntryRestore.Nic.andAl,
    PrepParams.byteAlu,UserMap.and_value]
  slot_avoid_step (markOther _ _ ip209dae rfl unchanged rfl) with [Form.add32,PrepMap.add32,bx]
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact ownerLow _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem phaseStoreA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x209db0)
    (di : x.regs[7] = 0x123fe90) :
    OtherCert K 1 x (fun y => y.pc = 0x209db3 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (0x123fe90+3) (x.regs[0].setWidth 8)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip209db0 rfl unchanged rfl) with [Form.store8,di]
  · exact areaInside (by decide) (by decide)
  · exact avoidArea hK _ (by decide) (by decide) _
  exact .done ⟨rfl,rfl,rfl⟩

theorem slotOffsetA (pc : x.pc = 0x209db3) (tag : x.regs[13] = bump h) (hh : h < 13) :
    OtherCert K 2 x (fun y => y.pc = 0x209db9 ∧ y.regs[0] = bump (h*64) ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip209db3 rfl unchanged rfl) with [Form.move32X,tag]
  slot_avoid_step (markOther _ _ ip209db6 rfl unchanged rfl) with [PrepPci.shl32]
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self]
    exact shifted hh _ _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem markA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x209da4) (di : x.regs[7] = 0x123fe90)
    (tag : x.regs[13] = bump h) (bx : x.regs[3] = 1) (hh : h < 13) :
    OtherCert K 7 x (Marked 0x123fe90 h x) := by
  refine (tagStoreA hK pc di tag).bind (k := 6) ?_
  rintro y ⟨yp,yr,ym⟩
  refine (phaseValueA yp (by rw [yr,di]) (by rw [yr,bx])).bind (k := 3) ?_
  rintro z ⟨zp,flag,zr,zm⟩
  rw [yr] at zr
  have ptr := (zr 7 (by decide) (by decide)).trans di
  refine (phaseStoreA hK zp ptr).bind (k := 2) ?_
  rintro t ⟨tp,tr,tm⟩
  have ord : t.regs[13] = bump h := by rw [tr,zr 13 (by decide) (by decide),tag]
  refine (slotOffsetA tp ord hh).weaken ?_
  rintro u ⟨up,off,ur,um⟩
  rw [tr] at ur
  refine ⟨up,off,zr.trans ur,?_⟩
  have sep : Separate (0x123fe90 : Addr) (16/8) (0x123fe90+3) (8/8) := by
    unfold Separate
    decide
  rw [um,tm,flag,zm,ym,read_past _ _ _ _ _ sep]
  rfl

theorem spillFrame (x : View) :
    Frame (fun p => ¬ Window 0x123fe18 48 p) x.ram (Direct.EntryRestore.Nic.Wait.spill 0x123fe48 x) := by
  direct_frame [Direct.EntryRestore.Nic.Wait.spill]

theorem openA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x209d70) (sp : x.regs[4] = 0x123fe48)
    (di : x.regs[7] = 0x123fe90) (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h)
    (hh : h < 13) : OtherCert K 25 x (Start 0x123fe48 0x123fe90 h x) := by
  refine (spillA hK pc sp).bind (k := 17) fun u save => ?_
  have rd : memLoad u.ram 0x62a9e0 16 = BitVec.ofNat 16 h := by
    rw [save.ram]
    refine ((spillFrame x).load ?_).trans tail
    exact ⟨by decide,by decide,fun p l u w => by unfold Window at w; simp at l u; omega⟩
  refine (argumentsA save.pc hh rd).bind (k := 12) fun v args => ?_
  refine (indexA args.pc hh args.ax).bind (k := 7) fun z ord => ?_
  have src : z.regs[7] = 0x123fe90 := by
    rw [ord.keep 7 (by decide) (by decide),args.keep 7 (by decide) (by decide),
      save.keep 7 (by decide) (by decide),di]
  refine (markA hK ord.pc src ord.index ord.owner hh).weaken fun y out => ?_
  have kept : KeepsRegs [0,3,13] v.regs y.regs :=
    (ord.keep.mono (by simp)).trans (out.keep.mono (by simp))
  refine ⟨out.pc,out.offset,(out.keep 3 (by decide) (by decide)).trans ord.owner,
    ?_,?_,(kept 6 (by decide) (by decide)).trans args.base,
    (out.keep 7 (by decide) (by decide)).trans src,?_,
    (out.keep 13 (by decide) (by decide)).trans ord.index,?_,?_,?_,?_⟩
  · rw [kept 4 (by decide) (by decide),args.keep 4 (by decide) (by decide),save.sp]
  · rw [kept 5 (by decide) (by decide),args.keep 5 (by decide) (by decide),save.bp]
  · rw [kept 12 (by decide) (by decide),args.reply,save.keep 6 (by decide) (by decide)]
  · rw [kept 14 (by decide) (by decide),args.count,save.keep 1 (by decide) (by decide)]
  · rw [kept 15 (by decide) (by decide),args.limit,save.keep 2 (by decide) (by decide)]
  · exact (save.keep.mono (by simp)).trans
      ((args.keep.mono (by simp)).trans (kept.mono (by simp)))
  · rw [out.ram,ord.ram,args.ram,save.ram]

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
