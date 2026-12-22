import Kernel.Proofs.DwordCompareWriteStack
import Kernel.Proofs.UserCopyRunSlotUAccess
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {s : Addr} {path : Bool} {i : Fin 16} {m : Ram}

def copySite (pipe : Bool) : Addr := if pipe then 0x202856 else 0x2027ec
def copyRet (pipe : Bool) : Addr := if pipe then 0x202863 else 0x2027f9
def copied (pipe : Bool) : Addr := if pipe then 0x202872 else 0x20280c
def kbuf : Addr := 0x629980
def fault : Addr := 0xfffffffffffffff2

structure CopyArea (s : Addr) : Prop where
  lo : 0x1220010 ≤ s.toNat
  hi : s.toNat+80 ≤ 0x123fff8

theorem CopyArea.inside (a : CopyArea s) : Inside Workspace s 80 :=
  Area.inside ⟨Nat.le_trans (by decide) a.lo,Nat.le_trans a.hi (by decide)⟩

def atCopy (path : Bool) (s : Addr) (x : View) : View :=
  ⟨0x205970,Vector.set (Vector.set (Vector.set x.regs 6 kbuf) 1 x.regs[3]) 4 (s+72),
   x.flags,memStore x.ram (s+72) (copyRet path)⟩

theorem toCopy (pc : x.pc = copySite path) (sp : x.regs[4] = s+80)
    (area : CopyArea s) : Cert 3 x (· = atCopy path s x) := by
  have off : s+80#64-8#64 = s+72#64 := by
    rw [show s+80#64 = s+72#64+8#64 from (BitVec.add_assoc s 72 8).symm,BitVec.add_sub_cancel]
  apply Cert.atPc pc
  cases path
  · slot_step ip2027ec with []
    slot_step ip2027f1 with []
    refine Cert.call ip2027f4 0x205970 0x2027f9 (by decide) rfl (by decide) rfl ?_ (.done ?_)
    · simpa [View.sp,View.reg,sp,off] using area.inside.sub 72 8 (by decide)
    · simp [atCopy,View.sp,View.reg,View.put,sp,off,kbuf,copyRet]
  · slot_step ip202856 with []
    slot_step ip20285b with []
    refine Cert.call ip20285e 0x205970 0x202863 (by decide) rfl (by decide) rfl ?_ (.done ?_)
    · simpa [View.sp,View.reg,sp,off] using area.inside.sub 72 8 (by decide)
    · simp [atCopy,View.sp,View.reg,View.put,sp,off,kbuf,copyRet]

theorem callFrame (path : Bool) (x : View) (area : CopyArea s) :
    Frame (fun p => ¬ Window (s.toNat+72) 8 p) x.ram (atCopy path s x).ram := by
  have hi := area.hi
  have off : (s+72).toNat = s.toNat+72 := addr_sum s 72 (by omega)
  unfold atCopy
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  exact fun _ hp l u => hp ⟨by omega,by omega⟩

theorem callPresent (path : Bool) (s : Addr) (x : View) (p : Addr)
    (h : (peek x.ram p).isSome) : (peek (atCopy path s x).ram p).isSome :=
  memStore_isSome _ _ _ _ h

theorem copyRequest (path : Bool) (area : CopyArea s)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (data : Direct.UserMap.LayoutWords x.ram) (frame : Frame (SlotInit.pages i) m x.ram) :
    UserCopy.Bulk.Request m false i x.regs[2] x.regs[3] s (copyRet path) (atCopy path s x) := by
  have fr := callFrame path x area
  refine ⟨⟨rfl,by simp [atCopy],area.inside,read_back _ _ _ (by decide) (by decide),?_⟩,
    ?_,?_,?_,?_,?_,area.lo,area.hi⟩
  · cases path <;> decide
  · simp [atCopy,proc]
  · simp [atCopy,Direct.UserCopy.Bulk.user]
  · simp [atCopy]
  · refine data.frame (fr.mono ?_)
    intro p hp
    have := area.lo
    unfold Direct.UserMap.layoutArea Window at hp
    unfold Window
    omega
  · refine frame.trans (fr.mono ?_)
    intro p hp
    have := (BootPT.slot_bounds i).1
    have := area.hi
    unfold SlotInit.pages Window at hp
    unfold Window
    omega

structure CopyChecked (path : Bool) (x y : View) : Prop where
  pc : y.pc = if x.regs[0] = 0 then copied path else 0x2028b9
  ax : y.regs[0] = fault
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem copyFailed (af : Bool) (v : Addr) :
    condHolds 5 (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

theorem copyCheck (pc : x.pc = copyRet path) : Cert 4 x (CopyChecked path x) := by
  apply Cert.atPc pc
  cases path
  · slot_step ip2027f9 with []
    slot_step ip2027fc with []
    slot_step ip202803 with []
    refine Cert.jcc32 ip202806 0x2028b9 0x20280c (by decide) rfl (by decide) rfl (.done ?_)
    refine ⟨?_,by simp [fault],?_,rfl⟩
    · simp only [StatusFlags.ofRFLAGS_store,copyFailed,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
      rfl
    intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · slot_step ip202863 with []
    slot_step ip202866 with []
    slot_step ip20286d with []
    refine Cert.jcc ip202870 0x2028b9 0x202872 (by decide) rfl (by decide) rfl (.done ?_)
    refine ⟨?_,by simp [fault],?_,rfl⟩
    · simp only [StatusFlags.ofRFLAGS_store,copyFailed,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
      rfl
    intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
