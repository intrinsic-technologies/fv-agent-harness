import Kernel.Proofs.PrepQuietReadDispatch
import Kernel.Proofs.UserCopyRunSlotUAccess

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y z : View} {file : Bool} {i : Fin 16}

theorem Stack.sub_nat (st : Stack s) (n : Nat) (hn : n ≤ 96) :
    (s - bump n).toNat = s.toNat - n := by
  have lo := st.lo
  have v : (bump n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,v]; omega),v]

theorem Stack.below (st : Stack s) (n : Nat) (hn : n ≤ 96) :
    Inside Workspace (s - bump n) n := by
  have lo := st.lo
  have hi := st.hi
  unfold Inside
  rw [st.sub_nat n hn]
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

def accessPC (file : Bool) : Addr := if file then 0x202695 else 0x2025d5
def afterAccess (file : Bool) : Addr := if file then 0x2026ab else 0x2025eb

structure Called (file : Bool) (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205890
  sp : y.regs[4] = s-8
  proc : y.regs[7] = x.regs[7]
  va : y.regs[6] = x.regs[2]
  size : y.regs[2] = x.regs[3]
  mode : y.regs[1] = 1
  bx : y.regs[3] = x.regs[3]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[2]
  r15 : y.regs[15] = x.regs[7]
  mem : y.ram = memStore x.ram (s-8) (afterAccess file)

theorem call_access (st : Stack s) (pc : x.pc = accessPC file) (sp : x.regs[4] = s) :
    Cert 6 x (Called file s x) := by
  have room : Inside Workspace (s-8) 8 := st.below 8 (by decide)
  apply Cert.atPc pc
  cases file
  case' false =>
    slot_step ip2025d5 with []
    slot_step ip2025d8 with []
    slot_step ip2025db with []
    slot_step ip2025de with []
    slot_step ip2025e1 with []
    refine Cert.call ip2025e6 0x205890 0x2025eb (by decide) rfl (by decide) rfl ?_ ?_
    · simpa [View.sp,View.reg,Vector.getElem_set,sp] using room
  case' true =>
    slot_step ip202695 with []
    slot_step ip202698 with []
    slot_step ip20269b with []
    slot_step ip20269e with []
    slot_step ip2026a1 with []
    refine Cert.call ip2026a6 0x205890 0x2026ab (by decide) rfl (by decide) rfl ?_ ?_
    · simpa [View.sp,View.reg,Vector.getElem_set,sp] using room
  all_goals
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [View.put,View.sp,View.reg,sp,afterAccess]

theorem Stack.push_frame (st : Stack s) (m : Ram) (v : Addr) :
    Frame (fun p => ¬ Window (s.toNat-8) 8 p) m (memStore m (s-8) v) := by
  have addr : (s-8).toNat = s.toNat-8 := st.sub_nat 8 (by decide)
  have hi := st.hi
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem Called.request (c : Called file s y z) (st : Stack s) (h : Caller s ret x)
    (arg : y.regs[7] = Transport.proc .pinned i) (data : Direct.UserMap.LayoutWords x.ram)
    (mem : y.ram = spill s x) :
    UserCopy.Access.Request x.ram true i y.regs[2] y.regs[3] (s-16) (afterAccess file) z := by
  have addr : s-16+8 = s-8 := Direct.UserCopy.Bulk.shift
  have lo := st.lo
  have hi := st.hi
  have base : (s-16).toNat = s.toNat-16 := st.sub_nat 16 (by decide)
  have keep : Frame (fun p => ¬ Window (s.toNat-8) 64 p) x.ram z.ram := by
    rw [c.mem,mem]
    refine (h.frame.mono ?_).trans ((st.push_frame _ _).mono ?_)
    all_goals intro p hp; unfold Window at *; omega
  refine ⟨⟨c.pc,c.sp.trans addr.symm,st.below 16 (by decide),?_,?_⟩,c.proc.trans arg,
    c.va,c.size,?_,?_,?_,by omega,by omega⟩
  · rw [addr,c.mem,read_back _ _ _ (by decide) (by decide)]
  · cases file <;> decide
  · rw [Direct.UserCopy.Leaf.mode,c.mode]; rfl
  · refine data.frame (keep.mono ?_)
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    unfold Window
    omega
  · refine keep.mono ?_
    intro p hp
    have bound := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hp
    unfold Window
    omega

end Kernel.Proofs.Direct.SlotModel.SysRead
