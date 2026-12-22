import Kernel.Proofs.ColdGuardSlotFcntlDupSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Stack (sp : Addr) := 0x1220038 ≤ sp.toNat ∧ sp.toNat ≤ 0x123ff40

theorem Stack.area {sp : Addr} (h : Stack sp) : Inside Workspace (sp-56) 64 := by
  unfold Stack at h
  have eq : (sp-56).toNat = sp.toNat - 56 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 56 ≤ sp.toNat; omega))]
    rfl
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.top {sp : Addr} (h : Stack sp) : Inside Inputs sp 8 := by
  have a := (h.area.sub 56 8 (by decide)).mono (fun _ => Workspace.input)
  change Inside Inputs (sp-56+56) 8 at a
  rwa [BitVec.sub_add_cancel] at a

def saves (s : Addr) (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore x.ram
    (s+48) x.regs[5]) (s+40) x.regs[15]) (s+32) x.regs[14]) (s+24) x.regs[13])
    (s+16) x.regs[12]) (s+8) x.regs[3]) s x.regs[0]

structure Saved (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x202f7b
  sp : y.regs[4] = s
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = saves s x

variable {s ret : Addr} {x y : View} {m r : Ram}

theorem save (pc : x.pc = 0x202f6d) (sp : x.regs[4] = s+56)
    (area : Inside Workspace s 64) : Cert 8 x (Saved s x) := by
  apply Cert.atPc pc
  slot_step ip202f6d with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 48 8 (by decide)
  slot_step ip202f6e with []
  slot_step ip202f71 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 40 8 (by decide)
  slot_step ip202f73 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  slot_step ip202f75 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  slot_step ip202f77 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  slot_step ip202f79 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  slot_step ip202f7a with [BitVec.add_sub_cancel]
  · simpa using area.sub 0 8 (by decide)
  apply Cert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne.1,Ne.symm ne.2]

theorem saves_frame (area : Inside Workspace s 64) (x : View) :
    Frame (fun a => ¬ Window s.toNat 56 a) x.ram (saves s x) := by
  have bound := area.1
  unfold saves
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

structure Words (s ret : Addr) (x : View) (m : Ram) : Prop where
  bx : memLoad m (s+8) 64 = x.regs[3]
  r12 : memLoad m (s+16) 64 = x.regs[12]
  r13 : memLoad m (s+24) 64 = x.regs[13]
  r14 : memLoad m (s+32) 64 = x.regs[14]
  r15 : memLoad m (s+40) 64 = x.regs[15]
  bp : memLoad m (s+48) 64 = x.regs[5]
  target : memLoad m (s+56) 64 = ret

theorem saves_words (area : Inside Workspace s 64) (word : memLoad x.ram (s+56) 64 = ret) :
    Words s ret x (saves s x) := by
  have bound := area.1
  constructor <;> unfold saves
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,read_past,word]

theorem Words.frame (w : Words s ret x m) (area : Inside Workspace s 64)
    (fr : Frame (Window s.toNat 64) m r) : Words s ret x r := by
  have a : Inside (Window s.toNat 64) s 64 :=
    ⟨area.1,area.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have get (j : Nat) (fit : j+8 ≤ 64) :
      memLoad r (s+bump j) 64 = memLoad m (s+bump j) 64 := fr.load (a.sub j 8 fit)
  exact ⟨(get 8 (by decide)).trans w.bx,(get 16 (by decide)).trans w.r12,
    (get 24 (by decide)).trans w.r13,(get 32 (by decide)).trans w.r14,
    (get 40 (by decide)).trans w.r15,(get 48 (by decide)).trans w.bp,
    (get 56 (by decide)).trans w.target⟩

structure Restored (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+64
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  keep : KeepsRegs [3,4,5,12,13,14,15] y.regs z.regs
  ram : z.ram = y.ram

theorem restore (pc : y.pc = 0x202ffd) (sp : y.regs[4] = s)
    (area : Inside Workspace s 64) (low : ret.toNat < 2^30)
    (w : Words s ret x y.ram) : Cert 8 y (Restored s ret x y) := by
  have a := area.mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip202ffd with [sp]
  slot_step ip203001 with [BitVec.add_assoc]
  · exact a.sub 8 8 (by decide)
  slot_step ip203002 with [BitVec.add_assoc]
  · exact a.sub 16 8 (by decide)
  slot_step ip203004 with [BitVec.add_assoc]
  · exact a.sub 24 8 (by decide)
  slot_step ip203006 with [BitVec.add_assoc]
  · exact a.sub 32 8 (by decide)
  slot_step ip203008 with [BitVec.add_assoc]
  · exact a.sub 40 8 (by decide)
  slot_step ip20300a with [BitVec.add_assoc]
  · exact a.sub 48 8 (by decide)
  refine Cert.retTo ip20300b ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using a.sub 56 8 (by decide)
  · simpa [View.sp,View.reg] using w.target
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simpa [View.put] using w.bx
  · simpa [View.put] using w.bp
  · simpa [View.put] using w.r12
  · simpa [View.put] using w.r13
  · simpa [View.put] using w.r14
  · simpa [View.put] using w.r15
  · intro j hj ne
    simp at ne
    obtain ⟨a,b,c,d,e,f,g⟩ := ne
    simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
