import Kernel.Proofs.UserMapRunPageEntry

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def saveMap (b : Addr) (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore
    x.ram (b+48) x.regs[5]) (b+40) x.regs[15]) (b+32) x.regs[14])
    (b+24) x.regs[12]) (b+16) x.regs[3]

def saveArea (b p : Addr) := b.toNat + 16 ≤ p.toNat ∧ p.toNat < b.toNat + 64

structure MapWords (b ret : Addr) (x : View) (m : Ram) : Prop where
  bx : memLoad m (b+16) 64 = x.regs[3]
  r12 : memLoad m (b+24) 64 = x.regs[12]
  r14 : memLoad m (b+32) 64 = x.regs[14]
  r15 : memLoad m (b+40) 64 = x.regs[15]
  bp : memLoad m (b+48) 64 = x.regs[5]
  top : memLoad m (b+56) 64 = ret

structure MapSaved (b : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20540f
  rsp : y.regs[4] = b+16
  regs : KeepsRegs [0,1,2,4,5] x.regs y.regs
  mem : y.ram = saveMap b x

abbrev mapClobbers := [0,1,2,3,4,5,6,7,8,12,14,15]

structure MapReturn (b ret : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205494
  rsp : y.regs[4] = b+16
  regs : KeepsRegs mapClobbers x.regs y.regs
  words : MapWords b ret x y.ram

structure MapReturned (b ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  rsp : z.regs[4] = b+64
  result : z.regs[0] = 0
  regs : KeepsRegs [0,1,2,4,6,7,8] x.regs z.regs
  mem : z.ram = y.ram

variable {s : Fin 16} {va sp ret b : Addr} {x y : View} {m n : Ram}

theorem saveMap_frame (area : Inside Workspace b 64) (x : View) :
    Frame (fun p => ¬ Window b.toNat 56 p) x.ram (saveMap b x) := by
  have bound := area.1
  unfold saveMap
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

theorem saveMap_words (area : Inside Workspace b 64) (target : memLoad x.ram (b+56) 64 = ret) :
    MapWords b ret x (saveMap b x) := by
  have bound := area.1
  constructor <;> unfold saveMap
  all_goals simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
    [word64_at,read_past,target]

theorem MapWords.frame (w : MapWords b ret x m) (area : Inside Workspace b 64)
    (hf : Frame (saveArea b) m n) : MapWords b ret x n := by
  have get (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 64) :
      memLoad n (b+bump j) 64 = memLoad m (b+bump j) 64 := by
    have := area.1
    exact hf.load (Inside.plus (k := j) (by omega) area.2.1
      (fun p l u => by unfold saveArea; omega))
  exact ⟨(get 16 (by decide) (by decide)).trans w.bx,
    (get 24 (by decide) (by decide)).trans w.r12,(get 32 (by decide) (by decide)).trans w.r14,
    (get 40 (by decide) (by decide)).trans w.r15,(get 48 (by decide) (by decide)).trans w.bp,
    (get 56 (by decide) (by decide)).trans w.top⟩

theorem save_map (h : MapCaller s va sp ret x) (a : MapChecked va x y) :
    Cert 6 y (MapSaved (bottom sp) x) := by
  let b := bottom sp
  have stack : Inside Workspace b 64 := h.area
  have pc : y.pc = 0x205404 := a.pc.trans (ite_eq_left h.valid)
  have rsp : y.regs[4] = b+56 :=
    (a.regs 4 (by decide) (by decide)).trans (h.rsp.trans (BitVec.sub_add_cancel sp 56).symm)
  apply Cert.atPc pc
  direct_step ip205404
  · simp [rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 48 8 (by decide)
  direct_step ip205405
  simp [rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  reg_step ip205408 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 40 8 (by decide)
  reg_step ip20540a with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 32 8 (by decide)
  reg_step ip20540c with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 24 8 (by decide)
  direct_step ip20540e
  · simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 16 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [BitVec.sub_eq_add_neg,BitVec.add_assoc,b]
  · intro j hj free
    simp at free
    simp (disch := omega)
    exact a.regs _ hj (by simp; omega)
  · simp [saveMap,b,BitVec.sub_eq_add_neg,BitVec.add_assoc,a.mem,
      a.regs 5 (by decide) (by decide),a.regs 3 (by decide) (by decide),
      a.regs 15 (by decide) (by decide),a.regs 14 (by decide) (by decide),
      a.regs 12 (by decide) (by decide)]

theorem restore_map (area : Inside Workspace b 64) (low : ret.toNat < 2^30)
    (a : MapReturn b ret x y) : Cert 7 y (MapReturned b ret x y) := by
  have stack : Inside Inputs b 64 := area.mono fun _ => .inl
  have w := a.words
  apply Cert.atPc a.pc
  direct_step ip205494
  direct_step ip205496
  · rw [a.rsp]; exact stack.sub 16 8 (by decide)
  reg_step ip205497 with [a.rsp,BitVec.add_assoc]
  · exact stack.sub 24 8 (by decide)
  reg_step ip205499 with [BitVec.add_assoc]
  · exact stack.sub 32 8 (by decide)
  reg_step ip20549b with [BitVec.add_assoc]
  · exact stack.sub 40 8 (by decide)
  direct_step ip20549d
  · exact stack.sub 48 8 (by decide)
  simp [BitVec.add_assoc]
  refine Cert.retTo ip20549e ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using stack.sub 56 8 (by decide)
  · simpa [View.sp,View.reg] using w.top
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  · intro j hj free
    by_cases saved : j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 14 ∨ j = 15
    · rcases saved with rfl|rfl|rfl|rfl|rfl
      · simpa [View.put] using w.bx
      · simpa [View.put] using w.bp
      · simpa [View.put] using w.r12
      · simpa [View.put] using w.r14
      · simpa [View.put] using w.r15
    simp at free
    simp (disch := omega) [View.put]
    exact a.regs j hj (by simp [mapClobbers]; omega)

end Kernel.Proofs.Direct.UserMap
