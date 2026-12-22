import Kernel.Proofs.ProcRecoverySrcSites
import Kernel.Proofs.ProcRecoveryElf
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.ProcRecovery.Source

open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Caller (s src off : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x2061b0
  sp : x.regs[4] = s + 24
  fetch : memLoad x.ram (s + 24) 64 = 0x20602d
  di : x.regs[7] = src
  si : x.regs[6] = off
  dx : x.regs[2] = elfPhdrsAddr
  cx : x.regs[1] = bump n
  low : 0x123fe00 ≤ s.toNat
  high : s.toNat ≤ 0x123feb0
  afterSp : s.toNat + 32 ≤ src.toNat
  fits : src.toNat + 24 ≤ 0x123fff8
  pos : 56 ≤ n
  limit : n ≤ 896

variable {s src off : Addr} {n : Nat} {x y : View}

def pushed (s : Addr) (x : View) : Ram :=
  memStore (memStore (memStore x.ram (s + 16) x.regs[5]) (s + 8) x.regs[3]) s x.regs[0]

def spill (s p : Addr) := ¬ Window s.toNat 24 p

theorem Caller.stack (h : Caller s src off n x) : Inside Workspace s 32 := by
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,fun p lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Caller.savedFrame (h : Caller s src off n x) : Frame (spill s) x.ram (pushed s x) := by
  have := h.high
  have e : (s + 8).toNat = s.toNat + 8 := addr_sum s 8 (by omega)
  have f : (s + 16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  refine Frame.afterWrite _ s _ ?_ (by omega) fun _ kp lo hi => kp ⟨lo,by omega⟩
  refine Frame.afterWrite _ (s+8) _ ?_ (by omega) fun _ kp lo hi => kp ⟨by omega,by omega⟩
  exact Frame.afterWrite _ (s+16) _ (Frame.refl _) (by omega)
    fun _ kp lo hi => kp ⟨by omega,by omega⟩

theorem Caller.desc (h : Caller s src off n x) :
    Inside Inputs src 24 ∧ Inside (spill s) src 24 := by
  have := h.low
  have := h.afterSp
  have := h.fits
  constructor
  · exact ⟨by omega,by omega,fun p lo hi => .inl (.inr (.inl ⟨by omega,by omega⟩))⟩
  · exact ⟨by omega,by omega,fun p lo _ w => by have := w.2; omega⟩

theorem Caller.readSize (h : Caller s src off n x) :
    memLoad (pushed s x) (src+16) 64 = elfSrcSize x.ram src :=
  h.savedFrame.load (h.desc.2.sub 16 8 (by decide))

theorem Caller.readPa (h : Caller s src off n x) :
    memLoad (pushed s x) (src+8) 64 = elfSrcPa x.ram src :=
  h.savedFrame.load (h.desc.2.sub 8 8 (by decide))

theorem Caller.readIno (h : Caller s src off n x) :
    memLoad (pushed s x) (src+4) 32 = elfSrcIno x.ram src :=
  h.savedFrame.load (h.desc.2.sub 4 4 (by decide))

theorem Caller.readKind (h : Caller s src off n x) :
    memLoad (pushed s x) src 32 = elfSrcKind x.ram src :=
  h.savedFrame.load ⟨by have := h.fits; omega,h.desc.2.2.1,
    fun p lo hi => h.desc.2.2.2 p lo (by omega)⟩

structure Entered (s src : Addr) (x y : View) : Prop where
  pc : y.pc = 0x2061bf
  sp : y.regs[4] = s
  ax : y.regs[0] = elfSrcSize x.ram src
  regs : KeepsRegs [0,4,5] x.regs y.regs
  mem : y.ram = pushed s x

theorem enter (h : Caller s src off n x) : Cert 7 x (Entered s src x) := by
  have p : x.regs[4] - 8#64 = s + 16#64 := by rw [h.sp]; bv_omega
  have q : s + 16#64 - 8#64 = s + 8#64 := by bv_omega
  have r : s + 8#64 - 8#64 = s := BitVec.add_sub_cancel _ _
  have top : Inside Workspace s 8 := ⟨by have := h.high; omega,h.stack.2.1,
    fun u lo hi => h.stack.2.2 u lo (by omega)⟩
  have nz : bump n ≠ 0 := by
    intro he
    have v := congrArg BitVec.toNat he
    have := h.pos
    have := h.limit
    rw [bump,addr_nat (by omega)] at v
    change n = 0 at v
    omega
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply Cert.atPc h.pc
  direct_step ip2061b0
  · rw [p]; exact h.stack.sub 16 8 (by decide)
  direct_step ip2061b1
  direct_step ip2061b4
  · rw [p,q]; exact h.stack.sub 8 8 (by decide)
  direct_step ip2061b5
  · rw [p,q,r]; exact top
  reg_step ip2061b6 with [p,q,r,h.cx]
  direct_jcc ip2061b9 to 0x206237 else 0x2061bb
  simp only [form,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,↓reduceIte]
  wide_step ip2061bb
  · rw [h.di]; exact h.desc.1.sub 16 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simpa [h.di,pushed] using h.readSize
  · intro j hj keep
    simp at keep
    obtain ⟨ax,sp,bp⟩ := keep
    simp [Ne.symm ax,Ne.symm sp,Ne.symm bp]

def saved (s : Addr) := Window (s.toNat+8) 24

structure Words (s : Addr) (x : View) (m : Ram) : Prop where
  bx : memLoad m (s+8) 64 = x.regs[3]
  bp : memLoad m (s+16) 64 = x.regs[5]
  ret : memLoad m (s+24) 64 = 0x20602d

theorem Caller.words (h : Caller s src off n x) : Words s x (pushed s x) := by
  have := h.high
  have e : (s + 8).toNat = s.toNat + 8 := addr_sum s 8 (by omega)
  have f : (s + 16).toNat = s.toNat + 16 := addr_sum s 16 (by omega)
  have g : (s + 24).toNat = s.toNat + 24 := addr_sum s 24 (by omega)
  constructor
  · rw [pushed,read_past _ _ _ _ _ ?_,word64_at]
    unfold Separate
    omega
  · rw [pushed,read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,word64_at] <;>
      unfold Separate <;> omega
  · rw [h.savedFrame.load (a := s + 24) (n := 64) ?_,h.fetch]
    exact ⟨by omega,by have := h.low; omega,fun p lo _ w => by have := w.2; omega⟩

theorem Caller.wordsAfter (h : Caller s src off n x)
    (frame : Frame (saved s) (pushed s x) y.ram) : Words s x y.ram := by
  have := h.low
  have := h.high
  have area : Inside (saved s) (s+8) 24 :=
    Inside.plus (k := 8) (by omega) (by omega) (fun p lo hi => ⟨lo,hi⟩)
  have bx : Inside (saved s) (s+8) 8 :=
    ⟨by have := area.1; omega,area.2.1,fun p lo hi => area.2.2 p lo (by omega)⟩
  have bp : Inside (saved s) (s+16) 8 :=
    Inside.plus (k := 16) (by omega) (by omega) (fun p lo hi => ⟨by omega,by omega⟩)
  have ret : Inside (saved s) (s+24) 8 :=
    Inside.plus (k := 24) (by omega) (by omega) (fun p lo hi => ⟨by omega,by omega⟩)
  exact ⟨(frame.load (n := 64) bx).trans h.words.bx,(frame.load (n := 64) bp).trans h.words.bp,
    (frame.load (n := 64) ret).trans h.words.ret⟩

abbrev scratch : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11]

structure Returned (s : Addr) (x y z : View) : Prop where
  pc : z.pc = 0x20602d
  sp : z.regs[4] = s + 32
  ax : z.regs[0] = y.regs[0]
  regs : KeepsRegs [0,1,2,4,6,7,8,9,10,11] x.regs z.regs
  mem : z.ram = y.ram

theorem leave (h : Caller s src off n x) (pc : y.pc = 0x206239) (sp : y.regs[4] = s)
    (regs : KeepsRegs scratch x.regs y.regs) (w : Words s x y.ram) :
    Cert 4 y (Returned s x y) := by
  have bx : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have bp : Inside Inputs (s+16) 8 := (h.stack.sub 16 8 (by decide)).mono fun _ => .inl
  have ret : Inside Inputs (s+24) 8 := (h.stack.sub 24 8 (by decide)).mono fun _ => .inl
  apply Cert.atPc pc
  direct_step ip206239
  simp only [Form.add_value,sp]
  direct_step ip20623d
  · exact bx
  direct_step ip20623e
  · simpa [BitVec.add_assoc] using bp
  refine Cert.retTo ip20623f 0x20602d (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,BitVec.add_assoc] using ret
  · simpa [View.sp,View.reg,BitVec.add_assoc] using w.ret
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  · intro j hj keep
    have np : 4 ≠ j := fun e => keep (by simp [e])
    by_cases b : j = 3
    · subst j; simpa [View.put] using w.bx
    by_cases p : j = 5
    · subst j; simpa [View.put,BitVec.add_assoc] using w.bp
    simp [View.put,np,Ne.symm b,Ne.symm p]
    exact regs j hj (by simp [scratch,b,p]; simpa using keep)

end Kernel.Proofs.Direct.ProcRecovery.Source
