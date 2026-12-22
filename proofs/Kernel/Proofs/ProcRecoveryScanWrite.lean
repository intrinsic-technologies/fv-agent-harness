import Kernel.Proofs.ProcRecoveryScanDecision

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def publish (info entry high : Addr) (n : BitVec 16) (m : Ram) :=
  memStore (memStore (memStore m info entry) (info+8) (aligned high))
    (info+16) (BitVec.ofNat 32 n.toNat)

structure Written (s info entry high : Addr) (n : BitVec 16) (x y : View) : Prop where
  pc : y.pc = 0x206198
  sp : y.regs[4] = s+32
  code : y.regs[3] = 0
  mem : y.ram = publish info entry high n x.ram

variable {s src info entry high ret : Addr} {n : BitVec 16} {a : Acc}
  {x y z w : View} {m : Ram}

theorem destination (h : Validate.Caller s ret src info w) : Inside Workspace info 20 := by
  have := h.low
  have := h.afterSp
  have := h.separate
  have := h.fits
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem count32 (n : BitVec 16) :
    (n.setWidth 64).setWidth 32 = BitVec.ofNat 32 n.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := n.isLt
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n.toNat < 2^64 by omega)]

theorem write (h : Validate.Caller s ret src info w) (c : Complete s src info entry n a x)
    (d : Decision s info x y) : Cert 5 y (Written s info entry a.high n x) := by
  have pc : y.pc = 0x206187 := by rw [d.pc,ite_eq_left c.accept]
  have stack : Inside Inputs s 160 := h.localArea.mono fun _ => .inl
  have area := destination h
  have point : memLoad y.ram (s+72#64) 64 = entry := by rw [d.mem]; exact c.fixed.point
  have brk := d.brk.trans (congrArg aligned c.values.high)
  have count := congrArg (BitVec.setWidth 32) (d.count.trans c.fixed.count)
  have len := count.trans (count32 n)
  apply Cert.atPc pc
  wide_step ip206187
  · simp [d.bp,BitVec.add_assoc]; exact stack.sub 72 8 (by decide)
  wide_step ip20618b
  · rw [d.dest]
    exact ⟨by have := area.1; omega,area.2.1,fun _ l u => area.2.2 _ l (by omega)⟩
  wide_step ip20618e
  · rw [d.dest]; exact area.sub 8 8 (by decide)
  reg_step ip206192 with [Form.store32X,d.bp,BitVec.add_assoc,point,d.dest,brk,len]
  · exact area.sub 16 4 (by decide)
  direct_step ip206196
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using d.sp
  · simp [Form.xor_self]
  · simp [publish,d.mem]

theorem publish_frame (area : Inside Workspace info 20) :
    Frame (fun p => ¬ Window info.toNat 20 p) m (publish info entry high n m) := by
  have bound := area.1
  unfold publish
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add] <;> omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

theorem publish_fields (area : Inside Workspace info 20) :
    let t := publish info entry high n m
    memLoad t info 64 = entry ∧ memLoad t (info+8) 64 = aligned high ∧
      memLoad t (info+16) 32 = BitVec.ofNat 32 n.toNat := by
  have bound := area.1
  dsimp only [publish]
  simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
    [word64_at,dword_at,read_past,and_self]

theorem Written.valid (u : Written s info entry a.high n x y)
    (h : Validate.Caller s ret src info w) (c : Complete s src info entry n a x) :
    ValidatedElf y.ram (elfSrcSize y.ram src) info := by
  have f : Frame (fun p => ¬ Window info.toNat 20 p) x.ram y.ram := by
    rw [u.mem]; exact publish_frame (destination h)
  have := h.low
  have := h.afterSp
  have := h.separate
  have fr : Frame scratch x.ram y.ram := by
    refine f.mono ?_
    intro p hp
    unfold scratch Window at hp
    unfold Window
    omega
  have desc : Frame (Window src.toNat 24) x.ram y.ram :=
    f.mono fun p d b => by unfold Window at d b; omega
  have fields := publish_fields (entry := entry) (high := a.high) (n := n)
    (m := x.ram) (destination h)
  dsimp only at fields
  rw [← u.mem] at fields
  obtain ⟨e,b,k⟩ := fields
  obtain ⟨_,lo,hi,base,top⟩ := c.bounds.success c.hit
  rw [size_frame desc h.input.2.1 h.input.1]
  refine ⟨header_frame fr c.magic,n.toNat,table_frame fr c.table,k,?_⟩
  rw [e,b]
  exact ⟨lo,hi,brk_align_bounds base top⟩

theorem finish (h : Validate.Caller s ret src info w) (c : Complete s src info entry n a x) :
    Cert 18 x (Written s info entry a.high n x) :=
  (decision (h.localArea.mono fun _ => .inl) c.exit).bind (m := 5) fun _ d => write h c d

end Kernel.Proofs.Direct.ProcRecovery.Scan
