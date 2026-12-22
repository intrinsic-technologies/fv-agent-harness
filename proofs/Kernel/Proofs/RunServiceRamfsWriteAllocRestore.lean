import Kernel.Proofs.RunServiceRamfsWriteAllocMark

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z t : View} {s ip : Addr} {i j u b k d : Nat} {m r : Ram}
  {w : InitialWorld} {C : Prop} {K : Addr → Prop}

structure SavedCursor (x : View) (s : Addr) (i k : Nat) (m : Ram) : Prop
    extends Locals x s i m where
  done : memLoad m (s+40) 64 = bump k
  ptr : memLoad m (s+56) 64 = blkAddr i (blockIndex x.regs[6] k)

theorem savedCursor (h : Piece x s i k y) (st : Stack s)
    (fr : Frame (Window (s.toNat+16) 128) (scratch y s) r) :
    SavedCursor x s i k r := by
  have := st.lo
  have := st.hi
  refine ⟨(scratch_locals st h.locals).frame st (fr.mono ?_),?_,?_⟩
  · intro p hp
    unfold live Window at hp
    unfold Window
    omega
  · refine Eq.trans (fr.load ?_) (scratch_count h)
    exact Inside.plus (k := 40) (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩
  · refine Eq.trans (fr.load ?_) (scratch_slot h st)
    exact Inside.plus (k := 56) (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩

theorem SavedCursor.afterBlock (h : SavedCursor x s i k m) (st : Stack s)
    (hi : i < 256) (idx : blockIndex x.regs[6] k < 2048) (v : BitVec 32) :
    SavedCursor x s i k (memStore m (blkAddr i (blockIndex x.regs[6] k)) v) := by
  have := st.lo
  have := inodeAddr_bounds hi
  have := blkAddr_bounds hi idx
  refine ⟨h.toLocals.frame st ?_,?_,?_⟩
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp l r
    unfold live Window at hp
    omega
  · have := st.hi
    rw [read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega)]
    exact h.done
  · have := st.hi
    rw [read_past _ _ _ _ _ (by unfold Separate; simp [BitVec.toNat_add]; omega)]
    exact h.ptr

structure Reload (x : View) (s : Addr) (k : Nat) (z : View) : Prop where
  sp : z.regs[4] = s+16
  bp : z.regs[5] = s+128
  offset : z.regs[10] = bump (inPage x.regs[6] k)
  count : z.regs[13] = bump (part x k)
  limit : z.regs[15] = bump poolWords
  upper : Upper x z

structure ReadyBlock (x : View) (s : Addr) (k d : Nat) (ip : Addr) (z : View) : Prop
    extends Reload x s k z where
  pc : z.pc = ip
  dx : z.regs[2] = bump d
  bx : z.regs[3] = x.regs[6]
  len : z.regs[14] = x.regs[1]

theorem afterZero (h : ZeroArgs y s j b t) (src : Piece x s i k y)
    (zero : Direct.HighCopy.Zeroed s 0x2036ee (kva (page j b)) (page j b) t z)
    (saved : SavedCursor x s i k z.ram) (st : Stack s) :
    SCert 7 z (fun q => q.pc = 0x203726 ∧ Reload x s k q ∧
      q.regs[0] = bump (64*j+b) ∧ q.ram = z.ram) := by
  have sp := zero.sp.trans h.sp
  have bp := (zero.regs 5 (by decide) (by decide)).trans h.bp
  have off := (zero.regs 13 (by decide) (by decide)).trans (h.offset.trans src.offset)
  have count := (zero.regs 15 (by decide) (by decide)).trans (h.count.trans src.count)
  have blk := (zero.regs 14 (by decide) (by decide)).trans h.block
  have upper : Upper x z := (src.upper.trans h.upper).trans
    (fun l hl high => zero.regs l hl (by simp; omega))
  apply SCert.atPc zero.pc
  s_step ip2036ee with [off]
  s_step ip2036f1 with [count]
  s_step ip2036f4 with [bp,BitVec.add_assoc,saved.limit]
  · exact st.inputs.sub 24 8 (by decide)
  s_step ip2036f8 with []
  s_step ip2036fd with [blk]
  s_step ip203700 with [Direct.PrepCert.Form.testByte]
  refine Rules.jcc ip203703 0x203726 0x203705 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  refine .done ⟨rfl,⟨?_,?_,?_,?_,?_,?_⟩,?_,rfl⟩
  · simpa using sp
  · simpa using bp
  · simp
  · simp [part]
  · first | (simp; done) | simpa using saved.limit
  · intro l hl high
    simpa (disch := omega) using upper l hl high
  · simp

theorem reloadPos (pc : z.pc = 0x203726) (h : Reload x s k z)
    (ax : z.regs[0] = bump d) (saved : SavedCursor x s i k z.ram) (st : Stack s) :
    SCert 4 z (fun t => ReadyBlock x s k d 0x203740 t ∧ t.ram = z.ram) := by
  apply SCert.atPc pc
  s_step ip203726 with [ax]
  s_step ip203729 with [h.bp,BitVec.add_assoc,saved.pos]
  · exact st.inputs.sub 64 8 (by decide)
  s_step ip20372d with [h.bp,BitVec.add_assoc,saved.len]
  · exact st.inputs.sub 72 8 (by decide)
  s_step ip203731 with []
  refine .done ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_⟩,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.offset
  · simpa using h.count
  · simpa using h.limit
  · intro l hl high
    simpa (disch := omega) using h.upper l hl high
  · simp
  · first | (simp; done) | simpa using saved.pos
  · first | (simp; done) | simpa using saved.len

theorem restoreBlock (h : ZeroArgs y s j b t) (src : Piece x s i k y)
    (zero : Direct.HighCopy.Zeroed s 0x2036ee (kva (page j b)) (page j b) t z)
    (saved : SavedCursor x s i k z.ram) (st : Stack s) :
    SCert 11 z (fun q => ReadyBlock x s k (64*j+b) 0x203740 q ∧ q.ram = z.ram) := by
  refine (afterZero h src zero saved st).bind (m := 4) ?_
  rintro v ⟨pc,rld,ax,ram⟩
  rw [← ram] at saved ⊢
  exact reloadPos pc rld ax saved st

theorem blockSign (hd : d < 64*poolWords) : (bump d).msb = false := by
  rw [pool_words] at hd
  simp [bump,BitVec.msb_eq_decide]
  omega

theorem blockPositive (hd : d < 64*poolWords) (af : Bool) :
    condHolds 8 (testSpec af (bump d) (bump d)) = false := by
  change (bump d &&& bump d).msb = false
  rw [BitVec.and_self,blockSign hd]

theorem blockJns (hd : d < 64*poolWords) (af : Bool) :
    condHolds 9 (testSpec af (bump d) (bump d)) = true := by
  change (!(bump d &&& bump d).msb) = true
  rw [BitVec.and_self,blockSign hd]
  rfl

def blockEntry (d : Nat) : BitVec 32 := (bump d + 1).setWidth 32

theorem blockValue (hd : d < 64*poolWords) : (blockEntry d).toNat = d+1 := by
  rw [pool_words] at hd
  unfold blockEntry
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,bump,addr_nat (by omega)]
  change ((d+1)%2^64)%2^32 = _
  omega

theorem publishArgs (h : ReadyBlock x s k d 0x203740 z)
    (saved : SavedCursor x s i k z.ram) (st : Stack s) (hd : d < 64*poolWords) :
    SCert 4 z (fun t => ReadyBlock x s k d 0x20374c t ∧
      t.regs[1] = blkAddr i (blockIndex x.regs[6] k) ∧
      t.regs[0].setWidth 32 = blockEntry d ∧ t.ram = z.ram) := by
  apply SCert.atPc h.pc
  s_step ip203740 with [h.dx]
  s_step ip203743 with [h.bp,BitVec.add_assoc,saved.ptr]
  · exact st.inputs.sub 56 8 (by decide)
  refine Rules.jcc ip203747 0x203752 0x203749 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,blockPositive hd,Bool.false_eq_true,↓reduceIte]
  s_step ip203749 with [Direct.PrepMap.lea32,h.dx,leaSpec]
  refine .done ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_⟩,?_,?_,rfl⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.offset
  · simpa using h.count
  · simpa using h.limit
  · intro l hl high
    simpa (disch := omega) using h.upper l hl high
  · simpa using h.dx
  · simpa using h.bx
  · simpa using h.len
  · first | (simp; done) | simpa using saved.ptr
  · simp [blockEntry]

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
