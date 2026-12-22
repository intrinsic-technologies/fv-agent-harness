import Kernel.Proofs.RunServiceRamfsWriteAllocSearch
import Kernel.Proofs.ColdGuardRngWriteStores
import Kernel.Proofs.RunServiceRamfsWritePool
import Kernel.Proofs.SysTransitionReadPublic

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open _root_.Kernel.Proofs.Direct.FsRun _root_.Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition (storeOK)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z t : View} {s a : Addr} {i j u b n : Nat} {w : InitialWorld} {C : Prop}
  {m r : Ram} {K : Addr → Prop}

theorem metaArea (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat+n ≤ 0x629300) :
    Inside Workspace a n :=
  ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem metaAway (safe : Away w K) (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat+n ≤ 0x629300) :
    ∀ k, k < n → ¬ K (a + BitVec.ofNat 64 k) := by
  intro k hk
  have := addr_sum a k (by omega)
  exact safe.meta _ (by omega) (by omega)

def mark (m : Ram) (j b : Nat) : Ram :=
  memStore (memStore m (bitmapAddr j) ((1#64 <<< b) ||| bitmapWord m j)) 0x4292e8 (bump j)

theorem markState (old : ColdGuardWrite.State w m) (hj : j < poolWords) :
    ColdGuardWrite.State w (mark m j b) :=
  (old.bitmap hj (1#64 <<< b)).hint hj

theorem markChanged (hj : j < poolWords) : Changed w s i m (mark m j b) :=
  (Changed.bitmap hj _).trans (Changed.hint _)

theorem markStack (st : Stack s) (hj : j < poolWords) :
    Frame (Window (s.toNat+16) 128) m (mark m j b) := by
  have := st.lo
  have := bitmapAddr_bounds (Nat.lt_trans hj pool_size.2.2)
  unfold mark
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
    (by decide) ?_
  · intro p hp l h
    unfold Window at hp
    omega
  · intro p hp l h
    unfold Window at hp
    change 0x4292e8 ≤ p.toNat at l
    change p.toNat < 0x4292e8+64/8 at h
    omega

theorem markFrame (fr : Frame Metadata m r) (hj : j < poolWords) :
    Frame Metadata (mark m j b) (mark r j b) := by
  have := bitmapAddr_bounds (Nat.lt_trans hj pool_size.2.2)
  have eq : bitmapWord r j = bitmapWord m j :=
    fr.load ⟨by omega,by omega,fun _ _ _ => .inr (by omega)⟩
  unfold mark
  rw [eq]
  exact (fr.storeBoth _ _).storeBoth _ _

theorem metaStore64 {pc next v : Addr} {rex : UInt8} {reg : BitVec 3} {am : AddrMode}
    {Q : View → Prop} (safe : Away w K) (site : SlotModel.Site pc (Form.store64 rex reg am))
    (htm : Tame pc (Form.store64 rex reg am)) (ip : x.pc = pc)
    (step : pc + BitVec.ofNat 64 (3+am.tail.length) = next)
    (ea : x.ea am (3+am.tail.length) = a)
    (val : x.reg (Direct.Form.operandReg rex reg) = v)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat+8 ≤ 0x629300)
    (cont : Track w C K n ⟨next,x.regs,x.flags,memStore x.ram a v⟩ Q) :
    Track w C K (n+1) x Q := by
  refine HighCert.ATrackTP.issue site ip ?_ ?_ htm (fun _ => ?_)
  · change Inside Workspace (x.ea am (3+am.tail.length)) 8
    rw [ea]
    exact metaArea lo hi
  · intro q
    change ∀ p b, (p,b) ∈ (Write.store (x.ea am (3+am.tail.length))
      (x.reg (Direct.Form.operandReg rex reg))).journal → ¬ K p
    rw [ea]
    exact storeOK (metaAway safe lo hi)
  · change Track w C K n ⟨x.pc+BitVec.ofNat 64 (3+am.tail.length),x.regs,x.flags,
      memStore x.ram (x.ea am (3+am.tail.length)) (x.reg (Direct.Form.operandReg rex reg))⟩ Q
    rw [ea,ip,step,val]
    exact cont

theorem markPair (safe : Away w K) (ip : x.pc = 0x2036c3) (idx : x.regs[6] = bump j)
    (val : x.regs[9] = (1#64 <<< b) ||| bitmapWord x.ram j) (hj : j < poolWords) :
    Track w C K 2 x (fun t => t.pc = 0x2036d2 ∧ t.regs = x.regs ∧ t.ram = mark x.ram j b) := by
  have bounds := bitmapAddr_bounds (Nat.lt_trans hj pool_size.2.2)
  refine metaStore64 safe (a := bitmapAddr j) (next := 0x2036cb) ip2036c3
    (tame_auto ip2036c3 rfl mxField_rfl) ip (by decide +kernel) ?_ val (by omega) bounds.2 ?_
  · change x.regs[6] <<< 3 + 0x429300#64 = _
    rw [idx,word_ea]
  refine metaStore64 safe (a := 0x4292e8) (next := 0x2036d2) ip2036cb
    (tame_auto ip2036cb rfl mxField_rfl) rfl (by decide +kernel) ?_ idx
    (by decide) (by decide) ?_
  · change (0x2036cb : Addr) + 7 + (0x225c16#32).signExtend 64 = 0x4292e8
    decide +kernel
  · exact .done ⟨rfl,rfl,rfl⟩

theorem markBitmap (safe : Away w K) (h : BitCursor y s u b 0x2036c0 z) (mask : z.regs[9] = 1#64 <<< b)
    (hj : scanIdx y s u < poolWords) :
    Track w C K 3 z (fun t => t.pc = 0x2036d2 ∧ KeepsRegs [9] z.regs t.regs ∧
      t.ram = mark (scratch y s) (scanIdx y s u) b) := by
  apply HighCert.ATrackTP.atPc h.ip
  tame_stepP ip2036c0 with [h.word,mask,h.ram]
  refine HighCert.ATrackTP.weaken (markPair (b := b) safe (by rfl) ?_ ?_ hj) ?_
  · simpa using h.si
  · simp only [Vector.getElem_set,↓reduceIte]
    rfl
  · rintro v ⟨ip,regs,mem⟩
    refine ⟨ip,?_,mem⟩
    rw [regs]
    intro k hk free
    simp at free
    simp [Ne.symm free]

theorem blockCalc (h d : Addr) (red : h + bump u - d = bump j) (b : Nat) :
    (h <<< 6) + bump (64*u) - (d <<< 6) + bump b = bump (64*j+b) := by
  have mult (n : Nat) : bump (64*n) = bump n <<< 6 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 (64*n) = BitVec.ofNat 64 n * BitVec.ofNat 64 64
    rw [← BitVec.ofNat_mul,Nat.mul_comm]
  rw [← bump_add,mult,mult,← red]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

structure ZeroArgs (y : View) (s : Addr) (j b : Nat) (v : View) : Prop where
  ip : v.pc = 0x2036e9
  sp : v.regs[4] = s+16
  bp : v.regs[5] = s+128
  di : v.regs[7] = page j b
  block : v.regs[14] = bump (64*j+b)
  offset : v.regs[13] = y.regs[10]
  count : v.regs[15] = y.regs[13]
  upper : Upper y v
  ram : v.ram = mark (scratch y s) j b

theorem zeroSetup (h : BitCursor y s u b 0x2036c0 z)
    (pc : t.pc = 0x2036d2) (keep : KeepsRegs [9] z.regs t.regs)
    (ram : t.ram = mark (scratch y s) (scanIdx y s u) b) :
    SCert 7 t (ZeroArgs y s (scanIdx y s u) b) := by
  have eqBlock : (t.regs[14] <<< 6) + t.regs[3] - (t.regs[2] <<< 6) + t.regs[1] =
      bump (64*scanIdx y s u+b) := by
    rw [keep 14 (by decide) (by decide),keep 3 (by decide) (by decide),
      keep 2 (by decide) (by decide),keep 1 (by decide) (by decide),h.hint,h.bx,h.cx]
    exact blockCalc _ _ h.reduce b
  have prev : scanKeep y.regs t.regs := h.keep.trans (keep.mono (by simp))
  have upper : Upper y t := fun j hj hi => prev j hj (by simp; omega)
  apply SCert.atPc pc
  s_step ip2036d2 with [shiftResult]
  s_step ip2036d6 with []
  s_step ip2036d9 with [shiftResult]
  s_step ip2036dd with [Direct.UserMap.sub64]
  s_step ip2036e0 with [eqBlock]
  s_step ip2036e3 with []
  s_step ip2036e6 with []
  refine .done ⟨rfl,?_,?_,?_,?_,?_,?_,?_,ram⟩
  · simpa using (keep 4 (by decide) (by decide)).trans h.sp
  · simpa using (keep 5 (by decide) (by decide)).trans h.bp
  · simpa using (keep 7 (by decide) (by decide)).trans h.di
  · first | (simp; done) | simpa using eqBlock
  · simpa using prev 10 (by decide) (by decide)
  · simpa using prev 13 (by decide) (by decide)
  · intro j hj hi
    simpa (disch := omega) using upper j hj hi

theorem prepareZero (safe : Away w K) (h : BitCursor y s u b 0x2036c0 z) (mask : z.regs[9] = 1#64 <<< b)
    (hj : scanIdx y s u < poolWords) :
    Track w C K 10 z (ZeroArgs y s (scanIdx y s u) b) := by
  refine (markBitmap safe h mask hj).bind (k := 7) ?_
  rintro t ⟨pc,keep,ram⟩
  exact fromStack safe (zeroSetup h pc keep ram)

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
