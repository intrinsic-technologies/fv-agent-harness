import Kernel.Proofs.FamilyPathsResolveWalkBase

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Mid (x y : View) (s ret : Addr) (cur : BitVec 32) (r n : Nat) (F : BitVec 8) (z : View) :
    Prop where
  name : z.regs[3] = x.regs[9]
  sp : z.regs[4] = s+80
  bp : z.regs[5] = s+176
  curReg : z.regs[8] = cur.setWidth 64
  flag : z.regs[11].setWidth 8 = F
  buf : z.regs[12] = x.regs[2]
  pos : z.regs[13] = bump (r+n)
  ino : z.regs[14] = x.regs[8]
  dir : z.regs[15] = x.regs[1]
  locals : Locals x s ret z.ram
  path : Frame (Window x.regs[2].toNat 256) y.ram z.ram
  frame : Frame (scratchSafe x s) x.ram z.ram
  bytes : ∀ t, t < n → memLoad z.ram (x.regs[9]+bump t) 8 = memLoad y.ram (x.regs[2]+bump (r+t)) 8
  nul : memLoad z.ram (x.regs[9]+bump n) 8 = 0

variable {x y z u : View} {s ret : Addr} {i : Fin 16} {j r n : Nat} {cur : BitVec 32} {F : BitVec 8}

theorem Mid.move {cur' : BitVec 32} (h : Mid x y s ret cur r n F z) {l : List Nat}
    (k : KeepsRegs l z.regs u.regs) (hl : ∀ q ∈ [3,4,5,11,12,13,14,15], q ∉ l)
    (ram : u.ram = z.ram) (r8 : u.regs[8] = cur'.setWidth 64) : Mid x y s ret cur' r n F u := by
  have g (q : Nat) (hq : q < 32) (m : q ∈ [3,4,5,11,12,13,14,15]) : u.regs[q] = z.regs[q] :=
    k q hq (hl q m)
  refine ⟨(g 3 (by decide) (by decide)).trans h.name,(g 4 (by decide) (by decide)).trans h.sp,
    (g 5 (by decide) (by decide)).trans h.bp,r8,?_,(g 12 (by decide) (by decide)).trans h.buf,
    (g 13 (by decide) (by decide)).trans h.pos,(g 14 (by decide) (by decide)).trans h.ino,
    (g 15 (by decide) (by decide)).trans h.dir,?_,?_,?_,?_,?_⟩
  · rw [g 11 (by decide) (by decide)]; exact h.flag
  · rw [ram]; exact h.locals
  · rw [ram]; exact h.path
  · rw [ram]; exact h.frame
  · rw [ram]; exact h.bytes
  · rw [ram]; exact h.nul

theorem Mid.keep (h : Mid x y s ret cur r n F z) {l : List Nat}
    (k : KeepsRegs l z.regs u.regs) (hl : ∀ q ∈ [3,4,5,8,11,12,13,14,15], q ∉ l)
    (ram : u.ram = z.ram) : Mid x y s ret cur r n F u :=
  h.move k (fun q m => hl q (by simp at m ⊢; omega)) ram
    ((k 8 (by decide) (hl 8 (by decide))).trans h.curReg)

theorem Mid.cursor {cur' : BitVec 32} (h : Mid x y s ret cur r n F z)
    (r8 : z.regs[8] = cur'.setWidth 64) : Cursor x s cur' (r+n) z :=
  ⟨h.sp,h.bp,h.buf,h.name,r8,h.pos,h.ino,h.dir⟩

theorem Env.words (E : Env x y s ret i j) {m m' : Ram} (w : Words x s ret m)
    (h : Frame (Untouched x) m m') : Words x s ret m' := by
  have lo := E.st.lo
  have hi := E.st.hi
  have nb := E.name.2
  have d := E.out.dirLo
  have o := E.out.inoLo
  refine w.frame E.st (h.mono fun p hp => ?_)
  unfold Untouched Window
  unfold Window at hp
  omega

theorem dot_more (h : Mid x y s ret cur r n 0 z) (pc : z.pc = 0x204200) (hv : cur.toNat < 256) :
    Cert (4 + (8 + 3)) z (WalkAt x y s ret cur (r+n)) := by
  have c := dot_cur pc
  rw [h.flag,ite_eq_left rfl,ite_eq_left rfl] at c
  refine c.bind fun z5 d => ?_
  obtain ⟨pc5,cx5,_,keep5,ram5⟩ := d
  have h5 := h.keep keep5 (by decide) ram5
  have cx : z5.regs[1].setWidth 32 = cur := by rw [cx5,h.curReg,zext32_low,zext32_low]
  refine (nonfinal_raw pc5 cx hv).bind fun z6 d => ?_
  obtain ⟨pc6,r10,r8,keep6,ram6⟩ := d
  have h6 := h5.move keep6 (by decide) ram6 r8
  exact again pc6 r10 (h6.cursor h6.curReg) h6.locals h6.path h6.frame

theorem dotdot_more (E : Env x y s ret i j) (h : Mid x y s ret cur r n 0 z) (pc : z.pc = 0x20420c)
    (cx : z.regs[1] = BitVec.ofNat 64 (8296*cur.toNat)) (hv : cur.toNat < 256) :
    Cert (5 + (8 + 3)) z (WalkAt x y s ret (inoParent x.ram cur.toNat) (r+n)) := by
  have c := dot_parent pc cx hv
  rw [h.flag,ite_eq_left rfl,ite_eq_left rfl] at c
  refine c.bind fun z5 d => ?_
  obtain ⟨pc5,cx5,_,keep5,ram5⟩ := d
  have h5 := h.keep keep5 (by decide) ram5
  have pa : inoParent z.ram cur.toNat = inoParent x.ram cur.toNat :=
    inodes_parent (E.inodes h.frame) hv
  have cx' : z5.regs[1].setWidth 32 = inoParent x.ram cur.toNat := by rw [cx5,pa,zext32_low]
  refine (nonfinal_raw pc5 cx' (E.parents _ hv)).bind fun z6 d => ?_
  obtain ⟨pc6,r10,r8,keep6,ram6⟩ := d
  have h6 := h5.move keep6 (by decide) ram6 r8
  exact again pc6 r10 (h6.cursor h6.curReg) h6.locals h6.path h6.frame

theorem dot_final (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x2041da)
    (dl : z.regs[2].setWidth 8 = 0) {v : BitVec 32} (cx : z.regs[1].setWidth 32 = v)
    (hv : v.toNat < 256) (r10 : z.regs[10] = 1) : Cert (11 + 11) z (Post x s ret) := by
  have nm : NameBuf z.regs[3] := by rw [h.name]; exact E.name
  refine (final_dot pc dl cx hv nm h.ino h.dir r10 h.sp (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind
    fun u d => ?_
  obtain ⟨pcu,r10u,axu,spu,ramu⟩ := d
  rw [h.name] at ramu
  obtain ⟨fr,ok⟩ := E.dot_success h.frame hv
  have un : Frame (Untouched x) z.ram u.ram := by
    rw [ramu]
    exact E.storeIno (E.storeDir (E.storeName (Frame.refl _) _) _) _
  refine exit_ok E pcu r10u axu spu (E.words h.locals.words un) ?_ ?_
  · rw [ramu]; exact fr
  · rw [ramu]; exact ok

theorem dot_last (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x204200)
    (r10 : z.regs[10] = 1) (hv : cur.toNat < 256) : Cert (5 + (11 + 11)) z (Post x s ret) := by
  have c := dot_cur pc
  rw [h.flag,ite_eq_right (by decide),ite_eq_right (by decide)] at c
  refine c.bind fun z5 d => ?_
  obtain ⟨pc5,cx5,dl5,keep5,ram5⟩ := d
  have h5 := h.keep keep5 (by decide) ram5
  have cx : z5.regs[1].setWidth 32 = cur := by rw [cx5,h.curReg,zext32_low,zext32_low]
  have r10' : z5.regs[10] = 1 := (keep5 10 (by decide) (by decide)).trans r10
  exact dot_final E h5 pc5 dl5 cx hv r10'

theorem dotdot_last (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x20420c)
    (cx : z.regs[1] = BitVec.ofNat 64 (8296*cur.toNat)) (r10 : z.regs[10] = 1)
    (hv : cur.toNat < 256) : Cert (4 + (11 + 11)) z (Post x s ret) := by
  have c := dot_parent pc cx hv
  rw [h.flag,ite_eq_right (by decide),ite_eq_right (by decide)] at c
  refine c.bind fun z5 d => ?_
  obtain ⟨pc5,cx5,dl5,keep5,ram5⟩ := d
  have h5 := h.keep keep5 (by decide) ram5
  have pa : inoParent z.ram cur.toNat = inoParent x.ram cur.toNat :=
    inodes_parent (E.inodes h.frame) hv
  have cx' : z5.regs[1].setWidth 32 = inoParent x.ram cur.toNat := by rw [cx5,pa,zext32_low]
  have r10' : z5.regs[10] = 1 := (keep5 10 (by decide) (by decide)).trans r10
  exact dot_final E h5 pc5 dl5 cx' (E.parents _ hv) r10'

def ScanKept (s p : Addr) : Prop :=
  ¬ Window (s.toNat+64) 16 p ∧ ¬ Window (s.toNat+104) 8 p ∧ ¬ Window (s.toNat+128) 4 p ∧
    ¬ Window (s.toNat+135) 1 p

theorem setup_kept (st : Stack s) (z : View) (cur : BitVec 32) :
    Frame (ScanKept s) z.ram (setupRam z s cur) := by
  have hi := st.hi
  have e104 : (s + 104 : Addr).toNat = s.toNat + 104 := stack_off st 104 (by omega)
  have e128 : (s + 128 : Addr).toNat = s.toNat + 128 := stack_off st 128 (by omega)
  have e135 : (s + 135 : Addr).toNat = s.toNat + 135 := stack_off st 135 (by omega)
  unfold setupRam
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _)
    ?_ ?_) ?_ ?_) ?_ ?_
  · rw [e104]; omega
  · intro p hp l u; rw [e104] at l u; exact hp.2.1 ⟨by omega,by omega⟩
  · rw [e128]; omega
  · intro p hp l u; rw [e128] at l u; exact hp.2.2.1 ⟨by omega,by omega⟩
  · rw [e135]; omega
  · intro p hp l u; rw [e135] at l u; exact hp.2.2.2 ⟨by omega,by omega⟩

theorem Mid.after (E : Env x y s ret i j) (h : Mid x y s ret cur r n F z) {m : Ram}
    (fr : Frame (Kept s) (setupRam z s cur) m) :
    Locals x s ret m ∧ Frame (Window x.regs[2].toNat 256) y.ram m ∧
      Frame (scratchSafe x s) x.ram m := by
  have lo := E.st.lo
  have hi := E.st.hi
  have b := E.buf.2
  have nb := E.name.2
  have q : Frame (ScanKept s) z.ram m :=
    (setup_kept E.st z cur).trans (fr.mono fun p hp => ⟨hp.1,hp.2.1⟩)
  refine ⟨h.locals.frame E.st (q.mono fun p hp => ?_),h.path.trans (q.mono fun p hp => ?_),
    h.frame.trans (q.mono fun p hp => ?_)⟩
  · unfold ScanKept Window; unfold savedArea Window at hp; omega
  · unfold ScanKept Window; unfold Window at hp; omega
  · unfold ScanKept Window; unfold scratchSafe OutsideCopy Window at hp; omega

theorem Mid.same (E : Env x y s ret i j) (h : Mid x y s ret cur r n F z) (fit : n ≤ 60) :
    SameScan (terminate y.ram x.regs[2] x.regs[9] r n) (setupRam z s cur) x.regs[9] n := by
  have lo := E.st.lo
  have hi := E.st.hi
  have nb := E.name.2
  have nl := E.name.1
  have sk := setup_kept E.st z cur
  have tf := terminate_frame y.ram x.regs[2] r E.name fit
  have cf := E.copied.frame
  have xR : Frame Inodes x.ram (terminate y.ram x.regs[2] x.regs[9] r n) :=
    (cf.mono fun p hp => by unfold OutsideCopy Window; unfold Inodes Window at hp; have := E.buf.1; omega).trans
      (tf.mono fun p hp => by unfold Window; unfold Inodes Window at hp; omega)
  have xm : Frame Inodes x.ram (setupRam z s cur) :=
    (E.inodes h.frame).trans (sk.mono fun p hp => by unfold ScanKept Window; unfold Inodes Window at hp; omega)
  have nameIn (t : Nat) (ht : t ≤ 60) :
      memLoad (setupRam z s cur) (x.regs[9]+bump t) 8 = memLoad z.ram (x.regs[9]+bump t) 8 := by
    have e : (x.regs[9]+bump t).toNat = x.regs[9].toNat + t := addr_sum _ _ (by omega)
    apply sk.load
    refine ⟨by omega,by omega,fun p l u => ?_⟩
    unfold ScanKept Window; omega
  refine ⟨(frame_symm xR).trans xm,fun t ht => ?_,terminate_zero _ _ _ _ _,by omega⟩
  unfold byteA
  rw [nameIn t (by omega)]
  rcases Nat.lt_or_ge t n with lt | ge
  · rw [terminate_byte _ _ _ E.name fit lt,h.bytes t lt]
  · have tn : t = n := by omega
    subst tn
    rw [terminate_zero,h.nul]

theorem scan_go (E : Env x y s ret i j) (h : Mid x y s ret cur r n F z) (pc : z.pc = 0x2040f5)
    (r10 : z.regs[10] = 1) (fit : n ≤ 60) :
    Cert (6 + scanCost (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1) z
      (ScanAt (setupRam z s cur) s F cur x.regs[9] x.regs[2] (bump (r+n))
        (scanRes (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1)) := by
  have hi := E.st.hi
  have setup := scan_setup pc E.st h.bp h.sp h.curReg h.name r10
  rw [h.flag,h.buf,h.pos] at setup
  refine setup.bind fun z1 hd => ?_
  have same := h.same E fit
  rw [← same.cost 255 1 (by decide),← same.res 255 1 (by decide)]
  have e88 : (s + 88 : Addr).toNat = s.toNat + 88 := stack_off E.st 88 (by omega)
  have e104 : (s + 104 : Addr).toNat = s.toNat + 104 := stack_off E.st 104 (by omega)
  have e128 : (s + 128 : Addr).toNat = s.toNat + 128 := stack_off E.st 128 (by omega)
  have e135 : (s + 135 : Addr).toNat = s.toNat + 135 := stack_off E.st 135 (by omega)
  have fl : memLoad (setupRam z s cur) (s+135) 8 = F := by
    unfold setupRam
    rw [read_back (k := 8) _ _ _ (by decide) (by decide)]
    exact h.flag
  have cw : memLoad (setupRam z s cur) (s+128) 32 = cur := by
    unfold setupRam
    rw [read_past (l := 8) _ _ _ _ 32 (by unfold Separate; rw [e135,e128]; omega),
      read_back (k := 32) _ _ _ (by decide) (by decide)]
  have nm : memLoad (setupRam z s cur) (s+88) 64 = x.regs[9] := by
    unfold setupRam
    rw [read_past (l := 8) _ _ _ _ 64 (by unfold Separate; rw [e135,e88]; omega),
      read_past (l := 32) _ _ _ _ 64 (by unfold Separate; rw [e128,e88]; omega),
      read_past (l := 64) _ _ _ _ 64 (by unfold Separate; rw [e104,e88]; omega)]
    exact h.locals.name
  exact dir_scan_res E.st E.st.callStack E.readable E.below fl cw nm 255 1 (by omega) (by omega)
    (by omega) hd

theorem Mid.outs (E : Env x y s ret i j) (h : Mid x y s ret cur r n F z) :
    memLoad (setupRam z s cur) (s+112) 64 = x.regs[8] ∧
      memLoad (setupRam z s cur) (s+120) 64 = x.regs[1] := by
  have hi := E.st.hi
  have e104 : (s + 104 : Addr).toNat = s.toNat + 104 := stack_off E.st 104 (by omega)
  have e112 : (s + 112 : Addr).toNat = s.toNat + 112 := stack_off E.st 112 (by omega)
  have e120 : (s + 120 : Addr).toNat = s.toNat + 120 := stack_off E.st 120 (by omega)
  have e128 : (s + 128 : Addr).toNat = s.toNat + 128 := stack_off E.st 128 (by omega)
  have e135 : (s + 135 : Addr).toNat = s.toNat + 135 := stack_off E.st 135 (by omega)
  unfold setupRam
  constructor
  · rw [read_past (l := 8) _ _ _ _ 64 (by unfold Separate; rw [e135,e112]; omega),
      read_past (l := 32) _ _ _ _ 64 (by unfold Separate; rw [e128,e112]; omega),
      read_past (l := 64) _ _ _ _ 64 (by unfold Separate; rw [e104,e112]; omega)]
    exact h.locals.ino
  · rw [read_past (l := 8) _ _ _ _ 64 (by unfold Separate; rw [e135,e120]; omega),
      read_past (l := 32) _ _ _ _ 64 (by unfold Separate; rw [e128,e120]; omega),
      read_past (l := 64) _ _ _ _ 64 (by unfold Separate; rw [e104,e120]; omega)]
    exact h.locals.dir

theorem kept_inodes (st : Stack s) : ∀ p, Inodes p → Kept s p := by
  intro p hp
  have := st.lo
  unfold Inodes Window at hp
  unfold Kept Outside Window
  omega

theorem none_more (E : Env x y s ret i j) (h : Mid x y s ret cur r n 0 z)
    (sa : ScanAt (setupRam z s cur) s 0 cur x.regs[9] x.regs[2] (bump (r+n)) none u) :
    Cert (5 + (8 + 11)) u (Post x s ret) := by
  obtain ⟨ino,dir⟩ := h.outs E
  refine (scan_none sa E.st ino dir).bind fun z2 sd => ?_
  obtain ⟨l,_,fr⟩ := h.after E sd.frame
  refine (nonfinal_none sd rfl).bind fun u2 d => ?_
  obtain ⟨pc2,r10,ax,sp,ram⟩ := d
  exact exit_error E pc2 r10 ax sp (by rw [ram]; exact l.words) (by decide) (by decide)
    (by rw [ram]; exact fr)

theorem none_last (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (hv : cur.toNat < 256)
    (sa : ScanAt (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) none u) :
    Cert (5 + (7 + 11)) u (Post x s ret) := by
  obtain ⟨ino,dir⟩ := h.outs E
  refine (scan_none sa E.st ino dir).bind fun z2 sd => ?_
  obtain ⟨l,_,fr⟩ := h.after E sd.frame
  refine (final_out sd (by decide) (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind fun u2 d => ?_
  obtain ⟨pc2,r10,ax,sp,ram⟩ := d
  obtain ⟨fr',ok⟩ := E.name_success fr hv (c := (0xffffffff : Addr).setWidth 32) (.inr (by decide))
    (fun ne => absurd (by decide) ne)
  have un : Frame (Untouched x) z2.ram u2.ram := by
    rw [ram]
    exact E.storeIno (E.storeDir (Frame.refl _) _) _
  refine exit_ok E pc2 r10 ax sp (E.words l.words un) ?_ ?_
  · rw [ram]; exact fr'
  · rw [ram]; exact ok

theorem bump_low {jj : Nat} (hj : jj < 256) : ((bump jj).setWidth 32).toNat = jj := by
  simp [bump]
  omega

theorem found_more (E : Env x y s ret i j) (h : Mid x y s ret cur r n 0 z) {jj : Nat}
    (sa : ScanAt (setupRam z s cur) s 0 cur x.regs[9] x.regs[2] (bump (r+n)) (some jj) u) :
    Cert (5 + (8 + 3)) u (WalkAt x y s ret (BitVec.ofNat 32 jj) (r+n)) := by
  obtain ⟨_,j2,lf⟩ := sa
  obtain ⟨ino,dir⟩ := h.outs E
  refine (scan_found lf E.st ino dir).bind fun z2 sd => ?_
  obtain ⟨l,p,fr⟩ := h.after E sd.frame
  refine (nonfinal_found sd rfl j2).bind fun u2 d => ?_
  obtain ⟨pc2,r10,r8,keep,ram⟩ := d
  have g (q : Nat) (hq : q < 32) (m : q ∈ [3,4,5,12,13,14,15]) : u2.regs[q] = z2.regs[q] :=
    keep q hq (by simp at m ⊢; omega)
  have c : Cursor x s (BitVec.ofNat 32 jj) (r+n) u2 :=
    ⟨(g 4 (by decide) (by decide)).trans sd.sp,(g 5 (by decide) (by decide)).trans sd.bp,
      (g 12 (by decide) (by decide)).trans sd.r12,(g 3 (by decide) (by decide)).trans sd.name,r8,
      (g 13 (by decide) (by decide)).trans sd.r13,(g 14 (by decide) (by decide)).trans sd.r14,
      (g 15 (by decide) (by decide)).trans sd.r15⟩
  exact again pc2 r10 c (by rw [ram]; exact l) (by rw [ram]; exact p) (by rw [ram]; exact fr)

theorem found_last (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (hv : cur.toNat < 256)
    {jj : Nat} (sa : ScanAt (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) (some jj) u) :
    Cert (5 + (7 + 11)) u (Post x s ret) := by
  obtain ⟨_,j2,lf⟩ := sa
  obtain ⟨ino,dir⟩ := h.outs E
  refine (scan_found lf E.st ino dir).bind fun z2 sd => ?_
  obtain ⟨l,_,fr⟩ := h.after E sd.frame
  refine (final_out sd (by decide) (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind fun u2 d => ?_
  obtain ⟨pc2,r10,ax,sp,ram⟩ := d
  have low := bump_low j2
  have link : inoParent z2.ram ((bump jj).setWidth 32).toNat = cur := by
    rw [low,inodes_parent (sd.frame.mono (kept_inodes E.st)) j2]
    exact lf.cand.2.2
  obtain ⟨fr',ok⟩ := E.name_success fr hv (.inl (by rw [low]; exact j2)) (fun _ => link)
  have un : Frame (Untouched x) z2.ram u2.ram := by
    rw [ram]
    exact E.storeIno (E.storeDir (Frame.refl _) _) _
  refine exit_ok E pc2 r10 ax sp (E.words l.words un) ?_ ?_
  · rw [ram]; exact fr'
  · rw [ram]; exact ok

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
