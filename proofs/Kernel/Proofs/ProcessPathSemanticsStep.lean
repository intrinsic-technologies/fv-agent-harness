import Kernel.Proofs.ProcessPathSemanticsWalk

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessPath (Answer AtIndex)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {x y z z' u : View} {s ret v : Addr} {i : Fin 16} {j k r n : Nat} {cur : BitVec 32}

namespace PathFailure

def Post (x : View) (s ret : Addr) (z : View) : Prop :=
  Signed.Post x s ret z ∧ z.regs[0] ≠ 0

theorem Back.error (back : Back x s ret v z) (nz : v ≠ 0) (nb : v.msb = true)
    (ne : v ≠ 0xffffffffffffffef) (fr : Frame (scratchSafe x s) x.ram z.ram) :
    Post x s ret z :=
  ⟨Signed.Back.error back nz nb ne fr,by rw [back.ax]; exact nz⟩

theorem Copied.error_post (c : Copied x s ret y) (st : Stack s) (low : ret.toNat < 2^30)
    (bad : Failed y.regs[0]) : Cert 10 y (Post x s ret) := by
  refine (c.failed st low bad).weaken ?_
  rintro z ⟨r,code,_,fr⟩
  have back : Back x s ret z.regs[0] z :=
    ⟨r.pc,r.sp,rfl,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15⟩
  exact Back.error back (by rcases code with h|h <;> rw [h] <;> decide)
    (by rcases code with h|h <;> rw [h] <;> decide)
    (by rcases code with h|h <;> rw [h] <;> decide)
    (fr.mono fun _ hp => hp.1)

theorem Copied.empty_post (c : Copied x s ret y) (st : Stack s) (low : ret.toNat < 2^30)
    (buf : Buffer x.regs[2]) (ax : y.regs[0] = bump 0)
    (nul : Terminated y.ram x.regs[2] 0) : Cert 14 y (Post x s ret) := by
  refine (c.empty st low buf ax nul).weaken fun z r => ?_
  have back : Back x s ret 0xfffffffffffffffe z :=
    ⟨r.pc,r.sp,r.ax,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15⟩
  exact Back.error back (by decide) (by decide) (by decide) (r.frame.mono fun _ hp => hp.1)

theorem exit_error (E : Env x y s ret i j) (pc : z.pc = 0x203f8d) (flag : z.regs[10] = 1)
    (code : z.regs[0] = v) (sp : z.regs[4] = s+80) (w : Words x s ret z.ram) (nz : v ≠ 0)
    (nb : v.msb = true) (ne : v ≠ 0xffffffffffffffef) (fr : Frame (scratchSafe x s) x.ram z.ram) :
    Cert 11 z (Post x s ret) :=
  (exit_back pc flag code sp E.st E.low w).weaken fun _ ⟨back,ram⟩ =>
    Back.error back nz nb ne (by rw [ram]; exact fr)

theorem none_more (E : Env x y s ret i j) (h : Mid x y s ret cur r n 0 z)
    (sa : ScanAt (setupRam z s cur) s 0 cur x.regs[9] x.regs[2] (bump (r+n)) none u) :
    Cert (5 + (8 + 11)) u (Post x s ret) := by
  obtain ⟨ino,dir⟩ := h.outs E
  refine (scan_none sa E.st ino dir).bind fun z2 sd => ?_
  obtain ⟨l,_,fr⟩ := h.after E sd.frame
  refine (nonfinal_none sd rfl).bind fun u2 d => ?_
  obtain ⟨pc2,r10,ax,sp,ram⟩ := d
  exact exit_error E pc2 r10 ax sp (by rw [ram]; exact l.words) (by decide) (by decide) (by decide)
    (by rw [ram]; exact fr)

theorem long_case (E : Env x y s ret i j) (hz : WalkAt x y s ret cur k z)
    (a : AtByte x z s cur r j z') (lt : r < j) (comp : Component y.ram x.regs[2] r n)
    (long : 60 < n) : Cert (4+12*60+7+13) z' (Post x s ret) := by
  have ne : r ≠ j := by omega
  have pc : z'.pc = 0x203fe2 := by rw [a.pc,ite_eq_right ne]
  have pz : Frame (Window x.regs[2].toNat 256) y.ram z'.ram := by rw [a.ram]; exact hz.path
  have w : Words x s ret z'.ram := by rw [a.ram]; exact hz.locals.words
  have fr : Frame (scratchSafe x s) x.ram z'.ram := by rw [a.ram]; exact hz.frame
  refine (reject_long pc a.toCursor E.buf E.name E.sep (comp.frame E.buf pz) long E.st E.low w fr).weaken
    fun u d => ?_
  exact Back.error d.1 (by decide) (by decide) (by decide) d.2

theorem dir_notdir {v : View} {F : BitVec 8} (E : Env x y s ret i j) (h : Mid x y s ret cur r n F v) (pc : v.pc = 0x20407b)
    (hv : cur.toNat < 256) (nd : ¬ curIsDir x.ram cur.toNat) : Cert (8 + (11 + 1)) v (Post x s ret) := by
  have e : BitVec.ofNat 32 cur.toNat = cur := by simp
  have cr : v.regs[8] = (BitVec.ofNat 32 cur.toNat).setWidth 64 := by rw [e]; exact h.curReg
  refine (dir_load hv pc cr).bind fun y1 dl => ?_
  have nd' : ¬ curIsDir v.ram cur.toNat := by
    unfold curIsDir at nd ⊢
    rw [inodes_mode (E.inodes h.frame) hv]
    exact nd
  have jump := dl.jump
  rw [ite_eq_right nd'] at jump
  refine Cert.jcc32 ip2040a6 0x203f8d 0x2040ac (by decide +kernel) rfl (by decide) dl.pc ?_
  rw [jump]
  have sp : y1.regs[4] = s+80 := (dl.keep 4 (by decide) (by decide)).trans h.sp
  exact exit_error E rfl dl.r10 dl.ax sp (dl.ram ▸ h.locals.words : Words x s ret y1.ram)
    (by decide) (by decide) (by decide) (dl.ram ▸ h.frame : Frame (scratchSafe x s) x.ram y1.ram)

end PathFailure

namespace PathWalk

def Result (x y : View) (s ret : Addr) (i : Fin 16) (j : Nat) (z : View) : Prop :=
  Signed.Post x s ret z ∧ (z.regs[0] = 0 → Linked.Success x z.ram ∧ Answer x y i j z.ram)

theorem failed {cost : Nat} (h : Cert cost z (PathFailure.Post x s ret)) :
    Cert cost z (Result x y s ret i j) :=
  h.weaken fun _ no => ⟨no.1,fun eq => (no.2 eq).elim⟩

theorem exit (E : Env x y s ret i j) (pc : z.pc = 0x203f8d) (flag : z.regs[10] = 1)
    (code : z.regs[0] = 0) (sp : z.regs[4] = s+80) (w : Words x s ret z.ram)
    (fr : Frame (outside x s) x.ram z.ram) (ok : Linked.Success x z.ram)
    (value : Answer x y i j z.ram) : Cert 11 z (Result x y s ret i j) :=
  (exit_back pc flag code sp E.st E.low w).weaken fun _ ⟨back,ram⟩ =>
    ⟨⟨back.pc,back.sp,back.bx,back.bp,back.r12,back.r13,back.r14,back.r15,
        by rw [back.ax]; exact fun h => (h rfl).elim,by rw [ram]; exact fr,
        fun _ => by rw [ram]; exact ok.1,by rw [back.ax]; decide⟩,
      fun _ => by rw [ram]; exact ⟨ok,value⟩⟩

theorem trailing (E : Env x y s ret i j) (hz : WalkAt x y s ret cur k z)
    (a : AtByte x z s cur r j z') (e : r = j) (hv : cur.toNat < 256)
    (atK : AtIndex x y i j cur k) (sl : Slashes y.ram x.regs[2] k j) :
    Cert (8 + 8) z' (Result x y s ret i j) := by
  have pc : z'.pc = 0x20421b := by rw [a.pc,ite_eq_left e]
  have nm : NameBuf z'.regs[3] := by rw [a.name]; exact E.name
  refine (path_end pc a.curReg hv nm a.ino a.dir (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind fun u d => ?_
  obtain ⟨pcu,axu,spu,ramu⟩ := d
  rw [a.name,a.ram] at ramu
  obtain ⟨fr,ok⟩ := Linked.Env.end_success E hz.frame hv
  have un : Frame (Untouched x) z.ram u.ram := by
    rw [ramu]
    exact E.storeName (E.storeIno (E.storeDir (Frame.refl _) _) _) _
  refine (restore pcu (spu.trans a.sp) E.st E.low (E.words hz.locals.words un)).weaken
    fun w rt => ?_
  refine ⟨⟨rt.pc,rt.sp,rt.bx,rt.bp,rt.r12,rt.r13,rt.r14,rt.r15,
    by rw [rt.ax,axu]; exact fun h => (h rfl).elim,
    by rw [rt.ram,ramu]; exact fr,fun _ => by rw [rt.ram,ramu]; exact ok.1,
    by rw [rt.ax,axu]; decide⟩,fun _ => ?_⟩
  rw [rt.ram,ramu]
  refine ⟨ok,atK.answer sl hv ?_ ?_⟩
  · rw [read_past (l := 8) _ _ _ _ 32 E.nameIno,read_back (k := 32) _ _ _ (by decide) (by decide)]
  · exact read_back _ _ _ (by decide) (by decide)

theorem dotOut (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x2041da)
    (dl : z.regs[2].setWidth 8 = 0) {v : BitVec 32} (cx : z.regs[1].setWidth 32 = v)
    (hv : v.toNat < 256) (r10 : z.regs[10] = 1)
    (loc : AtIndex x y i j v (r+n)) (sl : Slashes y.ram x.regs[2] (r+n) j) :
    Cert (11 + 11) z (Result x y s ret i j) := by
  have nm : NameBuf z.regs[3] := by rw [h.name]; exact E.name
  refine (final_dot pc dl cx hv nm h.ino h.dir r10 h.sp (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind fun u d => ?_
  obtain ⟨pcu,r10u,axu,spu,ramu⟩ := d
  rw [h.name] at ramu
  obtain ⟨fr,ok⟩ := Linked.Env.dot_success E h.frame hv
  have un : Frame (Untouched x) z.ram u.ram := by
    rw [ramu]
    exact E.storeIno (E.storeDir (E.storeName (Frame.refl _) _) _) _
  refine exit E pcu r10u axu spu (E.words h.locals.words un) ?_ ?_ ?_
  · rw [ramu]; exact fr
  · rw [ramu]; exact ok
  · rw [ramu]
    refine loc.answer sl hv (read_back _ _ _ (by decide) (by decide)) ?_
    rw [read_past (l := 32) _ _ _ _ 8 E.inoName,read_past (l := 32) _ _ _ _ 8 E.dirName,
      read_back (k := 8) _ _ _ (by decide) (by decide)]
    decide

theorem lastDot (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x204200)
    (r10 : z.regs[10] = 1) (hv : cur.toNat < 256)
    (loc : AtIndex x y i j cur (r+n)) (sl : Slashes y.ram x.regs[2] (r+n) j) :
    Cert (5 + (11 + 11)) z (Result x y s ret i j) := by
  have c := dot_cur pc
  rw [h.flag,ite_eq_right (by decide),ite_eq_right (by decide)] at c
  refine c.bind fun z5 d => ?_
  obtain ⟨pc5,cx5,dl5,keep5,ram5⟩ := d
  have h5 := h.keep keep5 (by decide) ram5
  have cx : z5.regs[1].setWidth 32 = cur := by rw [cx5,h.curReg,zext32_low,zext32_low]
  have r10' : z5.regs[10] = 1 := (keep5 10 (by decide) (by decide)).trans r10
  exact dotOut E h5 pc5 dl5 cx hv r10' loc sl

theorem lastUp (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x20420c)
    (cx : z.regs[1] = BitVec.ofNat 64 (8296*cur.toNat)) (r10 : z.regs[10] = 1)
    (hv : cur.toNat < 256) (loc : AtIndex x y i j (inoParent x.ram cur.toNat) (r+n))
    (sl : Slashes y.ram x.regs[2] (r+n) j) :
    Cert (4 + (11 + 11)) z (Result x y s ret i j) := by
  have c := dot_parent pc cx hv
  rw [h.flag,ite_eq_right (by decide),ite_eq_right (by decide)] at c
  refine c.bind fun z5 d => ?_
  obtain ⟨pc5,cx5,dl5,keep5,ram5⟩ := d
  have h5 := h.keep keep5 (by decide) ram5
  have pa : inoParent z.ram cur.toNat = inoParent x.ram cur.toNat :=
    inodes_parent (E.inodes h.frame) hv
  have cx' : z5.regs[1].setWidth 32 = inoParent x.ram cur.toNat := by rw [cx5,pa,zext32_low]
  have r10' : z5.regs[10] = 1 := (keep5 10 (by decide) (by decide)).trans r10
  exact dotOut E h5 pc5 dl5 cx' (E.parents _ hv) r10' loc sl

end PathWalk
end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessPath (AtIndex kind ScanResult parsedRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {x y z u : View} {s ret c : Addr} {i : Fin 16} {j k r n t : Nat} {cur : BitVec 32}

theorem store (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z)
    (hv : cur.toNat < 256) (part : ProcessPath.Parsed x y i j cur k r n)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2)
    (sl : Slashes y.ram x.regs[2] (r+n) j)
    (sd : ScanDone (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) c
      x.regs[8] x.regs[1] u)
    (bound : (c.setWidth 32).toNat < 256 ∨ c.setWidth 32 = 0xffffffff)
    (link : c.setWidth 32 ≠ 0xffffffff → inoParent u.ram (c.setWidth 32).toNat = cur)
    (scan : ScanResult x y r n cur (c.setWidth 32))
    (result : c.setWidth 32 = 0xffffffff ∨ AtIndex x y i j (c.setWidth 32) (r+n)) :
    Cert (7+11) u (Result x y s ret i j) := by
  obtain ⟨l,_,fr⟩ := h.after E sd.frame
  refine (final_out sd (by decide) (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind fun u2 d => ?_
  obtain ⟨pc2,r10,ax,sp,ram⟩ := d
  obtain ⟨fr',ok⟩ := Linked.Env.name_success E fr hv bound link
  have un : Frame (Untouched x) u.ram u2.ram := by
    rw [ram]
    exact E.storeIno (E.storeDir (Frame.refl _) _) _
  refine exit E pc2 r10 ax sp (E.words l.words un) ?_ ?_ ?_
  · rw [ram]; exact fr'
  · rw [ram]; exact ok
  · rw [ram]; exact part.answer E one two sl h sd.frame _ scan result

theorem missing (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z)
    (hv : cur.toNat < 256) (part : ProcessPath.Parsed x y i j cur k r n)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2)
    (sl : Slashes y.ram x.regs[2] (r+n) j)
    (miss : scanRes (parsedRam x y r n) cur x.regs[9] 255 1 = none)
    (sa : ScanAt (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) none u) :
    Cert (5 + (7+11)) u (Result x y s ret i j) := by
  obtain ⟨ino,dir⟩ := h.outs E
  refine (scan_none sa E.st ino dir).bind fun _ sd => ?_
  exact store E h hv part one two sl sd (.inr (by decide))
    (fun ne => (ne (by decide)).elim) (.inl ⟨by decide,miss⟩) (.inl (by decide))

theorem existing (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z)
    (hv : cur.toNat < 256) (part : ProcessPath.Parsed x y i j cur k r n)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2)
    (sl : Slashes y.ram x.regs[2] (r+n) j)
    (found : AtIndex x y i j (BitVec.ofNat 32 t) (r+n))
    (hit : scanRes (parsedRam x y r n) cur x.regs[9] 255 1 = some t)
    (sa : ScanAt (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) (some t) u) :
    Cert (5 + (7+11)) u (Result x y s ret i j) := by
  obtain ⟨_,hi,lf⟩ := sa
  obtain ⟨ino,dir⟩ := h.outs E
  refine (scan_found lf E.st ino dir).bind fun z2 sd => ?_
  have low := bump_low hi
  have link : inoParent z2.ram ((bump t).setWidth 32).toNat = cur := by
    rw [low,inodes_parent (sd.frame.mono (kept_inodes E.st)) hi]
    exact lf.cand.2.2
  have width : (bump t).setWidth 32 = BitVec.ofNat 32 t := by
    apply BitVec.eq_of_toNat_eq
    rw [low,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact store E h hv part one two sl sd (.inl (by rw [low]; exact hi)) (fun _ => link)
    (.inr (by rw [low]; exact ⟨hi,hit⟩))
    (.inr (by rw [width]; exact found))

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessPath (Answer AtIndex)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x y : View} {s ret : Addr} {i : Fin 16} {j k : Nat} {cur : BitVec 32}

theorem step (E : Env x y s ret i j) (hk : k ≤ j) (hv : cur.toNat < 256)
    (loc : AtIndex x y i j cur k) :
    (∃ c, ∀ z, WalkAt x y s ret cur k z → Cert c z (Result x y s ret i j)) ∨
      ∃ c k' cur', k < k' ∧ k' ≤ j ∧ cur'.toNat < 256 ∧ AtIndex x y i j cur' k' ∧
        ∀ z, WalkAt x y s ret cur k z → Cert c z (WalkAt x y s ret cur' k') := by
  obtain ⟨r,rj,sl⟩ := E.nul.slashes hk
  by_cases e : r = j
  · exact .inl ⟨_,fun z hz => (sep_stage E hz sl rj).bind fun _ a => trailing E hz a e hv loc (e ▸ sl)⟩
  have lt : r < j := by omega
  obtain ⟨n,rnj,comp⟩ := E.nul.component (k := r) (by omega)
  have nz : memLoad y.ram (x.regs[2]+bump r) 8 ≠ 0 := fun h => e ((E.nul.test rj).mp h)
  have pos : 0 < n := comp.nonempty nz sl.stop
  have kn : k < r + n := by have := sl.le; omega
  by_cases long : 60 < n
  · exact .inl ⟨_,fun z hz => (sep_stage E hz sl rj).bind fun _ a => failed (PathFailure.long_case E hz a lt comp long)⟩
  have fit : n ≤ 60 := by omega
  obtain ⟨r2,r2j,sl2⟩ := E.nul.slashes (k := r+n) rnj
  have pre := fun z (hz : WalkAt x y s ret cur k z) =>
    (sep_stage E hz sl rj).bind fun _ a => parse_peek E hz a lt comp fit sl2
  by_cases nd : ¬ curIsDir x.ram cur.toNat
  · have d := nd
    exact .inl ⟨_,fun z hz => (pre z hz).bind fun v ⟨pc,h⟩ => failed (PathFailure.dir_notdir E h pc hv d)⟩
  have d : curIsDir x.ram cur.toNat := Classical.not_not.mp nd
  by_cases nsch : ¬ curSearch x.ram cur.toNat (memLoad x.ram (proc lm i + 0x2bc) 32)
  · have sch := nsch
    exact .inl ⟨_,fun z hz => (pre z hz).bind fun v ⟨pc,h⟩ =>
      (search_stage E h pc hv d).bind fun t ⟨ht,_,hp,r10,ax,_⟩ =>
        failed (PathFailure.exit_error E (hp sch) r10 ax ht.sp ht.locals.words
          (by decide) (by decide) (by decide) ht.frame)⟩
  have sch := Classical.not_not.mp nsch
  have dots := fun z (hz : WalkAt x y s ret cur k z) => (pre z hz).bind fun v ⟨pc,h⟩ =>
    (search_stage E h pc hv d).bind fun t ⟨ht,hp,_,r10,_,cx⟩ => dots_stage E ht (hp sch) r10 cx pos fit
  have parsed : ProcessPath.Parsed x y i j cur k r n := ⟨loc,sl,comp,rnj,pos,fit,E.name,d⟩
  have hpa := E.parents cur.toNat hv
  rcases flag_cases y.ram x.regs[2] r2 with f | f
  · by_cases k1 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 1
    · exact .inr ⟨_,r+n,cur,kn,rnj,hv,parsed.dot k1,fun z hz => (dots z hz).bind fun u ⟨h,pc,_,_⟩ =>
        dot_more (f ▸ h) (pc.trans (congrArg dotTarget k1)) hv⟩
    by_cases k2 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 2
    · exact .inr ⟨_,r+n,inoParent x.ram cur.toNat,kn,rnj,hpa,parsed.up k2,fun z hz =>
        (dots z hz).bind fun u ⟨h,pc,_,cx⟩ =>
          dotdot_more E (f ▸ h) (pc.trans (congrArg dotTarget k2)) cx hv⟩
    cases hs : scanRes (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1 with
    | none =>
      exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          failed (PathFailure.none_more E (f ▸ h) (hs ▸ sa))⟩
    | some jj =>
      have jl : jj < 256 := scanRes_lt 255 1 (by decide) hs
      have jv : (BitVec.ofNat 32 jj).toNat < 256 := by simp; omega
      exact .inr ⟨_,r+n,BitVec.ofNat 32 jj,kn,rnj,jv,parsed.found E k1 k2 hs,fun z hz =>
        (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
          (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
            found_more E (f ▸ h) (hs ▸ sa)⟩
  · have last := ProcessPath.finalSlashes E sl2 r2j f
    by_cases k1 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 1
    · exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        lastDot E (f ▸ h) (pc.trans (congrArg dotTarget k1)) r10 hv (parsed.dot k1) last⟩
    by_cases k2 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 2
    · exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,cx⟩ =>
        lastUp E (f ▸ h) (pc.trans (congrArg dotTarget k2)) cx r10 hv (parsed.up k2) last⟩
    cases hs : scanRes (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1 with
    | none =>
      exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          missing E (f ▸ h) hv parsed k1 k2 last hs (hs ▸ sa)⟩
    | some jj =>
      exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          existing E (f ▸ h) hv parsed k1 k2 last (parsed.found E k1 k2 hs) hs (hs ▸ sa)⟩

theorem walk (E : Env x y s ret i j) : ∀ fuel k cur, j + 1 ≤ k + fuel → k ≤ j →
    cur.toNat < 256 → AtIndex x y i j cur k →
      ∃ N, ∀ z, WalkAt x y s ret cur k z → Cert N z (Result x y s ret i j) := by
  intro fuel
  induction fuel with
  | zero => intro k cur h hk; omega
  | succ fuel ih =>
    intro k cur hf hk hv loc
    rcases step E hk hv loc with ⟨c,hc⟩ | ⟨c,k',cur',lt,kj,hv',loc',hc⟩
    · exact ⟨c,hc⟩
    · obtain ⟨N,hN⟩ := ih k' cur' (by omega) kj hv' loc'
      exact ⟨c + N,fun z hz => (hc z hz).bind fun z' hz' => hN z' hz'⟩

def Complete (x y : View) (s ret : Addr) (i : Fin 16) (z : View) : Prop :=
  Signed.Post x s ret z ∧ (z.regs[0] = 0 → Linked.Success x z.ram ∧
    ∃ j, y.regs[0] = bump j ∧ j < 256 ∧ Answer x y i j z.ram)

theorem resolve (c : Copied x s ret y) (st : Stack s) (buf : Buffer x.regs[2])
    (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61) (out : Outputs x s)
    (low : ret.toNat < 2^30) (caller : x.regs[7] = proc lm i) (cwdOk : (Resolve.cwd x.ram i).toNat < 256)
    (parents : ∀ p, p < 256 → (inoParent x.ram p).toNat < 256) :
    ∃ n, Cert n y (Complete x y s ret i) := by
  rcases c.outcome with bad | ⟨j,ax,nul⟩
  · exact ⟨10,(PathFailure.Copied.error_post c st low bad).weaken fun _ no =>
      ⟨no.1,fun eq => (no.2 eq).elim⟩⟩
  by_cases j0 : j = 0
  · subst j0
    exact ⟨14,(PathFailure.Copied.empty_post c st low buf ax nul).weaken fun _ no =>
      ⟨no.1,fun eq => (no.2 eq).elim⟩⟩
  have E : Env x y s ret i j := ⟨c,st,buf,name,sep,out,low,caller,nul,parents⟩
  have prep := c.prepare st buf name caller ax nul j0
  obtain ⟨N,hN⟩ := walk E (j+1) 0 _ (by omega) (Nat.zero_le _)
    (startAt.bound cwdOk (memLoad y.ram x.regs[2] 8)) ProcessPath.initial
  refine ⟨_,prep.bind (m := N) fun z rd => ?_⟩
  have scratch : Frame (scratchSafe x s) x.ram z.ram :=
    (c.frame.mono fun _ hp => hp.1).trans ((rd.frame st name).mono fun _ hp => ⟨hp.1.1,hp.2⟩)
  refine (hN z ⟨rd.pc,rd.toCursor,rd.locals c st name,rd.path st name buf sep,scratch⟩).weaken ?_
  exact fun _ h => ⟨h.1,fun ok => ⟨(h.2 ok).1,j,ax,nul.small,(h.2 ok).2⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
