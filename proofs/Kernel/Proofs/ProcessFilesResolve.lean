import Kernel.Proofs.FamilyPathsResolveCallerSlot

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Signed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

structure Post (x : View) (s ret : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+192
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  bad : z.regs[0] ≠ 0 → z.regs[0].msb = true
  frame : Frame (outside x s) x.ram z.ram
  success : z.regs[0] = 0 → Success x z.ram
  noExists : z.regs[0] ≠ 0xffffffffffffffef

variable {x y z z' u : View} {s ret v : Addr} {i : Fin 16} {j k r n : Nat} {cur : BitVec 32}
  {F : BitVec 8}

theorem Post.original (h : Post x s ret z) : Resolve.Post x s ret z := by
  refine ⟨h.pc,h.sp,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,?_,h.frame,h.success⟩
  intro eq
  exact absurd (h.bad (by rw [eq]; decide)) (by rw [eq]; decide)

theorem Back.error (back : Back x s ret v z) (nz : v ≠ 0) (nb : v.msb = true) (ne : v ≠ 0xffffffffffffffef)
    (fr : Frame (scratchSafe x s) x.ram z.ram) : Post x s ret z := by
  refine ⟨back.pc,back.sp,back.bx,back.bp,back.r12,back.r13,back.r14,back.r15,
    ?_,fr.mono fun _ hp => hp.1,?_,by rw [back.ax]; exact ne⟩
  · rw [back.ax]; exact fun _ => nb
  · rw [back.ax]; exact fun eq => (nz eq).elim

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

theorem exit_ok (E : Env x y s ret i j) (pc : z.pc = 0x203f8d) (flag : z.regs[10] = 1)
    (code : z.regs[0] = 0) (sp : z.regs[4] = s+80) (w : Words x s ret z.ram)
    (fr : Frame (outside x s) x.ram z.ram) (ok : Success x z.ram) :
    Cert 11 z (Post x s ret) :=
  (exit_back pc flag code sp E.st E.low w).weaken fun _ ⟨back,ram⟩ =>
    ⟨back.pc,back.sp,back.bx,back.bp,back.r12,back.r13,back.r14,back.r15,
      by rw [back.ax]; exact fun h => (h rfl).elim,by rw [ram]; exact fr,fun _ => by rw [ram]; exact ok,by rw [back.ax]; decide⟩

leaf_replay Kernel.Proofs.Direct.SlotModel.FsRun.Resolve keeping Kernel.Proofs.Registry.PC.Journal.kept for
  dot_final dot_last dotdot_last none_last found_last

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

theorem end_case (E : Env x y s ret i j) (hz : WalkAt x y s ret cur k z)
    (a : AtByte x z s cur r j z') (e : r = j) (hv : cur.toNat < 256) :
    Cert (8 + 8) z' (Post x s ret) := by
  have pc : z'.pc = 0x20421b := by rw [a.pc,ite_eq_left e]
  have nm : NameBuf z'.regs[3] := by rw [a.name]; exact E.name
  refine (path_end pc a.curReg hv nm a.ino a.dir (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind
    fun u d => ?_
  obtain ⟨pcu,axu,spu,ramu⟩ := d
  rw [a.name,a.ram] at ramu
  obtain ⟨fr,ok⟩ := E.end_success hz.frame hv
  have un : Frame (Untouched x) z.ram u.ram := by
    rw [ramu]
    exact E.storeName (E.storeIno (E.storeDir (Frame.refl _) _) _) _
  refine (restore pcu (spu.trans a.sp) E.st E.low (E.words hz.locals.words un)).weaken
    fun w rt => ?_
  refine ⟨rt.pc,rt.sp,rt.bx,rt.bp,rt.r12,rt.r13,rt.r14,rt.r15,by rw [rt.ax,axu]; exact fun h => (h rfl).elim,
    by rw [rt.ram,ramu]; exact fr,fun _ => by rw [rt.ram,ramu]; exact ok,by rw [rt.ax,axu]; decide⟩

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

theorem dir_notdir {v : View} (E : Env x y s ret i j) (h : Mid x y s ret cur r n F v) (pc : v.pc = 0x20407b)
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

theorem step (E : Env x y s ret i j) (hk : k ≤ j) (hv : cur.toNat < 256) :
    (∃ c, ∀ z, WalkAt x y s ret cur k z → Cert c z (Post x s ret)) ∨
      ∃ c k' cur', k < k' ∧ k' ≤ j ∧ cur'.toNat < 256 ∧
        ∀ z, WalkAt x y s ret cur k z → Cert c z (WalkAt x y s ret cur' k') := by
  obtain ⟨r,rj,sl⟩ := E.nul.slashes hk
  by_cases e : r = j
  · exact .inl ⟨_,fun z hz => (sep_stage E hz sl rj).bind fun _ a => end_case E hz a e hv⟩
  have lt : r < j := by omega
  obtain ⟨n,rnj,comp⟩ := E.nul.component (k := r) (by omega)
  have nz : memLoad y.ram (x.regs[2]+bump r) 8 ≠ 0 := fun h => e ((E.nul.test rj).mp h)
  have pos : 0 < n := comp.nonempty nz sl.stop
  have kn : k < r + n := by have := sl.le; omega
  by_cases long : 60 < n
  · exact .inl ⟨_,fun z hz => (sep_stage E hz sl rj).bind fun _ a => long_case E hz a lt comp long⟩
  have fit : n ≤ 60 := by omega
  obtain ⟨r2,_,sl2⟩ := E.nul.slashes (k := r+n) rnj
  have pre := fun z (hz : WalkAt x y s ret cur k z) =>
    (sep_stage E hz sl rj).bind fun _ a => parse_peek E hz a lt comp fit sl2
  by_cases nd : ¬ curIsDir x.ram cur.toNat
  · have d := nd
    exact .inl ⟨_,fun z hz => (pre z hz).bind fun v ⟨pc,h⟩ => dir_notdir E h pc hv d⟩
  have d : curIsDir x.ram cur.toNat := Classical.not_not.mp nd
  by_cases nsch : ¬ curSearch x.ram cur.toNat (memLoad x.ram (proc lm i + 0x2bc) 32)
  · have sch := nsch
    exact .inl ⟨_,fun z hz => (pre z hz).bind fun v ⟨pc,h⟩ =>
      (search_stage E h pc hv d).bind fun t ⟨ht,_,hp,r10,ax,_⟩ =>
        exit_error E (hp sch) r10 ax ht.sp ht.locals.words (by decide) (by decide) (by decide) ht.frame⟩
  have sch := Classical.not_not.mp nsch
  have dots := fun z (hz : WalkAt x y s ret cur k z) => (pre z hz).bind fun v ⟨pc,h⟩ =>
    (search_stage E h pc hv d).bind fun t ⟨ht,hp,_,r10,_,cx⟩ => dots_stage E ht (hp sch) r10 cx pos fit
  have hpa := E.parents cur.toNat hv
  rcases flag_cases y.ram x.regs[2] r2 with f | f
  · by_cases k1 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 1
    · exact .inr ⟨_,r+n,cur,kn,rnj,hv,fun z hz => (dots z hz).bind fun u ⟨h,pc,_,_⟩ =>
        dot_more (f ▸ h) (pc.trans (congrArg dotTarget k1)) hv⟩
    by_cases k2 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 2
    · exact .inr ⟨_,r+n,inoParent x.ram cur.toNat,kn,rnj,hpa,fun z hz =>
        (dots z hz).bind fun u ⟨h,pc,_,cx⟩ =>
          dotdot_more E (f ▸ h) (pc.trans (congrArg dotTarget k2)) cx hv⟩
    cases hs : scanRes (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1 with
    | none =>
      exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          none_more E (f ▸ h) (hs ▸ sa)⟩
    | some jj =>
      have jl : jj < 256 := scanRes_lt 255 1 (by decide) hs
      have jv : (BitVec.ofNat 32 jj).toNat < 256 := by simp; omega
      exact .inr ⟨_,r+n,BitVec.ofNat 32 jj,kn,rnj,jv,fun z hz =>
        (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
          (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
            found_more E (f ▸ h) (hs ▸ sa)⟩
  · by_cases k1 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 1
    · exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        dot_last E (f ▸ h) (pc.trans (congrArg dotTarget k1)) r10 hv⟩
    by_cases k2 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 2
    · exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,cx⟩ =>
        dotdot_last E (f ▸ h) (pc.trans (congrArg dotTarget k2)) cx r10 hv⟩
    cases hs : scanRes (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1 with
    | none =>
      exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          none_last E (f ▸ h) hv (hs ▸ sa)⟩
    | some jj =>
      exact .inl ⟨_,fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          found_last E (f ▸ h) hv (hs ▸ sa)⟩

leaf_replay Kernel.Proofs.Direct.SlotModel.FsRun.Resolve keeping Kernel.Proofs.Registry.PC.Journal.kept for
  walk Copied.resolve

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Signed
