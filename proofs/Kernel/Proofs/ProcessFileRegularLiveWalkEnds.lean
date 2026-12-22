import Kernel.Proofs.ProcessFileRegularLiveWalkFacts

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessPath (AtIndex kind ScanResult parsedRam)
open Kernel.Proofs.Direct.ProcessFiles.Regular.Holders (LivePost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {x y z z' u : View} {s ret c : Addr} {i : Fin 16} {j k r n t : Nat} {cur : BitVec 32}

theorem liveFailed {cost : Nat} (h : Cert cost z (PathFailure.Post x s ret)) :
    Cert cost z (fun w => Result x y s ret i j w ∧ LivePost x w i) :=
  h.weaken fun _ no => ⟨⟨no.1,fun eq => (no.2 eq).elim⟩,liveError no.2⟩

theorem liveExit (E : Env x y s ret i j) (pc : z.pc = 0x203f8d) (flag : z.regs[10] = 1)
    (code : z.regs[0] = 0) (sp : z.regs[4] = s+80) (w : Words x s ret z.ram)
    (fr : Frame (outside x s) x.ram z.ram) (ok : Linked.Success x z.ram)
    (value : LiveAnswer x y i j z.ram) :
    Cert 11 z (fun w => Result x y s ret i j w ∧ LivePost x w i) :=
  (exit_back pc flag code sp E.st E.low w).weaken fun w ⟨back,ram⟩ =>
    ⟨⟨⟨back.pc,back.sp,back.bx,back.bp,back.r12,back.r13,back.r14,back.r15,
        by rw [back.ax]; exact fun h => (h rfl).elim,by rw [ram]; exact fr,
        fun _ => by rw [ram]; exact ok.1,by rw [back.ax]; decide⟩,
      fun _ => by rw [ram]; exact ⟨ok,value.1⟩⟩,value.2 w ram⟩

theorem liveTrailing (E : Env x y s ret i j) (hz : WalkAt x y s ret cur k z)
    (a : AtByte x z s cur r j z') (e : r = j) (hv : cur.toNat < 256)
    (atK : AtIndex x y i j cur k) (sl : Slashes y.ram x.regs[2] k j)
    (live : CurrentLive x i cur) :
    Cert (8 + 8) z' (fun w => Result x y s ret i j w ∧ LivePost x w i) := by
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
  have value : LiveAnswer x y i j w.ram := by
    rw [rt.ram,ramu]
    refine live.answer atK sl hv ?_ ?_
    · rw [read_past (l := 8) _ _ _ _ 32 E.nameIno,read_back (k := 32) _ _ _ (by decide) (by decide)]
    · exact read_back _ _ _ (by decide) (by decide)
  refine ⟨⟨⟨rt.pc,rt.sp,rt.bx,rt.bp,rt.r12,rt.r13,rt.r14,rt.r15,
    by rw [rt.ax,axu]; exact fun h => (h rfl).elim,
    by rw [rt.ram,ramu]; exact fr,fun _ => by rw [rt.ram,ramu]; exact ok.1,
    by rw [rt.ax,axu]; decide⟩,fun _ => ⟨?_,value.1⟩⟩,value.2 w rfl⟩
  rw [rt.ram,ramu]
  exact ok

theorem liveDotOut (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x2041da)
    (dl : z.regs[2].setWidth 8 = 0) {v : BitVec 32} (cx : z.regs[1].setWidth 32 = v)
    (hv : v.toNat < 256) (r10 : z.regs[10] = 1)
    (loc : AtIndex x y i j v (r+n)) (sl : Slashes y.ram x.regs[2] (r+n) j)
    (live : CurrentLive x i v) :
    Cert (11 + 11) z (fun w => Result x y s ret i j w ∧ LivePost x w i) := by
  have nm : NameBuf z.regs[3] := by rw [h.name]; exact E.name
  refine (final_dot pc dl cx hv nm h.ino h.dir r10 h.sp (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind fun u d => ?_
  obtain ⟨pcu,r10u,axu,spu,ramu⟩ := d
  rw [h.name] at ramu
  obtain ⟨fr,ok⟩ := Linked.Env.dot_success E h.frame hv
  have un : Frame (Untouched x) z.ram u.ram := by
    rw [ramu]
    exact E.storeIno (E.storeDir (E.storeName (Frame.refl _) _) _) _
  refine liveExit E pcu r10u axu spu (E.words h.locals.words un) ?_ ?_ ?_
  · rw [ramu]; exact fr
  · rw [ramu]; exact ok
  · rw [ramu]
    refine live.answer loc sl hv (read_back _ _ _ (by decide) (by decide)) ?_
    rw [read_past (l := 32) _ _ _ _ 8 E.inoName,read_past (l := 32) _ _ _ _ 8 E.dirName,
      read_back (k := 8) _ _ _ (by decide) (by decide)]
    decide

theorem liveLastDot (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x204200)
    (r10 : z.regs[10] = 1) (hv : cur.toNat < 256)
    (loc : AtIndex x y i j cur (r+n)) (sl : Slashes y.ram x.regs[2] (r+n) j)
    (live : CurrentLive x i cur) :
    Cert (5 + (11 + 11)) z (fun w => Result x y s ret i j w ∧ LivePost x w i) := by
  have c := dot_cur pc
  rw [h.flag,ite_eq_right (by decide),ite_eq_right (by decide)] at c
  refine c.bind fun z5 d => ?_
  obtain ⟨pc5,cx5,dl5,keep5,ram5⟩ := d
  have h5 := h.keep keep5 (by decide) ram5
  have cx : z5.regs[1].setWidth 32 = cur := by rw [cx5,h.curReg,zext32_low,zext32_low]
  have r10' : z5.regs[10] = 1 := (keep5 10 (by decide) (by decide)).trans r10
  exact liveDotOut E h5 pc5 dl5 cx hv r10' loc sl live

theorem liveLastUp (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z) (pc : z.pc = 0x20420c)
    (cx : z.regs[1] = BitVec.ofNat 64 (8296*cur.toNat)) (r10 : z.regs[10] = 1)
    (hv : cur.toNat < 256) (loc : AtIndex x y i j (inoParent x.ram cur.toNat) (r+n))
    (sl : Slashes y.ram x.regs[2] (r+n) j)
    (live : CurrentLive x i (inoParent x.ram cur.toNat)) :
    Cert (4 + (11 + 11)) z (fun w => Result x y s ret i j w ∧ LivePost x w i) := by
  have c := dot_parent pc cx hv
  rw [h.flag,ite_eq_right (by decide),ite_eq_right (by decide)] at c
  refine c.bind fun z5 d => ?_
  obtain ⟨pc5,cx5,dl5,keep5,ram5⟩ := d
  have h5 := h.keep keep5 (by decide) ram5
  have pa : inoParent z.ram cur.toNat = inoParent x.ram cur.toNat :=
    inodes_parent (E.inodes h.frame) hv
  have cx' : z5.regs[1].setWidth 32 = inoParent x.ram cur.toNat := by rw [cx5,pa,zext32_low]
  have r10' : z5.regs[10] = 1 := (keep5 10 (by decide) (by decide)).trans r10
  exact liveDotOut E h5 pc5 dl5 cx' (E.parents _ hv) r10' loc sl live

theorem liveStore (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z)
    (hv : cur.toNat < 256) (part : ProcessPath.Parsed x y i j cur k r n)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2)
    (sl : Slashes y.ram x.regs[2] (r+n) j)
    (sd : ScanDone (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) c
      x.regs[8] x.regs[1] u)
    (bound : (c.setWidth 32).toNat < 256 ∨ c.setWidth 32 = 0xffffffff)
    (link : c.setWidth 32 ≠ 0xffffffff → inoParent u.ram (c.setWidth 32).toNat = cur)
    (scan : ScanResult x y r n cur (c.setWidth 32))
    (result : c.setWidth 32 = 0xffffffff ∨ AtIndex x y i j (c.setWidth 32) (r+n)) :
    Cert (7+11) u (fun w => Result x y s ret i j w ∧ LivePost x w i) := by
  obtain ⟨l,_,fr⟩ := h.after E sd.frame
  refine (final_out sd (by decide) (E.out.dir E.st) (E.out.ino E.st)
    E.ranges.1 E.ranges.2.1 E.ranges.2.2.1 E.ranges.2.2.2).bind fun u2 d => ?_
  obtain ⟨pc2,r10,ax,sp,ram⟩ := d
  obtain ⟨fr',ok⟩ := Linked.Env.name_success E fr hv bound link
  have un : Frame (Untouched x) u.ram u2.ram := by
    rw [ram]
    exact E.storeIno (E.storeDir (Frame.refl _) _) _
  refine liveExit E pc2 r10 ax sp (E.words l.words un) ?_ ?_ ?_
  · rw [ram]; exact fr'
  · rw [ram]; exact ok
  · rw [ram]
    exact ⟨part.answer E one two sl h sd.frame _ scan result,
      fun _ eq => namedLive (out := u.ram) E hv part scan eq⟩

theorem liveMissing (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z)
    (hv : cur.toNat < 256) (part : ProcessPath.Parsed x y i j cur k r n)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2)
    (sl : Slashes y.ram x.regs[2] (r+n) j)
    (miss : scanRes (parsedRam x y r n) cur x.regs[9] 255 1 = none)
    (sa : ScanAt (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) none u) :
    Cert (5 + (7+11)) u (fun w => Result x y s ret i j w ∧ LivePost x w i) := by
  obtain ⟨ino,dir⟩ := h.outs E
  refine (scan_none sa E.st ino dir).bind fun _ sd => ?_
  exact liveStore E h hv part one two sl sd (.inr (by decide))
    (fun ne => (ne (by decide)).elim) (.inl ⟨by decide,miss⟩) (.inl (by decide))

theorem liveExisting (E : Env x y s ret i j) (h : Mid x y s ret cur r n 1 z)
    (hv : cur.toNat < 256) (part : ProcessPath.Parsed x y i j cur k r n)
    (one : kind x y r n ≠ 1) (two : kind x y r n ≠ 2)
    (sl : Slashes y.ram x.regs[2] (r+n) j)
    (found : AtIndex x y i j (BitVec.ofNat 32 t) (r+n))
    (hit : scanRes (parsedRam x y r n) cur x.regs[9] 255 1 = some t)
    (sa : ScanAt (setupRam z s cur) s 1 cur x.regs[9] x.regs[2] (bump (r+n)) (some t) u) :
    Cert (5 + (7+11)) u (fun w => Result x y s ret i j w ∧ LivePost x w i) := by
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
  exact liveStore E h hv part one two sl sd (.inl (by rw [low]; exact hi)) (fun _ => link)
    (.inr (by rw [low]; exact ⟨hi,hit⟩))
    (.inr (by rw [width]; exact found))

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
