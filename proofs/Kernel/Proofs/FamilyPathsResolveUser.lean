import Kernel.Proofs.FamilyPathsResolveWalkStep

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {s ret : Addr} {i : Fin 16} {j k : Nat} {cur : BitVec 32}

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
        exit_error E (hp sch) r10 ax ht.sp ht.locals.words (by decide) (by decide) ht.frame⟩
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

theorem walk (E : Env x y s ret i j) : ∀ fuel k cur, j + 1 ≤ k + fuel → k ≤ j →
    cur.toNat < 256 → ∃ N, ∀ z, WalkAt x y s ret cur k z → Cert N z (Post x s ret) := by
  intro fuel
  induction fuel with
  | zero => intro k cur h hk; omega
  | succ fuel ih =>
    intro k cur hf hk hv
    rcases step E hk hv with ⟨c,hc⟩ | ⟨c,k',cur',lt,kj,hv',hc⟩
    · exact ⟨c,hc⟩
    · obtain ⟨N,hN⟩ := ih k' cur' (by omega) kj hv'
      exact ⟨c + N,fun z hz => (hc z hz).bind fun z' hz' => hN z' hz'⟩

theorem Copied.resolve (c : Copied x s ret y) (st : Stack s) (buf : Buffer x.regs[2])
    (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61) (out : Outputs x s)
    (low : ret.toNat < 2^30) (caller : x.regs[7] = proc lm i) (cwdOk : (Resolve.cwd x.ram i).toNat < 256)
    (parents : ∀ c, c < 256 → (inoParent x.ram c).toNat < 256) :
    ∃ n, Cert n y (Post x s ret) := by
  rcases c.outcome with bad | ⟨j,ax,nul⟩
  · exact ⟨10,c.error_post st low bad⟩
  by_cases j0 : j = 0
  · subst j0
    exact ⟨14,c.empty_post st low buf ax nul⟩
  have E : Env x y s ret i j := ⟨c,st,buf,name,sep,out,low,caller,nul,parents⟩
  have prep := c.prepare st buf name caller ax nul j0
  obtain ⟨N,hN⟩ := walk E (j+1) 0 _ (by omega) (Nat.zero_le _)
    (startAt.bound cwdOk (memLoad y.ram x.regs[2] 8))
  refine ⟨_,prep.bind fun z rd => hN z ⟨rd.pc,rd.toCursor,rd.locals c st name,rd.path st name buf sep,?_⟩⟩
  exact (c.frame.mono fun p hp => hp.1).trans ((rd.frame st name).mono fun p hp => ⟨hp.1.1,hp.2⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
