import Kernel.Proofs.ProcessFileRegularLiveWalkEnds

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessPath (AtIndex)
open Kernel.Proofs.Direct.ProcessFiles.Regular.Holders (LivePost Parents)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {x y : View} {s ret : Addr} {i : Fin 16} {j k : Nat} {cur : BitVec 32}

theorem liveStep (E : Env x y s ret i j) (hk : k ≤ j) (hv : cur.toNat < 256)
    (loc : AtIndex x y i j cur k) :
    (∃ c, CurrentLive x i cur → ∀ z, WalkAt x y s ret cur k z →
      Cert c z (fun w => Result x y s ret i j w ∧ LivePost x w i)) ∨
      ∃ c k' cur', k < k' ∧ k' ≤ j ∧ cur'.toNat < 256 ∧ AtIndex x y i j cur' k' ∧
        (∀ {m : Ram}, MetaAgree m x.ram → Parents m →
          inoId m cur.toNat ≠ 0 → inoId m cur'.toNat ≠ 0) ∧
        ∀ z, WalkAt x y s ret cur k z → Cert c z (WalkAt x y s ret cur' k') := by
  obtain ⟨r,rj,sl⟩ := E.nul.slashes hk
  by_cases e : r = j
  · exact .inl ⟨_,fun live z hz => (sep_stage E hz sl rj).bind fun _ a =>
      liveTrailing E hz a e hv loc (e ▸ sl) live⟩
  have lt : r < j := by omega
  obtain ⟨n,rnj,comp⟩ := E.nul.component (k := r) (by omega)
  have nz : memLoad y.ram (x.regs[2]+bump r) 8 ≠ 0 := fun h => e ((E.nul.test rj).mp h)
  have pos : 0 < n := comp.nonempty nz sl.stop
  have kn : k < r + n := by have := sl.le; omega
  by_cases long : 60 < n
  · exact .inl ⟨_,fun _ z hz => (sep_stage E hz sl rj).bind fun _ a =>
      liveFailed (PathFailure.long_case E hz a lt comp long)⟩
  have fit : n ≤ 60 := by omega
  obtain ⟨r2,r2j,sl2⟩ := E.nul.slashes (k := r+n) rnj
  have pre := fun z (hz : WalkAt x y s ret cur k z) =>
    (sep_stage E hz sl rj).bind fun _ a => parse_peek E hz a lt comp fit sl2
  by_cases nd : ¬ curIsDir x.ram cur.toNat
  · have d := nd
    exact .inl ⟨_,fun _ z hz => (pre z hz).bind fun v ⟨pc,h⟩ =>
      liveFailed (PathFailure.dir_notdir E h pc hv d)⟩
  have d : curIsDir x.ram cur.toNat := Classical.not_not.mp nd
  by_cases nsch : ¬ curSearch x.ram cur.toNat (memLoad x.ram (proc lm i + 0x2bc) 32)
  · have sch := nsch
    exact .inl ⟨_,fun _ z hz => (pre z hz).bind fun v ⟨pc,h⟩ =>
      (search_stage E h pc hv d).bind fun t ⟨ht,_,hp,r10,ax,_⟩ =>
        liveFailed (PathFailure.exit_error E (hp sch) r10 ax ht.sp ht.locals.words
          (by decide) (by decide) (by decide) ht.frame)⟩
  have sch := Classical.not_not.mp nsch
  have dots := fun z (hz : WalkAt x y s ret cur k z) => (pre z hz).bind fun v ⟨pc,h⟩ =>
    (search_stage E h pc hv d).bind fun t ⟨ht,hp,_,r10,_,cx⟩ => dots_stage E ht (hp sch) r10 cx pos fit
  have parsed : ProcessPath.Parsed x y i j cur k r n := ⟨loc,sl,comp,rnj,pos,fit,E.name,d⟩
  have hpa := E.parents cur.toNat hv
  rcases flag_cases y.ram x.regs[2] r2 with f | f
  · by_cases k1 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 1
    · exact .inr ⟨_,r+n,cur,kn,rnj,hv,parsed.dot k1,fun {_} _ _ id => id,
        fun z hz => (dots z hz).bind fun u ⟨h,pc,_,_⟩ =>
          dot_more (f ▸ h) (pc.trans (congrArg dotTarget k1)) hv⟩
    by_cases k2 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 2
    · exact .inr ⟨_,r+n,inoParent x.ram cur.toNat,kn,rnj,hpa,parsed.up k2,
        fun {_} agree parents _ => liveUp hv d agree parents,
        fun z hz => (dots z hz).bind fun u ⟨h,pc,_,cx⟩ =>
          dotdot_more E (f ▸ h) (pc.trans (congrArg dotTarget k2)) cx hv⟩
    cases hs : scanRes (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1 with
    | none =>
      exact .inl ⟨_,fun _ z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          liveFailed (PathFailure.none_more E (f ▸ h) (hs ▸ sa))⟩
    | some jj =>
      have jl : jj < 256 := scanRes_lt 255 1 (by decide) hs
      have ix : (BitVec.ofNat 32 jj).toNat = jj := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      have jv : (BitVec.ofNat 32 jj).toNat < 256 := by rw [ix]; exact jl
      exact .inr ⟨_,r+n,BitVec.ofNat 32 jj,kn,rnj,jv,parsed.found E k1 k2 hs,
        fun {_} agree _ _ => by rw [ix]; exact liveHit E parsed hs agree,
        fun z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
          (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
            found_more E (f ▸ h) (hs ▸ sa)⟩
  · have last := ProcessPath.finalSlashes E sl2 r2j f
    by_cases k1 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 1
    · exact .inl ⟨_,fun live z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        liveLastDot E (f ▸ h) (pc.trans (congrArg dotTarget k1)) r10 hv (parsed.dot k1) last live⟩
    by_cases k2 : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 2
    · exact .inl ⟨_,fun live z hz => (dots z hz).bind fun u ⟨h,pc,r10,cx⟩ =>
        liveLastUp E (f ▸ h) (pc.trans (congrArg dotTarget k2)) cx r10 hv (parsed.up k2) last
          (live.next fun {_} agree parents _ => liveUp hv d agree parents)⟩
    cases hs : scanRes (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1 with
    | none =>
      exact .inl ⟨_,fun _ z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          liveMissing E (f ▸ h) hv parsed k1 k2 last hs (hs ▸ sa)⟩
    | some jj =>
      exact .inl ⟨_,fun _ z hz => (dots z hz).bind fun u ⟨h,pc,r10,_⟩ =>
        (scan_go E (f ▸ h) (pc.trans (dotTarget_other k1 k2)) r10 fit).bind fun w sa =>
          liveExisting E (f ▸ h) hv parsed k1 k2 last (parsed.found E k1 k2 hs) hs (hs ▸ sa)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.PathWalk
