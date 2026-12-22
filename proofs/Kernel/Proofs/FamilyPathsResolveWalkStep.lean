import Kernel.Proofs.FamilyPathsResolveWalkTail

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z z' v t : View} {s ret : Addr} {i : Fin 16} {j k r n r2 c : Nat} {cur : BitVec 32}
  {F : BitVec 8} {m m' : Ram}

theorem inodes_mode (fr : Frame Inodes m m') (hi : c < 256) : inoMode m' c = inoMode m c := by
  have bd := inodeAddr_bounds hi
  have e : (inodeAddr c + 16).toNat = (inodeAddr c).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  exact inodes_load fr (by omega) (by omega)

theorem inodes_uid (fr : Frame Inodes m m') (hi : c < 256) : inoUid m' c = inoUid m c := by
  have bd := inodeAddr_bounds hi
  have e : (inodeAddr c + 20).toNat = (inodeAddr c).toNat + 20 :=
    fieldAddr_toNat hi (c := 20) (by decide)
  exact inodes_load fr (by omega) (by omega)

theorem flag_cases (m : Ram) (a : Addr) (r : Nat) : finalFlag m a r = 0 ∨ finalFlag m a r = 1 := by
  unfold finalFlag
  by_cases h : memLoad m (a+bump r) 8 = 0
  · right; rw [ite_eq_left h]
  · left; rw [ite_eq_right h]

theorem dotTarget_other {K : Nat} (h1 : K ≠ 1) (h2 : K ≠ 2) : dotTarget K = 0x2040f5 := by
  match K, h1, h2 with
  | 0, _, _ => rfl
  | 1, h, _ => exact absurd rfl h
  | 2, _, h => exact absurd rfl h
  | _+3, _, _ => rfl

theorem scanRes_lt {m0 : Ram} {a : Addr} {jj : Nat} :
    ∀ fuel i, i < 256 → scanRes m0 cur a fuel i = some jj → jj < 256 := by
  intro fuel
  induction fuel with
  | zero => intro i _ h; cases h
  | succ fuel ih =>
    intro i hi h
    rw [scanRes] at h
    by_cases mt : Matched m0 cur a i
    · rw [ite_eq_left mt] at h
      cases h
      exact hi
    · rw [ite_eq_right mt] at h
      by_cases last : i+1 = 256
      · rw [ite_eq_left last] at h; cases h
      · rw [ite_eq_right last] at h
        exact ih (i+1) (by omega) h

theorem dots_same (E : Env x y s ret i j) (h : Mid x y s ret cur r n F z) (pos : 0 < n)
    (fit : n ≤ 60) :
    dotsCost z.ram x.regs[9] = dotsCost (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] ∧
      dotKind z.ram x.regs[9] = dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] := by
  have agree (t : Nat) (ht : t ≤ n) : memLoad z.ram (x.regs[9]+bump t) 8 =
      memLoad (terminate y.ram x.regs[2] x.regs[9] r n) (x.regs[9]+bump t) 8 := by
    rcases Nat.lt_or_ge t n with lt | ge
    · rw [h.bytes t lt,terminate_byte _ _ _ E.name fit lt]
    · have tn : t = n := by omega
      subst tn
      rw [h.nul,terminate_zero]
  have b0 : memLoad z.ram x.regs[9] 8 =
      memLoad (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] 8 := by
    have := agree 0 (by omega)
    simpa [bump] using this
  have b1 : memLoad z.ram (x.regs[9]+1) 8 =
      memLoad (terminate y.ram x.regs[2] x.regs[9] r n) (x.regs[9]+1) 8 := agree 1 (by omega)
  by_cases two : 2 ≤ n
  · have b2 : memLoad z.ram (x.regs[9]+2) 8 =
        memLoad (terminate y.ram x.regs[2] x.regs[9] r n) (x.regs[9]+2) 8 := agree 2 two
    unfold dotsCost dotKind
    rw [b0,b1,b2]
    exact ⟨rfl,rfl⟩
  · have n1 : n = 1 := by omega
    have z1 : memLoad (terminate y.ram x.regs[2] x.regs[9] r n) (x.regs[9]+1) 8 = 0 := by
      subst n1; exact terminate_zero _ _ _ _ _
    unfold dotsCost dotKind
    rw [b0,b1]
    constructor <;> rw [z1] <;> simp

theorem sep_stage (E : Env x y s ret i j) (hz : WalkAt x y s ret cur k z)
    (sl : Slashes y.ram x.regs[2] k r) (rj : r ≤ j) :
    Cert (4 + ((5*(r-k)+2) + 5)) z (AtByte x z s cur r j) :=
  separators hz.pc hz.cursor E.buf (E.nul.frame E.buf hz.path) (sl.frame E.buf hz.path) rj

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
  refine ⟨rt.pc,rt.sp,rt.bx,rt.bp,rt.r12,rt.r13,rt.r14,rt.r15,by rw [rt.ax,axu]; decide,
    by rw [rt.ram,ramu]; exact fr,fun _ => by rw [rt.ram,ramu]; exact ok⟩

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
  exact d.1.error (by decide) (by decide) d.2

theorem parse_peek (E : Env x y s ret i j) (hz : WalkAt x y s ret cur k z)
    (a : AtByte x z s cur r j z') (lt : r < j) (comp : Component y.ram x.regs[2] r n)
    (fit : n ≤ 60) (sl2 : Slashes y.ram x.regs[2] (r+n) r2) :
    Cert (parseCost y.ram x.regs[2] r n + (5+((5*(r2-(r+n))+2)+6))) z'
      (fun v => v.pc = 0x20407b ∧ Mid x y s ret cur r n (finalFlag y.ram x.regs[2] r2) v) := by
  have ne : r ≠ j := by omega
  have lo := E.st.lo
  have nb := E.name.2
  have pc : z'.pc = 0x203fe2 := by rw [a.pc,ite_eq_right ne]
  have pz : Frame (Window x.regs[2].toNat 256) y.ram z'.ram := by rw [a.ram]; exact hz.path
  have cost : parseCost z'.ram x.regs[2] r n = parseCost y.ram x.regs[2] r n := by
    unfold parseCost
    rw [path_load E.buf pz comp.small]
  have p := parse pc a.toCursor E.buf E.name E.sep (comp.frame E.buf pz) fit
  rw [cost] at p
  refine p.bind fun w hw => ?_
  have nf : Frame (fun p => ¬ Window x.regs[9].toNat 61 p) z.ram w.ram := by
    rw [← a.ram]; exact hw.frame E.name fit
  have pw : Frame (Window x.regs[2].toNat 256) y.ram w.ram := pz.trans (hw.path E.name E.sep fit)
  have buf : Buffer w.regs[12] := by rw [hw.buf]; exact E.buf
  have run : Slashes w.ram w.regs[12] (r+n) r2 := by rw [hw.buf]; exact sl2.frame E.buf pw
  refine (peek hw.pc hw.pos buf run).weaken fun v pk => ⟨pk.pc,?_⟩
  have g (q : Nat) (hq : q < 32) (mem : q ∈ [3,4,5,8,12,13,14,15]) : v.regs[q] = w.regs[q] :=
    pk.rest q hq (by simp at mem ⊢; omega)
  have nbytes := hw.nameBytes E.name fit
  refine ⟨(g 3 (by decide) (by decide)).trans hw.name,(g 4 (by decide) (by decide)).trans hw.sp,
    (g 5 (by decide) (by decide)).trans hw.bp,(g 8 (by decide) (by decide)).trans hw.curReg,?_,
    (g 12 (by decide) (by decide)).trans hw.buf,(g 13 (by decide) (by decide)).trans hw.pos,
    (g 14 (by decide) (by decide)).trans hw.ino,(g 15 (by decide) (by decide)).trans hw.dir,
    ?_,?_,?_,?_,?_⟩
  · rw [pk.flag,hw.buf]
    unfold finalFlag
    rw [path_load E.buf pw sl2.small]
  · rw [pk.ram]
    exact hz.locals.frame E.st (nf.mono fun p hp => by
      unfold Window; unfold savedArea Window at hp; omega)
  · rw [pk.ram]; exact pw
  · rw [pk.ram]; exact hz.frame.trans (nf.mono fun p hp => hp.2)
  · intro t ht
    rw [pk.ram,nbytes.2 t ht,path_load E.buf pz (by have := comp.small; omega)]
  · rw [pk.ram]; exact nbytes.1

theorem dir_notdir (E : Env x y s ret i j) (h : Mid x y s ret cur r n F v) (pc : v.pc = 0x20407b)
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
    (by decide) (by decide) (dl.ram ▸ h.frame : Frame (scratchSafe x s) x.ram y1.ram)

theorem search_stage (E : Env x y s ret i j) (h : Mid x y s ret cur r n F v) (pc : v.pc = 0x20407b)
    (hv : cur.toNat < 256) (d : curIsDir x.ram cur.toNat) :
    Cert (8 + 10) v (fun t => Mid x y s ret cur r n F t ∧
      (curSearch x.ram cur.toNat (memLoad x.ram (proc lm i + 0x2bc) 32) → t.pc = 0x2040d5) ∧
      (¬ curSearch x.ram cur.toNat (memLoad x.ram (proc lm i + 0x2bc) 32) → t.pc = 0x203f8d) ∧
      t.regs[10] = 1 ∧ t.regs[0] = errAccess ∧ t.regs[1] = BitVec.ofNat 64 (8296*cur.toNat)) := by
  have e : BitVec.ofNat 32 cur.toNat = cur := by simp
  have cr : v.regs[8] = (BitVec.ofNat 32 cur.toNat).setWidth 64 := by rw [e]; exact h.curReg
  have mv := inodes_mode (E.inodes h.frame) hv
  have uv := inodes_uid (E.inodes h.frame) hv
  refine (dir_load hv pc cr).bind fun y1 dl => ?_
  have d' : curIsDir v.ram cur.toNat := by unfold curIsDir at d ⊢; rw [mv]; exact d
  have bp : y1.regs[5] = s+176 := (dl.keep 5 (by decide) (by decide)).trans h.bp
  have pw : memLoad y1.ram (s+96) 64 = proc lm i := by
    rw [dl.ram,h.locals.procPtr,E.caller]
  refine (search_test hv E.st dl d' bp pw).weaken fun t sr => ?_
  have same : curSearch v.ram cur.toNat (memLoad v.ram (proc lm i + 0x2bc) 32) ↔
      curSearch x.ram cur.toNat (memLoad x.ram (proc lm i + 0x2bc) 32) := by
    unfold curSearch searchBits
    rw [mv,uv,E.uid h.frame]
  refine ⟨h.keep sr.keep (by decide) sr.ram,fun hs => ?_,fun hs => ?_,sr.r10,sr.ax,sr.cx⟩
  · rw [sr.pc,ite_eq_left (same.mpr hs)]
  · rw [sr.pc,ite_eq_right (fun e => hs (same.mp e))]

theorem dots_stage (E : Env x y s ret i j) (h : Mid x y s ret cur r n F t) (pc : t.pc = 0x2040d5)
    (r10 : t.regs[10] = 1) (cx : t.regs[1] = BitVec.ofNat 64 (8296*cur.toNat)) (pos : 0 < n)
    (fit : n ≤ 60) :
    Cert (dotsCost (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9]) t (fun u =>
      Mid x y s ret cur r n F u ∧
      u.pc = dotTarget (dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9]) ∧
      u.regs[10] = 1 ∧ u.regs[1] = BitVec.ofNat 64 (8296*cur.toNat)) := by
  have nm : NameBuf t.regs[3] := by rw [h.name]; exact E.name
  have ds := dots_same E h pos fit
  have c := dots_cost pc nm
  rw [h.name,ds.1] at c
  refine c.weaken fun u dd => ⟨h.keep dd.keep (by decide) dd.ram,?_,?_,?_⟩
  · rw [dd.pc,h.name,ds.2]
  · rw [dd.keep 10 (by decide) (by decide)]; exact r10
  · rw [dd.keep 1 (by decide) (by decide)]; exact cx

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
