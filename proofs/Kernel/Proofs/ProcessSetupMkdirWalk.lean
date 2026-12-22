import Kernel.Proofs.ProcessSetupMkdirScan

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessSetup Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {x y : View} {s ret : Addr} {k r n next cost : Nat} {cur : BitVec 32}
  {m : Ram} {a : Addr} {f : BitVec 8} {Q : View → Prop}

structure Searchable (m : Ram) (cur : BitVec 32) : Prop where
  valid : cur.toNat < 256
  dir : curIsDir m cur.toNat
  search : curSearch m cur.toNat (memLoad m (proc lm 1 + 0x2bc) 32)

theorem named (E : Env x y s ret 1 9) (ok : Searchable x.ram cur)
    (sl : Slashes y.ram x.regs[2] k r) (lt : r < 9)
    (comp : Component y.ram x.regs[2] r n) (pos : 0 < n) (fit : n ≤ 60)
    (sl2 : Slashes y.ram x.regs[2] (r+n) next)
    (flag : finalFlag y.ram x.regs[2] next = f)
    (other : memLoad y.ram (x.regs[2]+bump r) 8 ≠ 0x2e)
    (finish : ∀ {z u}, Mid x y s ret cur r n f z →
      ScanAt (setupRam z s cur) s f cur x.regs[9] x.regs[2] (bump (r+n))
        (scanRes (terminate y.ram x.regs[2] x.regs[9] r n) cur x.regs[9] 255 1) u →
      Cert cost u Q) :
    ∃ l, ∀ z, WalkAt x y s ret cur k z → Cert l z Q := by
  have kind : dotKind (terminate y.ram x.regs[2] x.regs[9] r n) x.regs[9] = 0 := by
    have first := terminate_byte y.ram x.regs[2] r E.name fit pos
    rw [show x.regs[9] + bump 0 = x.regs[9] from BitVec.add_zero _,Nat.add_zero] at first
    unfold dotKind
    rw [first,ite_eq_left other]
  have pre := fun z (hz : WalkAt x y s ret cur k z) =>
    (sep_stage E hz sl (Nat.le_of_lt lt)).bind fun _ b => parse_peek E hz b lt comp fit sl2
  have dots := fun z (hz : WalkAt x y s ret cur k z) => (pre z hz).bind fun _ ⟨pc,h⟩ =>
    (search_stage E h pc ok.valid ok.dir).bind fun _ ⟨ht,hp,_,r10,_,cx⟩ =>
      dots_stage E ht (hp ok.search) r10 cx pos fit
  exact ⟨_,fun z hz => (dots z hz).bind fun _ ⟨h,pc,r10,_⟩ =>
    (scan_go E (flag ▸ h) (pc.trans (congrArg dotTarget kind)) r10 fit).bind fun _ sa =>
      finish (flag ▸ h) sa⟩

theorem firstSlash (bs : BinBytes m a) : Slashes m a 0 1 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro l lo hi
    obtain rfl : l = 0 := by omega
    exact bs 0 (by decide)
  · rw [bs 1 (by decide)]
    decide

theorem middleSlash (bs : BinBytes m a) : Slashes m a 5 6 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro l lo hi
    obtain rfl : l = 5 := by omega
    exact bs 5 (by decide)
  · rw [bs 6 (by decide)]
    decide

theorem workPart (bs : BinBytes m a) : Component m a 1 4 := by
  refine ⟨by decide,?_,.inr (bs 5 (by decide))⟩
  intro t ht
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · rw [bs (1+0) (by decide)]; unfold letter; decide
  · rw [bs (1+1) (by decide)]; unfold letter; decide
  · rw [bs (1+2) (by decide)]; unfold letter; decide
  · rw [bs (1+3) (by decide)]; unfold letter; decide

theorem binPart (bs : BinBytes m a) : Component m a 6 3 := by
  refine ⟨by decide,?_,.inl (bs 9 (by decide))⟩
  intro t ht
  have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · rw [bs (6+0) (by decide)]; unfold letter; decide
  · rw [bs (6+1) (by decide)]; unfold letter; decide
  · rw [bs (6+2) (by decide)]; unfold letter; decide

theorem workStep (E : Env x y s ret 1 9) (root : Root x.ram)
    (ok : Searchable x.ram 0) (bs : BinBytes y.ram x.regs[2]) :
    ∃ l, ∀ z, WalkAt x y s ret 0 0 z → Cert l z (WalkAt x y s ret 3 5) := by
  have flag : finalFlag y.ram x.regs[2] 6 = 0 := by
    unfold finalFlag
    rw [bs 6 (by decide)]
    decide
  refine named (cost := 5+(8+3)) E ok (firstSlash bs) (by decide) (workPart bs)
    (by decide) (by decide) (middleSlash bs) flag (by rw [bs 1 (by decide)]; decide) ?_
  intro z u h sa
  rw [workLookup E root bs] at sa
  exact found_more E h sa

theorem binStep (E : Env x y s ret 1 9) (ok : Searchable x.ram 3)
    (bs : BinBytes y.ram x.regs[2]) :
    ∃ l, ∀ z, WalkAt x y s ret 3 5 z → Cert l z (Parent x s ret 3) := by
  have flag : finalFlag y.ram x.regs[2] 9 = 1 := by
    unfold finalFlag
    rw [bs 9 (by decide)]
    decide
  have stop : Slashes y.ram x.regs[2] 9 9 :=
    ⟨by decide,by decide,by intros; omega,by rw [bs 9 (by decide)]; decide⟩
  exact named (cost := 5+(7+11)) E ok (middleSlash bs) (by decide) (binPart bs)
    (by decide) (by decide) stop flag (by rw [bs 6 (by decide)]; decide)
    (fun h sa => last E h ok.valid sa)

theorem resolve (copy : BinCopied x s ret y) (st : Stack s) (buf : Buffer x.regs[2])
    (name : NameBuf x.regs[9]) (sep : Separate x.regs[2] 256 x.regs[9] 61) (out : Outputs x s)
    (low : ret.toNat < 2^30) (caller : x.regs[7] = proc lm 1)
    (parents : ∀ c, c < 256 → (inoParent x.ram c).toNat < 256)
    (root : Root x.ram) (r : Searchable x.ram 0) (w : Searchable x.ram 3) :
    ∃ n, Cert n y (Parent x s ret 3) := by
  have c := copy.copied
  have E : Env x y s ret 1 9 := ⟨c,st,buf,name,sep,out,low,caller,copy.nul,parents⟩
  have prep := c.prepare st buf name caller copy.length copy.nul (by decide)
  have slash : memLoad y.ram x.regs[2] 8 = 0x2f := by
    have first := copy.bytes 0 (by decide)
    rw [show x.regs[2] + bump 0 = x.regs[2] from BitVec.add_zero _] at first
    exact first
  dsimp only at prep
  rw [slash] at prep
  obtain ⟨_,work⟩ := workStep E root r copy.bytes
  obtain ⟨_,bin⟩ := binStep E w copy.bytes
  refine ⟨_,prep.bind fun z rd => (work z ⟨rd.pc,rd.toCursor,rd.locals c st name,
    rd.path st name buf sep,?_⟩).bind bin⟩
  exact (c.frame.mono fun _ hp => hp.1).trans ((rd.frame st name).mono fun _ hp => ⟨hp.1.1,hp.2⟩)

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
