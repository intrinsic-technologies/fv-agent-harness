import Kernel.Proofs.ProcessFilesRenameMove

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs (inoMode)
open Kernel.Proofs.Registry.PC
open Paths.Remove (Kind)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {o t d : Nat}

theorem childStage (n : Ram) (lo : 4 ≤ t) (ht : t < 256) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cac →
      x.regs[12] = BitVec.ofNat 64 (8296*t) → x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (Returned rs m n (Edited n o t d)) := by
  obtain ⟨scan,flag,hf,run⟩ := Child.children (Child.callRam n) t 255 (n := 1) rfl (by decide)
  obtain ⟨rest,tail⟩ := putThenMove (rs := rs) (m := m) (Child.callRam n) lo ht lo' ho hd
    (callTables rt) (n := n) (.inr rfl)
  refine ⟨1+(3+(4+(scan+(8+(if flag = 0 then rest else 7))))),
    fun x h ram pc r12 bx r15 r14 => ?_⟩
  refine (Child.arg pc h.sp h.bp bx).bind ?_
  rintro v ⟨arg,vkeep⟩
  refine arg.call.bind ?_
  rintro u ⟨upc,inner⟩
  rw [ram] at inner
  refine (inner.start upc).bind ?_
  rintro c ⟨cpc,cl,cur⟩
  refine (run v.regs c cur cpc cl).bind ?_
  rintro z ⟨zpc,zcl,zin⟩
  refine (zin.leave zpc hf zcl).bind ?_
  rintro y ⟨ypc,yax,ysp,ybp,ykeep,yram⟩
  have keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs :=
    (vkeep.mono (by intro j hj; simp at hj ⊢; omega)).trans ykeep
  have live : Live rs m y := h.call ram ysp ybp yram
  by_cases empty : flag = 0
  · simp only [empty,ite_true] at ypc ⊢
    exact tail y live yram ypc ((keep 12 (by decide) (by decide)).trans r12)
      ((keep 3 (by decide) (by decide)).trans bx) ((keep 15 (by decide) (by decide)).trans r15)
      ((keep 14 (by decide) (by decide)).trans r14)
  · simp only [empty,ite_false] at ypc ⊢
    exact fail live ypc (by rw [yax empty]; decide) (.inr yram)

theorem rootStage {P : Ram → Prop} (rt : RuntimeTables w n) :
    ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cac → x.regs[3] = (BitVec.ofNat 32 0).setWidth 64 →
      PhysicalJournal.Cert (1+(3+(4+((2+(2+2))+(8+7))))) x (Returned rs m n P) := by
  intro x h ram pc bx
  have key := (callTables rt).boot.key
  refine (Child.arg pc h.sp h.bp bx).bind ?_
  rintro v ⟨arg,_⟩
  refine arg.call.bind ?_
  rintro u ⟨upc,inner⟩
  rw [ram] at inner
  refine (inner.start upc).bind ?_
  rintro c ⟨cpc,cl,cur⟩
  refine (rootProbe (by rw [key.dir_id]; decide) (by rw [key.dir_nlink]; decide)
    (by rw [key.dir_parent]; rfl) cur cpc cl).bind ?_
  rintro z ⟨zpc,zcl,zin⟩
  refine (zin.leave zpc (.inr rfl) zcl).bind ?_
  rintro y ⟨ypc,yax,ysp,ybp,_,yram⟩
  exact fail (h.call ram ysp ybp yram) (ypc.trans (ite_eq_right (by decide)))
    (by rw [yax (by decide)]; decide) (.inr yram)

theorem targetStage (n : Ram) (ht : t < 256) (tlo : t ≠ 0 → 4 ≤ t) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204c91 →
      x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (Returned rs m n (Edited n o t d)) := by
  by_cases tfile : Kind.wrong .rmdir n t = true
  · have t0 : t ≠ 0 := by
      rintro rfl
      rw [rootDir rt] at tfile
      exact Bool.false_ne_true tfile
    obtain ⟨c,run⟩ := putThenMove (rs := rs) (m := m) (n := n) n (tlo t0) ht lo' ho hd rt (.inl rfl)
    refine ⟨5+c,fun x h ram pc bx r15 r14 => (targetDir pc ht bx).bind ?_⟩
    rintro y ⟨ypc,yr12,keep,yram⟩
    exact run y (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) yram)
      (yram.trans ram) (by rw [ypc,ram,ite_eq_left tfile]) yr12
      ((keep 3 (by decide) (by decide)).trans bx) ((keep 15 (by decide) (by decide)).trans r15)
      ((keep 14 (by decide) (by decide)).trans r14)
  by_cases t0 : t = 0
  · subst t0
    refine ⟨5+(1+(3+(4+((2+(2+2))+(8+7))))),fun x h ram pc bx r15 r14 =>
      (targetDir pc ht bx).bind ?_⟩
    rintro y ⟨ypc,_,keep,yram⟩
    exact rootStage rt y (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) yram)
      (yram.trans ram) (by rw [ypc,ram,ite_eq_right tfile]) ((keep 3 (by decide) (by decide)).trans bx)
  obtain ⟨c,run⟩ := childStage (rs := rs) (m := m) n (tlo t0) ht lo' ho hd rt
  refine ⟨5+c,fun x h ram pc bx r15 r14 => (targetDir pc ht bx).bind ?_⟩
  rintro y ⟨ypc,yr12,keep,yram⟩
  exact run y (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) yram)
    (yram.trans ram) (by rw [ypc,ram,ite_eq_right tfile]) yr12
    ((keep 3 (by decide) (by decide)).trans bx) ((keep 15 (by decide) (by decide)).trans r15)
    ((keep 14 (by decide) (by decide)).trans r14)

theorem kindStage (n : Ram) (T : BitVec 32) (hT : T.toNat < 256 ∨ T = 0xffffffff)
    (tlo : T ≠ 0xffffffff → T.toNat ≠ 0 → 4 ≤ T.toNat) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204c2e → x.regs[3] = T.setWidth 64 →
      x.regs[2].setWidth 32 = 0xf000 &&& inoMode n o →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (Returned rs m n (Edited n o T.toNat d)) := by
  by_cases absent : T = 0xffffffff
  · obtain ⟨c,run⟩ := moveTail (rs := rs) (m := m) (n := n) (P := Edited n o T.toNat d) n lo' ho hd
      (fun _ p => ⟨n,.inl ⟨by rw [absent]; rfl,rfl⟩,p⟩)
    refine ⟨2+c,fun x h ram pc bx dx r15 r14 => (absentTest pc).bind ?_⟩
    rintro y ⟨ypc,regs,yram⟩
    have b32 : x.regs[3].setWidth 32 = T := by rw [bx,narrow]
    exact run y (h.keep (by rw [regs]) (by rw [regs]) yram) (yram.trans ram)
      (by rw [ypc,b32,ite_eq_left absent]) (by rw [regs]; exact r15) (by rw [regs]; exact r14)
  have ht : T.toNat < 256 := hT.resolve_right absent
  obtain ⟨c,run⟩ := targetStage (rs := rs) (m := m) n ht (tlo absent) lo' ho hd rt
  have first : ∀ x, x.pc = 0x204c2e → x.regs[3] = T.setWidth 64 →
      PhysicalJournal.Cert 2 x (fun y => y.pc = 0x204c37 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
    intro x pc bx
    refine (absentTest pc).weaken ?_
    rintro y ⟨ypc,regs,yram⟩
    have b32 : x.regs[3].setWidth 32 = T := by rw [bx,narrow]
    exact ⟨by rw [ypc,b32,ite_eq_right absent],regs,yram⟩
  by_cases odir : Kind.wrong .rmdir n o = true
  · by_cases tdir : Kind.wrong .unlink n T.toNat = true
    · refine ⟨2+(2+(6+7)),fun x h ram pc bx dx r15 r14 => (first x pc bx).bind ?_⟩
      rintro y ⟨ypc,regs,yram⟩
      refine (oldDir (n := n) ypc (by rw [regs]; exact dx)).bind ?_
      rintro z ⟨zpc,zregs,zram⟩
      refine (newFile (zpc.trans (ite_eq_left odir)) ht
        (by rw [zregs,regs,bx,ofNatToNat])).bind ?_
      rintro u ⟨upc,uax,keep,uram⟩
      have live := h.keep (y := u) (by rw [keep 4 (by decide) (by decide),zregs,regs])
        (by rw [keep 5 (by decide) (by decide),zregs,regs]) (by rw [uram,zram,yram])
      exact fail live (by rw [upc,zram,yram,ram,ite_eq_left tdir]) (by rw [uax]; decide)
        (.inl (by rw [uram,zram,yram,ram]))
    refine ⟨2+(2+(6+c)),fun x h ram pc bx dx r15 r14 => (first x pc bx).bind ?_⟩
    rintro y ⟨ypc,regs,yram⟩
    refine (oldDir (n := n) ypc (by rw [regs]; exact dx)).bind ?_
    rintro z ⟨zpc,zregs,zram⟩
    refine (newFile (zpc.trans (ite_eq_left odir)) ht
      (by rw [zregs,regs,bx,ofNatToNat])).bind ?_
    rintro u ⟨upc,_,keep,uram⟩
    have same (r : Nat) (hr : r < 32) (n0 : r ∉ [0,1]) : u.regs[r] = x.regs[r] := by
      rw [keep r hr n0,zregs,regs]
    exact run u (h.keep (same 4 (by decide) (by decide)) (same 5 (by decide) (by decide))
      (by rw [uram,zram,yram])) (by rw [uram,zram,yram,ram])
      (by rw [upc,zram,yram,ram,ite_eq_right tdir])
      (by rw [same 3 (by decide) (by decide),bx,ofNatToNat])
      (by rw [same 15 (by decide) (by decide)]; exact r15)
      (by rw [same 14 (by decide) (by decide)]; exact r14)
  by_cases tf : Kind.wrong .rmdir n T.toNat = true
  · refine ⟨2+(2+(6+7)),fun x h ram pc bx dx r15 r14 => (first x pc bx).bind ?_⟩
    rintro y ⟨ypc,regs,yram⟩
    refine (oldDir (n := n) ypc (by rw [regs]; exact dx)).bind ?_
    rintro z ⟨zpc,zregs,zram⟩
    refine (newDir (zpc.trans (ite_eq_right odir)) ht
      (by rw [zregs,regs,bx,ofNatToNat])).bind ?_
    rintro u ⟨upc,uax,keep,uram⟩
    have live := h.keep (y := u) (by rw [keep 4 (by decide) (by decide),zregs,regs])
      (by rw [keep 5 (by decide) (by decide),zregs,regs]) (by rw [uram,zram,yram])
    exact fail live (by rw [upc,zram,yram,ram,ite_eq_left tf]) (by rw [uax]; decide)
      (.inl (by rw [uram,zram,yram,ram]))
  refine ⟨2+(2+(6+(2+c))),fun x h ram pc bx dx r15 r14 => (first x pc bx).bind ?_⟩
  rintro y ⟨ypc,regs,yram⟩
  refine (oldDir (n := n) ypc (by rw [regs]; exact dx)).bind ?_
  rintro z ⟨zpc,zregs,zram⟩
  refine (newDir (zpc.trans (ite_eq_right odir)) ht
    (by rw [zregs,regs,bx,ofNatToNat])).bind ?_
  rintro u ⟨upc,_,keep,uram⟩
  have same (r : Nat) (hr : r < 32) (n0 : r ∉ [0,1]) : u.regs[r] = x.regs[r] := by
    rw [keep r hr n0,zregs,regs]
  refine (oldDirAgain (n := n) (by rw [upc,zram,yram,ram,ite_eq_right tf])
    (by rw [same 2 (by decide) (by decide)]; exact dx)).bind ?_
  rintro v ⟨vpc,vregs,vram⟩
  have same' (r : Nat) (hr : r < 32) (n0 : r ∉ [0,1]) : v.regs[r] = x.regs[r] := by
    rw [vregs]; exact same r hr n0
  exact run v (h.keep (same' 4 (by decide) (by decide)) (same' 5 (by decide) (by decide))
    (by rw [vram,uram,zram,yram])) (by rw [vram,uram,zram,yram,ram])
    (by rw [vpc,ite_eq_right odir])
    (by rw [same' 3 (by decide) (by decide),bx,ofNatToNat])
    (by rw [same' 15 (by decide) (by decide)]; exact r15)
    (by rw [same' 14 (by decide) (by decide)]; exact r14)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
