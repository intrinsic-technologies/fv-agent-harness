import Kernel.Proofs.ProcessFilesRenameAncestor

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs (inoParent inoNlink)
open Kernel.Proofs.Registry.PC
open Paths (callerUid)
open Paths.Remove (deniedMask)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {i : Fin 16}

def Accepted (i : Fin 16) (n r : Ram) : Prop :=
  let O := memLoad n 0x123fee4 32
  let D := memLoad n 0x123fee0 32
  let N := memLoad n 0x123fee8 32
  let T := memLoad n 0x123feec 32
  4 ≤ O.toNat ∧ O.toNat < 256 ∧
  memLoad n 0x629400 8 ≠ 0 ∧ memLoad n 0x629540 8 ≠ 0 ∧
  deniedMask i n D.toNat &&& 3 = 0 ∧ deniedMask i n N.toNat &&& 3 = 0 ∧
  inoNlink n N.toNat ≠ 0 ∧
  ((O = T ∧ r = n) ∨ (O ≠ T ∧ CheckedEdit n O.toNat T.toNat N.toNat r))

theorem checksStage (n : Ram) (old : Out 0x123fee0 0x123fee4 n) (new : Out 0x123fee8 0x123feec n)
    (rt : RuntimeTables w n) (uid : callerUid i n ≠ 0) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204b23 → x.regs[3] = entryAddr i →
      x.regs[12] = rs[12] → x.regs[15] = rs[15] →
      PhysicalJournal.Cert cost x (Returned rs m n (Accepted i n)) := by
  let O := memLoad n 0x123fee4 32
  let D := memLoad n 0x123fee0 32
  let N := memLoad n 0x123fee8 32
  let T := memLoad n 0x123feec 32
  have hD : D.toNat < 256 := old.dir
  have hN : N.toNat < 256 := new.dir
  have wordD : memLoad n 0x123fee0#64 32 = BitVec.ofNat 32 D.toNat := (ofNatToNat D).symm
  have wordN : memLoad n 0x123fee8#64 32 = BitVec.ofNat 32 N.toNat := (ofNatToNat N).symm
  by_cases absentO : O = 0xffffffff
  · refine ⟨5+7,fun x h ram pc bx r12 r15 => (missing pc h.bp).bind ?_⟩
    rintro y ⟨ypc,yax,_,keep,yram⟩
    have e : (memLoad x.ram 0x123fee4 32).setWidth 64 = 0xffffffff := by
      rw [ram]
      change O.setWidth 64 = _
      rw [absentO]
      rfl
    exact fail (h.keep (y := y) (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) yram)
      (by rw [ypc,ite_eq_left e]) (by rw [yax]; decide) (.inl (yram.trans ram))
  have ne1 : (memLoad n 0x123fee4 32).setWidth 64 ≠ 0xffffffff := fun e =>
    absentO ((wideEq O 0xffffffff).mp (e.trans (by decide)))
  have ho : O.toNat < 256 := old.ino.resolve_right absentO
  have toRoot : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204b23 →
      PhysicalJournal.Cert (5+2) x (fun y =>
        y.pc = (if O = 0 then 0x204bfb else 0x204b40) ∧ y.regs[0] = 0xfffffffffffffffe ∧
        y.regs[1] = O.setWidth 64 ∧ KeepsRegs [0,1,2] x.regs y.regs ∧ y.ram = n) := by
    intro x h ram pc
    refine (missing pc h.bp).bind ?_
    rintro y ⟨ypc,yax,y1,keep,yram⟩
    rw [ram] at ypc y1
    refine (root (ypc.trans (ite_eq_right ne1))).weaken ?_
    rintro z ⟨zpc,zregs,zram⟩
    refine ⟨?_,by rw [zregs]; exact yax,by rw [zregs]; exact y1,by rw [zregs]; exact keep,
      by rw [zram,yram,ram]⟩
    have eO : memLoad n 0x123fee4 32 = O := rfl
    rw [zpc,y1,eO]
    by_cases z0 : O = 0
    · rw [ite_eq_left z0,ite_eq_left (by rw [z0]; rfl)]
    · rw [ite_eq_right z0,ite_eq_right (fun e => z0 ((wideEq O 0).mp (e.trans (by decide))))]
  by_cases rootO : O = 0
  · refine ⟨(5+2)+(2+7),fun x h ram pc bx r12 r15 => (toRoot x h ram pc).bind ?_⟩
    rintro y ⟨ypc,_,_,keep,yram⟩
    exact invalid (h.keep (y := y) (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide))
      (yram.trans ram.symm)) (by rw [ypc,ite_eq_left rootO]) yram
  have o0 : O.toNat ≠ 0 := fun e => rootO (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  have linkO : inoParent n O.toNat = D := old.link absentO
  have toNames : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204b23 →
      PhysicalJournal.Cert ((5+2)+2) x (fun y =>
        y.pc = (if memLoad n 0x629400 8 = 0 then 0x204bfb else 0x204b4d) ∧ Live rs m y ∧ y.ram = n ∧
        y.regs[1] = O.setWidth 64 ∧ KeepsRegs [0,1,2] x.regs y.regs) := by
    intro x h ram pc
    refine (toRoot x h ram pc).bind ?_
    rintro y ⟨ypc,_,y1,keep,yram⟩
    refine (nameOld (ypc.trans (ite_eq_right rootO))).weaken ?_
    rintro z ⟨zpc,zregs,zram⟩
    refine ⟨by rw [zpc,yram],?_,by rw [zram,yram],by rw [zregs]; exact y1,
      by rw [zregs]; exact keep⟩
    exact h.keep (by rw [zregs,keep 4 (by decide) (by decide)])
      (by rw [zregs,keep 5 (by decide) (by decide)]) (by rw [zram,yram,ram])
  by_cases emptyO : memLoad n 0x629400 8 = 0
  · refine ⟨((5+2)+2)+(2+7),fun x h ram pc bx r12 r15 => (toNames x h ram pc).bind ?_⟩
    rintro y ⟨ypc,live,yram,_⟩
    exact invalid live (by rw [ypc,ite_eq_left emptyO]) yram
  have toAccess : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204b23 →
      PhysicalJournal.Cert (((5+2)+2)+2) x (fun y =>
        y.pc = (if memLoad n 0x629540 8 = 0 then 0x204bfb else 0x204b5a) ∧ Live rs m y ∧ y.ram = n ∧
        y.regs[1] = O.setWidth 64 ∧ KeepsRegs [0,1,2] x.regs y.regs) := by
    intro x h ram pc
    refine (toNames x h ram pc).bind ?_
    rintro y ⟨ypc,live,yram,y1,keep⟩
    refine (nameNew (ypc.trans (ite_eq_right emptyO))).weaken ?_
    rintro z ⟨zpc,zregs,zram⟩
    exact ⟨by rw [zpc,yram],live.keep (by rw [zregs]) (by rw [zregs]) zram,
      by rw [zram,yram],by rw [zregs]; exact y1,by rw [zregs]; exact keep⟩
  by_cases emptyN : memLoad n 0x629540 8 = 0
  · refine ⟨(((5+2)+2)+2)+(2+7),fun x h ram pc bx r12 r15 => (toAccess x h ram pc).bind ?_⟩
    rintro y ⟨ypc,live,yram,_⟩
    exact invalid live (by rw [ypc,ite_eq_left emptyN]) yram
  have toOld : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204b23 → x.regs[3] = entryAddr i →
      x.regs[12] = rs[12] → x.regs[15] = rs[15] →
      PhysicalJournal.Cert ((((5+2)+2)+2)+(10+2)) x (fun y =>
        y.pc = (if deniedMask i n D.toNat &&& 3 = 0 then 0x204b8d else 0x204b0e) ∧
        Live rs m y ∧ y.ram = n ∧ y.regs[0] = 0xfffffffffffffff3 ∧ y.regs[1] = O.setWidth 64 ∧
        y.regs[2] = (callerUid i n).setWidth 64 ∧ y.regs[12] = rs[12] ∧ y.regs[15] = rs[15]) := by
    intro x h ram pc bx r12 r15
    refine (toAccess x h ram pc).bind ?_
    rintro y ⟨ypc,live,yram,y1,keep⟩
    have y3 : y.regs[3] = entryAddr i := by rw [keep 3 (by decide) (by decide)]; exact bx
    have y12 : y.regs[12] = rs[12] := by rw [keep 12 (by decide) (by decide)]; exact r12
    have y15 : y.regs[15] = rs[15] := by rw [keep 15 (by decide) (by decide)]; exact r15
    refine (oldAccess (ypc.trans (ite_eq_right emptyN)) (live.here yram y12 y15) y3 hD wordD).bind ?_
    rintro z ⟨zpc,bits,zax,z2,z1,_,_,here⟩
    refine (oldCheck zpc bits).weaken ?_
    rintro u ⟨upc,uregs,uram⟩
    exact ⟨upc,live.keep (by rw [uregs,here.sp,live.sp]) (by rw [uregs,here.bp,live.bp])
      (by rw [uram,here.ram,yram]),by rw [uram,here.ram],by rw [uregs]; exact zax,
      by rw [uregs,z1]; exact y1,by rw [uregs]; exact z2,by rw [uregs]; exact here.r12,
      by rw [uregs]; exact here.r15⟩
  by_cases passD : deniedMask i n D.toNat &&& 3 = 0
  case neg =>
    refine ⟨((((5+2)+2)+2)+(10+2))+7,fun x h ram pc bx r12 r15 =>
      (toOld x h ram pc bx r12 r15).bind ?_⟩
    rintro y ⟨ypc,live,yram,yax,_⟩
    exact fail live (by rw [ypc,ite_eq_right passD]) (by rw [yax]; decide) (.inl yram)
  have lo' : 4 ≤ O.toNat := ordinaryIdx rt uid o0 (by rw [linkO]; exact passD)
  have toNew : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204b23 → x.regs[3] = entryAddr i →
      x.regs[12] = rs[12] → x.regs[15] = rs[15] →
      PhysicalJournal.Cert (((((5+2)+2)+2)+(10+2))+(8+2)) x (fun y =>
        y.pc = (if deniedMask i n N.toNat &&& 3 = 0 then 0x204bbc else 0x204b0e) ∧
        Live rs m y ∧ y.ram = n ∧ y.regs[0] = 0xfffffffffffffff3 ∧ y.regs[1] = O.setWidth 64 ∧
        y.regs[6] = BitVec.ofNat 64 (8296*N.toNat) ∧
        y.regs[14] = (BitVec.ofNat 32 N.toNat).setWidth 64 ∧
        y.regs[12] = rs[12] ∧ y.regs[15] = rs[15]) := by
    intro x h ram pc bx r12 r15
    refine (toOld x h ram pc bx r12 r15).bind ?_
    rintro y ⟨ypc,live,yram,yax,y1,y2,y12,y15⟩
    refine (newAccess (ypc.trans (ite_eq_left passD)) (live.here yram y12 y15) y2 hN wordN).bind ?_
    rintro z ⟨zpc,bits,z6,z14,zax,z1,_,here⟩
    refine (newCheck zpc bits).weaken ?_
    rintro u ⟨upc,uregs,uram⟩
    exact ⟨upc,live.keep (by rw [uregs,here.sp,live.sp]) (by rw [uregs,here.bp,live.bp])
      (by rw [uram,here.ram,yram]),by rw [uram,here.ram],by rw [uregs,zax]; exact yax,
      by rw [uregs,z1]; exact y1,by rw [uregs]; exact z6,by rw [uregs]; exact z14,
      by rw [uregs]; exact here.r12,by rw [uregs]; exact here.r15⟩
  by_cases passN : deniedMask i n N.toNat &&& 3 = 0
  case neg =>
    refine ⟨(((((5+2)+2)+2)+(10+2))+(8+2))+7,fun x h ram pc bx r12 r15 =>
      (toNew x h ram pc bx r12 r15).bind ?_⟩
    rintro y ⟨ypc,live,yram,yax,_⟩
    exact fail live (by rw [ypc,ite_eq_right passN]) (by rw [yax]; decide) (.inl yram)
  have toLink : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204b23 → x.regs[3] = entryAddr i →
      x.regs[12] = rs[12] → x.regs[15] = rs[15] →
      PhysicalJournal.Cert ((((((5+2)+2)+2)+(10+2))+(8+2))+3) x (fun y =>
        y.pc = (if inoNlink n N.toNat = 0 then 0x204b0e else 0x204bd0) ∧
        Live rs m y ∧ y.ram = n ∧ y.regs[0] = 0xfffffffffffffffe ∧ y.regs[1] = O.setWidth 64 ∧
        y.regs[14] = (BitVec.ofNat 32 N.toNat).setWidth 64) := by
    intro x h ram pc bx r12 r15
    refine (toNew x h ram pc bx r12 r15).bind ?_
    rintro y ⟨ypc,live,yram,_,y1,y6,y14,y12,y15⟩
    refine (newLink (ypc.trans (ite_eq_left passN)) (live.here yram y12 y15) hN y6).weaken ?_
    rintro z ⟨zpc,zax,keep,zram⟩
    exact ⟨zpc,live.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) zram,
      by rw [zram,yram],zax,by rw [keep 1 (by decide) (by decide)]; exact y1,
      by rw [keep 14 (by decide) (by decide)]; exact y14⟩
  by_cases dead : inoNlink n N.toNat = 0
  · refine ⟨((((((5+2)+2)+2)+(10+2))+(8+2))+3)+7,fun x h ram pc bx r12 r15 =>
      (toLink x h ram pc bx r12 r15).bind ?_⟩
    rintro y ⟨ypc,live,yram,yax,_⟩
    exact fail live (by rw [ypc,ite_eq_left dead]) (by rw [yax]; decide) (.inl yram)
  have toSame : ∀ x, Live rs m x → x.ram = n → x.pc = 0x204b23 → x.regs[3] = entryAddr i →
      x.regs[12] = rs[12] → x.regs[15] = rs[15] →
      PhysicalJournal.Cert (((((((5+2)+2)+2)+(10+2))+(8+2))+3)+3) x (fun y =>
        y.pc = (if O = T then 0x204d0c else 0x204bdb) ∧
        Live rs m y ∧ y.ram = n ∧ y.regs[1] = O.setWidth 64 ∧
        y.regs[14] = (BitVec.ofNat 32 N.toNat).setWidth 64 ∧ y.regs[3] = T.setWidth 64) := by
    intro x h ram pc bx r12 r15
    refine (toLink x h ram pc bx r12 r15).bind ?_
    rintro y ⟨ypc,live,yram,_,y1,y14⟩
    refine (sameTest (ypc.trans (ite_eq_right dead)) live.bp).weaken ?_
    rintro z ⟨zpc,z3,keep,zram⟩
    refine ⟨by rw [zpc,y1,narrow,yram],
      live.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) zram,
      by rw [zram,yram],by rw [keep 1 (by decide) (by decide)]; exact y1,
      by rw [keep 14 (by decide) (by decide)]; exact y14,by rw [z3,yram]⟩
  by_cases eqOT : O = T
  · refine ⟨(((((((5+2)+2)+2)+(10+2))+(8+2))+3)+3)+(2+7),fun x h ram pc bx r12 r15 =>
      (toSame x h ram pc bx r12 r15).bind ?_⟩
    rintro y ⟨ypc,live,yram,_⟩
    exact succeed live (by rw [ypc,ite_eq_left eqOT])
      ⟨lo',ho,emptyO,emptyN,passD,passN,dead,.inl ⟨eqOT,yram⟩⟩
  have tlo : T ≠ 0xffffffff → T.toNat ≠ 0 → 4 ≤ T.toNat := fun present t0 =>
    ordinaryIdx rt uid t0 (by rw [new.link present]; exact passN)
  obtain ⟨ac,anc⟩ := ancStage (rs := rs) (m := m) n O T ho lo' hN new.ino tlo rt
  refine ⟨(((((((5+2)+2)+2)+(10+2))+(8+2))+3)+3)+ac,fun x h ram pc bx r12 r15 =>
    (toSame x h ram pc bx r12 r15).bind ?_⟩
  rintro y ⟨ypc,live,yram,y1,y14,y3⟩
  refine (anc y live yram (by rw [ypc,ite_eq_right eqOT]) y1 y14 y3).weaken ?_
  exact fun _ out => out.map fun _ edit =>
    ⟨lo',ho,emptyO,emptyN,passD,passN,dead,.inr ⟨eqOT,edit⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
