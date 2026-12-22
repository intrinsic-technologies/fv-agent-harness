import Kernel.Proofs.ProcessFileBytesChdirMask

namespace Kernel.Proofs.Direct.ProcessFileBytes.Chdir
open ProcessOutside.Cwd.Change (Proof frontL lower walkL clearOldL)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

theorem keepZeroL {rs : Direct.ProcessRun.Regs} {y z : View} {i : Fin 16} {n o : Nat}
    {u : BitVec 32} (h0 : ChdirBack rs y) (h : AtChdirPerm y.ram n u (entryAddr i) z)
    (yes : SlotModel.FsRun.Resolve.curSearch y.ram n u) (hn : n < 256)
    (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) (hoo : o < 256)
    (zero : o = 0) :
    Proof (mask 256) ((4+4)+(2+(2+4))) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧
        v.ram = chdirStoreRam y.ram i n o ∧ v.regs[15] = z.regs[15]) := by
  have frS : ChdirFrame rs (chdirStoreRam y.ram i n o) :=
    (ChdirFrame.ofBack h0).of (chdirStoreRam_same y.ram i hn hoo)
  apply (frontL (anchor := mask 256) h yes hn ho hoo).bind
  rintro w ⟨hw,w15⟩
  apply (lower (mask 256) (ProcessOutside.Cwd.Change.chdirTestOld hoo hw.pc hw.si)).bind
  rintro x1 ⟨pc1,regs1,ram1⟩
  have m1 : x1.ram = chdirStoreRam y.ram i n o := ram1.trans hw.ram
  have fr1 : ChdirFrame rs x1.ram := by rw [m1]; exact frS
  have r1 : x1.regs[15] = z.regs[15] := by rw [regs1]; exact w15
  refine (lower (mask 256) (ProcessOutside.Cwd.Change.chdirFinishS (pc1.trans (ite_eq_left zero)) (by rw [regs1]; exact hw.sp) fr1)).weaken
    fun t ⟨v,hv,hr,hm,h15⟩ => ⟨v,hv,hr,hm.trans m1,h15.trans r1⟩

theorem keepUnusedL {rs : Direct.ProcessRun.Regs} {y z : View} {i : Fin 16} {n o : Nat}
    {u : BitVec 32} (h0 : ChdirBack rs y) (h : AtChdirPerm y.ram n u (entryAddr i) z)
    (yes : SlotModel.FsRun.Resolve.curSearch y.ram n u) (hn : n < 256)
    (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) (hoo : o < 256)
    (nz : o ≠ 0) (unused : inoId (chdirStoreRam y.ram i n o) o = 0) :
    Proof (mask 256) ((4+4)+(2+(3+(2+4)))) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧
        v.ram = chdirStoreRam y.ram i n o ∧ v.regs[15] = z.regs[15]) := by
  have frS : ChdirFrame rs (chdirStoreRam y.ram i n o) :=
    (ChdirFrame.ofBack h0).of (chdirStoreRam_same y.ram i hn hoo)
  apply (frontL (anchor := mask 256) h yes hn ho hoo).bind
  rintro w ⟨hw,w15⟩
  apply (lower (mask 256) (ProcessOutside.Cwd.Change.chdirTestOld hoo hw.pc hw.si)).bind
  rintro x1 ⟨pc1,regs1,ram1⟩
  have ax1 : x1.regs[0] = BitVec.ofNat 64 (8296*o) := by rw [regs1]; exact hw.ax
  have sp1 : x1.regs[4] = 0x123ff00 := by rw [regs1]; exact hw.sp
  have m1 : x1.ram = chdirStoreRam y.ram i n o := ram1.trans hw.ram
  have r1 : x1.regs[15] = z.regs[15] := by rw [regs1]; exact w15
  apply (lower (mask 256) (ProcessOutside.Cwd.Change.chdirTestUsed hoo (pc1.trans (ite_eq_right nz)) ax1)).bind
  rintro x2 ⟨pc2,_,keep2,ram2⟩
  rw [m1] at pc2
  have m2 := ram2.trans m1
  have sp2 := (keep2 4 (by decide) (by decide)).trans sp1
  have r2 := (keep2 15 (by decide) (by decide)).trans r1
  have fr2 : ChdirFrame rs x2.ram := by rw [m2]; exact frS
  refine (lower (mask 256) (ProcessOutside.Cwd.Change.chdirFinishS (pc2.trans (ite_eq_left unused)) sp2 fr2)).weaken
    fun t ⟨v,hv,hr,hm,h15⟩ => ⟨v,hv,hr,hm.trans m2,h15.trans r2⟩

theorem keepHeldL {rs : Direct.ProcessRun.Regs} {y z : View} {i : Fin 16} {n o : Nat}
    {u : BitVec 32} (h0 : ChdirBack rs y) (h : AtChdirPerm y.ram n u (entryAddr i) z)
    (yes : SlotModel.FsRun.Resolve.curSearch y.ram n u) (hn : n < 256)
    (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) (hoo : o < 256)
    (nz : o ≠ 0) (used : inoId (chdirStoreRam y.ram i n o) o ≠ 0)
    (held : inoRefs (chdirStoreRam y.ram i n o) o |||
      inoNlink (chdirStoreRam y.ram i n o) o ≠ 0) :
    Proof (mask 256) ((4+4)+(2+(3+(2+(2+4))))) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧
        v.ram = chdirStoreRam y.ram i n o ∧ v.regs[15] = z.regs[15]) := by
  rw [chdirStoreRam_refs] at held
  have frS : ChdirFrame rs (chdirStoreRam y.ram i n o) :=
    (ChdirFrame.ofBack h0).of (chdirStoreRam_same y.ram i hn hoo)
  apply (frontL (anchor := mask 256) h yes hn ho hoo).bind
  rintro w ⟨hw,w15⟩
  apply (lower (mask 256) (ProcessOutside.Cwd.Change.chdirTestOld hoo hw.pc hw.si)).bind
  rintro x1 ⟨pc1,regs1,ram1⟩
  have ax1 : x1.regs[0] = BitVec.ofNat 64 (8296*o) := by rw [regs1]; exact hw.ax
  have cx1 : x1.regs[1] = (inoRefs (chdirIncRam y.ram i n) o - 1).setWidth 64 := by
    rw [regs1]; exact hw.cx
  have sp1 : x1.regs[4] = 0x123ff00 := by rw [regs1]; exact hw.sp
  have m1 : x1.ram = chdirStoreRam y.ram i n o := ram1.trans hw.ram
  have r1 : x1.regs[15] = z.regs[15] := by rw [regs1]; exact w15
  apply (lower (mask 256) (ProcessOutside.Cwd.Change.chdirTestUsed hoo (pc1.trans (ite_eq_right nz)) ax1)).bind
  rintro x2 ⟨pc2,_,keep2,ram2⟩
  rw [m1] at pc2
  have m2 := ram2.trans m1
  have ax2 := (keep2 0 (by decide) (by decide)).trans ax1
  have cx2 := (keep2 1 (by decide) (by decide)).trans cx1
  have sp2 := (keep2 4 (by decide) (by decide)).trans sp1
  have r2 := (keep2 15 (by decide) (by decide)).trans r1
  apply (lower (mask 256) (ProcessOutside.Cwd.Change.chdirTestHeld hoo (pc2.trans (ite_eq_right used)) ax2 cx2)).bind
  rintro x3 ⟨pc3,keep3,ram3⟩
  rw [m2] at pc3
  have m3 := ram3.trans m2
  have sp3 := (keep3 4 (by decide) (by decide)).trans sp2
  have r3 := (keep3 15 (by decide) (by decide)).trans r2
  have fr3 : ChdirFrame rs x3.ram := by rw [m3]; exact frS
  refine (lower (mask 256) (ProcessOutside.Cwd.Change.chdirFinishS (pc3.trans (ite_eq_right held)) sp3 fr3)).weaken
    fun t ⟨v,hv,hr,hm,h15⟩ => ⟨v,hv,hr,hm.trans m3,h15.trans r3⟩

theorem freeOldL {rs : Direct.ProcessRun.Regs} {y z : View} {i : Fin 16}
    {n o words : Nat} {u : BitVec 32} (h0 : ChdirBack rs y)
    (h : AtChdirPerm y.ram n u (entryAddr i) z)
    (yes : SlotModel.FsRun.Resolve.curSearch y.ram n u) (hn : n < 256)
    (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) (hoo : o < 256)
    (nz : o ≠ 0) (used : inoId (chdirStoreRam y.ram i n o) o ≠ 0)
    (free : inoRefs (chdirStoreRam y.ram i n o) o |||
      inoNlink (chdirStoreRam y.ram i n o) o = 0)
    (inv : RamfsInv words (chdirStoreRam y.ram i n o)) (hw : words ≤ 0x40000) :
    Proof (mask o)
      ((4+4)+(2+(3+(2+(2+(Direct.FsRecovery.Inode.scanCost (chdirStoreRam y.ram i n o) o 2048
        +(4+(2+4)))))))) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧
        v.ram = chdirClearRam
          (SlotModel.FsRecovery.Inode.walk (chdirStoreRam y.ram i n o) o 2048) o ∧
        v.regs[15] = z.regs[15]) := by
  have gone := skipped hoo
  rw [chdirStoreRam_refs] at free
  have frS : ChdirFrame rs (chdirStoreRam y.ram i n o) :=
    (ChdirFrame.ofBack h0).of (chdirStoreRam_same y.ram i hn hoo)
  apply (frontL (anchor := mask o) h yes hn ho hoo).bind
  rintro w ⟨hw',w15⟩
  apply (lower (mask o) (ProcessOutside.Cwd.Change.chdirTestOld hoo hw'.pc hw'.si)).bind
  rintro x1 ⟨pc1,regs1,ram1⟩
  have ax1 : x1.regs[0] = BitVec.ofNat 64 (8296*o) := by rw [regs1]; exact hw'.ax
  have cx1 : x1.regs[1] = (inoRefs (chdirIncRam y.ram i n) o - 1).setWidth 64 := by
    rw [regs1]; exact hw'.cx
  have sp1 : x1.regs[4] = 0x123ff00 := by rw [regs1]; exact hw'.sp
  have m1 : x1.ram = chdirStoreRam y.ram i n o := ram1.trans hw'.ram
  have r1 : x1.regs[15] = z.regs[15] := by rw [regs1]; exact w15
  apply (lower (mask o) (ProcessOutside.Cwd.Change.chdirTestUsed hoo (pc1.trans (ite_eq_right nz)) ax1)).bind
  rintro x2 ⟨pc2,dx2,keep2,ram2⟩
  rw [m1] at pc2
  have m2 := ram2.trans m1
  have ax2 := (keep2 0 (by decide) (by decide)).trans ax1
  have cx2 := (keep2 1 (by decide) (by decide)).trans cx1
  have sp2 := (keep2 4 (by decide) (by decide)).trans sp1
  have r2 := (keep2 15 (by decide) (by decide)).trans r1
  apply (lower (mask o) (ProcessOutside.Cwd.Change.chdirTestHeld hoo (pc2.trans (ite_eq_right used)) ax2 cx2)).bind
  rintro x3 ⟨pc3,keep3,ram3⟩
  rw [m2] at pc3
  have m3 := ram3.trans m2
  have ax3 := (keep3 0 (by decide) (by decide)).trans ax2
  have dx3 := (keep3 2 (by decide) (by decide)).trans dx2
  have sp3 := (keep3 4 (by decide) (by decide)).trans sp2
  have r3 := (keep3 15 (by decide) (by decide)).trans r2
  apply (lower (mask o) (ProcessOutside.Cwd.Change.chdirBeginFree (pc3.trans (ite_eq_left free)))).bind
  rintro x4 ⟨pc4,idx4,keep4,ram4⟩
  have m4 := ram4.trans m3
  have ax4 := (keep4 0 (by decide) (by decide)).trans ax3
  have dx4 := (keep4 2 (by decide) (by decide)).trans dx3
  have sp4 := (keep4 4 (by decide) (by decide)).trans sp3
  have r4 := (keep4 15 (by decide) (by decide)).trans r3
  have init : KernelTables.RuntimeInode.Release.Scan words
      (chdirStoreRam y.ram i n o) o 0 x4.ram x4.ram := by
    rw [m4]; exact chdirScanInit inv
  have fr4 : ChdirFrame rs x4.ram := by rw [m4]; exact frS
  apply (walkL (x := x4) (m := chdirStoreRam y.ram i n o) nz gone hoo hw ax4 pc4 idx4 init
    2048 (by decide)).bind
  rintro t ⟨ht,tram⟩
  have tpc : t.pc = 0x204e47 := ht.pc
  have axt := (ht.keep 0 (by decide) (by decide)).trans ax4
  have dxt := (ht.keep 2 (by decide) (by decide)).trans dx4
  have spt := (ht.keep 4 (by decide) (by decide)).trans sp4
  have rt := (ht.keep 15 (by decide) (by decide)).trans r4
  have frT : ChdirFrame rs t.ram := fr4.of (chdirWalk_same hoo ht.scan)
  apply (clearOldL nz gone hoo tpc axt dxt).bind
  rintro x5 ⟨pc5,regs5,ram5⟩
  have fr5 : ChdirFrame rs x5.ram := by rw [ram5]; exact frT.of (chdirClearRam_same t.ram hoo)
  have r5 : x5.regs[15] = z.regs[15] := by rw [regs5]; exact rt
  refine (lower (mask o) (ProcessOutside.Cwd.Change.chdirFinishS pc5 (by rw [regs5]; exact spt) fr5)).weaken
    fun s ⟨v,hv,hr,hm,h15⟩ => ⟨v,hv,hr,by rw [hm,ram5,tram,m4],h15.trans r5⟩

end Kernel.Proofs.Direct.ProcessFileBytes.Chdir
