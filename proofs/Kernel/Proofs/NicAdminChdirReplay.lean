import Kernel.Proofs.NicAdminChdirBodyStride
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.AssemblyDriverFramedRule
import Kernel.Proofs.VisitMkdirFramed

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ChdirLow
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem protectedLow {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x629300) :
    Avoids SysTransition.History.Protected (Write.store a v).journal :=
  SlotModel.ProcessRun.protectedHigh lo (by omega)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ChdirLow

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ChdirLow
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (cmp_eq4 ne_none jne4 dil_byte test_z)
open Kernel.Proofs.Direct.FsRecovery.Inode
open Kernel.Proofs.KernelTables.RuntimeInode.Release
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {x y : View} {m start : Ram} {i j words : Nat} {v : BitVec 32}

set_option maxHeartbeats 1800000 in
theorem eraseL (hi : i < 256) (hj : j < 2048)
    (nz : v ≠ 0) (bound : v.toNat ≤ 64*0x40000) (h : ChdirMasked x v y)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j) :
    SysTransition.History.Safe.Proof 3 y (fun z => z.pc = 0x204e00 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  have idx' := (h.keep 6 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,Direct.FsRecovery.Inode.bit_addr nz]
  obtain ⟨bm1,bm2⟩ := bitmapAddr_bounds (w := (v.toNat-1)/64) (by omega)
  obtain ⟨bb1,bb2⟩ := blkAddr_bounds hi hj
  obtain ⟨ib1,ib2⟩ := inodeAddr_bounds hi
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e26 rfl sameMx) with
    [SlotModel.FsRecovery.Inode.andMem64,h.rdi,Direct.FsRecovery.Inode.and_value,addr]
  · exact SlotModel.FsRecovery.Inode.bitmap (by omega)
  · exact protectedLow (by omega) (by omega)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e2e rfl sameMx) with
    [SlotModel.FsRecovery.Fork.storeImm32,base',idx',Direct.FsRecovery.Inode.slot_addr]
  · exact SlotModel.FsRecovery.Inode.slot hi hj
  · exact protectedLow (by omega) (by omega)
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ip204e39 rfl sameMx) 0x204e00
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

theorem clearEntryL (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (scan : KernelTables.RuntimeInode.Release.Scan words m i j start x.ram)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j)
    (r : ChdirRead x (inoBlk x.ram i j) y) :
    SysTransition.History.Safe.Proof (Direct.FsRecovery.Inode.releaseCost (inoBlk x.ram i j)) y
      (fun z => ChdirNext x words m i j start z ∧
        z.ram = SlotModel.FsRecovery.Inode.clearEntry x.ram i j) := by
  have keep := r.keep.mono (d := [1,7]) (by simp)
  by_cases zero : inoBlk x.ram i j = 0
  · rw [Direct.FsRecovery.Inode.releaseCost,ite_eq_left zero]
    apply AvoidCert.done
    refine ⟨⟨r.pc.trans (ite_eq_left zero),keep,?_⟩,?_⟩
    · rw [r.ram]; exact scan.skip hj zero
    · simpa only [SlotModel.FsRecovery.Inode.clearEntry,ite_eq_left zero] using r.ram
  · rw [Direct.FsRecovery.Inode.releaseCost,ite_eq_right zero]
    have bound := scan.inv.blk i j hi hj
    refine (chdirMask zero (r.pc.trans (ite_eq_right zero)) r.block).bind (k := 3) ?_
    intro z h
    have base' := (r.keep 0 (by decide) (by decide)).trans base
    have idx' := (r.keep 6 (by decide) (by decide)).trans idx
    apply (eraseL hi hj zero (by omega) h base' idx').weaken
    rintro t ⟨out,regs,ram⟩
    rw [r.ram] at ram
    refine ⟨⟨out,?_,?_⟩,?_⟩
    · rw [regs]; exact keep.trans h.keep
    · rw [ram]; exact scan.step hw hi hj zero
    · simpa only [SlotModel.FsRecovery.Inode.clearEntry,ite_eq_right zero] using ram

theorem walkL (hi : i < 256) (hw : words ≤ 0x40000)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (pc : x.pc = 0x204e0c)
    (idx : x.regs[6] = 0)
    (init : KernelTables.RuntimeInode.Release.Scan words m i 0 x.ram x.ram)
    (j : Nat) (hj : j ≤ 2048) :
    SysTransition.History.Safe.Proof (Direct.FsRecovery.Inode.scanCost m i j) x
      (fun t => ChdirProgress x words m i j t ∧
        t.ram = SlotModel.FsRecovery.Inode.walk x.ram i j) := by
  induction j with
  | zero => exact AvoidCert.done ⟨⟨pc,idx,.refl _ _,init⟩,rfl⟩
  | succ j ih =>
    have lt : j < 2048 := hj
    rw [Direct.FsRecovery.Inode.scanCost]
    apply (ih (by omega)).bind
    rintro y ⟨h,mem⟩
    have ip := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
    have base' := (h.keep 0 (by decide) (by decide)).trans base
    rw [← h.scan.suffix j (Nat.le_refl _) lt]
    apply (chdirRead hi lt ip base' h.idx).bind
    intro z hz
    apply (clearEntryL hi lt hw h.scan base' h.idx hz).bind
    rintro t ⟨ht,updated⟩
    have index := (ht.keep 6 (by decide) (by decide)).trans h.idx
    apply (chdirAdvance lt ht.pc index).weaken
    rintro u ⟨out,next,keep,ram⟩
    refine ⟨⟨out,next,h.keep.trans ?_,?_⟩,?_⟩
    · exact (ht.keep.mono (d := [1,6,7]) (by intro k hk; simp at hk ⊢; omega)).trans
        (keep.mono (by simp))
    · rw [ram]; exact ht.scan
    · rw [ram,updated,mem,SlotModel.FsRecovery.Inode.walk]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ChdirLow

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ChdirLow
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (cmp_eq4 ne_none jne4 dil_byte test_z)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem clearOldL {x : View} {o : Nat} (hoo : o < 256) (pc : x.pc = 0x204e47)
    (ax : x.regs[0] = BitVec.ofNat 64 (8296*o)) (dx : x.regs[2] = inodeAddr o) :
    SysTransition.History.Safe.Proof 4 x (fun y =>
      y.pc = 0x204e6a ∧ y.regs = x.regs ∧ y.ram = chdirClearRam x.ram o) := by
  have b := inodeAddr_bounds hoo
  have f8 := fieldAddr_toNat hoo (c := 8) (by decide)
  have f16 := fieldAddr_toNat hoo (c := 16) (by decide)
  have f40 := fieldAddr_toNat hoo (c := 40) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e47 rfl sameMx) with
    [ax,Direct.FsRecovery.Inode.size_ea]
  · exact (SlotModel.FsRecovery.Inode.inode hoo).sub 8 8 (by decide)
  · exact protectedLow (by omega) (by omega)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e52 rfl sameMx) with [dx]
  · exact SlotModel.FsRecovery.Inode.first hoo
  · exact protectedLow (by omega) (by omega)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e59 rfl sameMx) with
    [ax,SlotModel.FsRecovery.Fork.storeImm32,Direct.FsRecovery.Inode.mode_ea]
  · exact (SlotModel.FsRecovery.Inode.inode hoo).sub 16 4 (by decide)
  · exact protectedLow (by omega) (by omega)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e63 rfl sameMx) with
    [ax,SlotModel.FsRecovery.Inode.storeImm8,Direct.FsRecovery.Inode.name_ea]
  · exact (SlotModel.FsRecovery.Inode.inode hoo).sub 40 1 (by decide)
  · exact protectedLow (by omega) (by omega)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

theorem swapL {y z : View} {i : Fin 16} {n o : Nat} {u : BitVec 32}
    (h : AtChdirPerm y.ram n u (entryAddr i) z) (yes : FsRun.Resolve.curSearch y.ram n u)
    (hn : n < 256) (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) :
    SysTransition.History.Safe.Proof 4 z (fun w => ChdirSwapped y.ram i n o w ∧
      w.regs[15] = z.regs[15]) := by
  obtain ⟨zp,zr,zf,zm⟩ := z
  obtain ⟨pc,sp,_,cx,dx,bx,ram,jump⟩ := h
  dsimp only at pc sp cx dx bx ram jump
  subst ram
  simp only [yes,decide_true,Bool.not_true] at jump
  have ho' : memLoad y.ram (entryAddr i + 724#64) 32 = BitVec.ofNat 32 o := ho
  have b := inodeAddr_bounds hn
  have f := fieldAddr_toNat hn (c := 32) (by decide)
  apply AvoidCert.atPc pc
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204db5 rfl sameMx) 0x204d4f
    0x204db7 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz => exact absurd (hz.symm.trans jump) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204db7 rfl sameMx) with [sp,bx,ho']
  · exact SlotModel.ProcessRun.proc_input i (off := 724) (n := 4) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dbd rfl sameMx) with
    [sp,dx,SlotModel.FsRecovery.Fork.incMem32,Direct.Form.inc_value,
      Direct.FsRecovery.Inode.refs_ea]
  · exact (SlotModel.FsRecovery.Inode.inode hn).sub 32 4 (by decide)
  · exact protectedLow (by omega) (by omega)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dc3 rfl sameMx) with
    [sp,bx,cx,zext32_low]
  · exact SlotModel.ProcessRun.proc_write i (off := 724) (n := 4) (by decide)
  · exact protectedCwd i _
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_⟩,?_⟩
  · simp [sp]
  · simp
  · rfl
  · simp

theorem dropL {R : Ram} {i : Fin 16} {n o : Nat} {w : View} (hoo : o < 256)
    (h : ChdirSwapped R i n o w) :
    SysTransition.History.Safe.Proof 4 w (fun v => ChdirFront R i n o v ∧
      v.regs[15] = w.regs[15]) := by
  obtain ⟨wp,wr,wf,wm⟩ := w
  obtain ⟨pc,sp,si,ram⟩ := h
  dsimp only at pc sp si ram
  subst ram
  have b := inodeAddr_bounds hoo
  have f := fieldAddr_toNat hoo (c := 32) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dc9 rfl sameMx) with
    [sp,si,Direct.Form.mulImm32,Direct.Form.mul_value,FsRun.Open.Mode.scale hoo]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dd0 rfl sameMx) with
    [sp,Direct.FsRecovery.Inode.refs_ea]
  · exact ((SlotModel.FsRecovery.Inode.inode hoo).sub 32 4 (by decide)).mono
      fun _ => Workspace.input
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dd6 rfl sameMx) with
    [sp,Direct.RandomRun.dec32,Direct.RandomRun.dec_value,zext32_low]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dd8 rfl sameMx) with
    [sp,Direct.FsRecovery.Inode.refs_ea,zext32_low]
  · exact (SlotModel.FsRecovery.Inode.inode hoo).sub 32 4 (by decide)
  · exact protectedLow (by omega) (by omega)
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [sp]
  · simp
  · first
      | (simp [inoRefs]; done)
      | (simp; done)
      | (simp; rfl)
  · simp [si]
  · rfl
  · simp

theorem frontL {y z : View} {i : Fin 16} {n o : Nat} {u : BitVec 32}
    (h : AtChdirPerm y.ram n u (entryAddr i) z) (yes : FsRun.Resolve.curSearch y.ram n u)
    (hn : n < 256) (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o)
    (hoo : o < 256) :
    SysTransition.History.Safe.Proof (4+4) z (fun v => ChdirFront y.ram i n o v ∧
      v.regs[15] = z.regs[15]) :=
  (swapL h yes hn ho).bind fun _ hw =>
    (dropL hoo hw.1).weaken fun _ hv => ⟨hv.1,hv.2.trans hw.2⟩

theorem keepZeroL {rs : Direct.ProcessRun.Regs} {y z : View} {i : Fin 16} {n o : Nat}
    {u : BitVec 32} (h0 : ChdirBack rs y) (h : AtChdirPerm y.ram n u (entryAddr i) z)
    (yes : FsRun.Resolve.curSearch y.ram n u) (hn : n < 256)
    (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) (hoo : o < 256)
    (zero : o = 0) :
    SysTransition.History.Safe.Proof ((4+4)+(2+(2+4))) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧
        v.ram = chdirStoreRam y.ram i n o ∧ v.regs[15] = z.regs[15]) := by
  have frS : ChdirFrame rs (chdirStoreRam y.ram i n o) :=
    (ChdirFrame.ofBack h0).of (chdirStoreRam_same y.ram i hn hoo)
  apply (frontL h yes hn ho hoo).bind
  rintro w ⟨hw,w15⟩
  apply (chdirTestOld hoo hw.pc hw.si).bind
  rintro x1 ⟨pc1,regs1,ram1⟩
  have m1 : x1.ram = chdirStoreRam y.ram i n o := ram1.trans hw.ram
  have fr1 : ChdirFrame rs x1.ram := by rw [m1]; exact frS
  have r1 : x1.regs[15] = z.regs[15] := by rw [regs1]; exact w15
  refine (chdirFinishS (pc1.trans (ite_eq_left zero)) (by rw [regs1]; exact hw.sp) fr1).weaken
    fun t ⟨v,hv,hr,hm,h15⟩ => ⟨v,hv,hr,hm.trans m1,h15.trans r1⟩

theorem keepUnusedL {rs : Direct.ProcessRun.Regs} {y z : View} {i : Fin 16} {n o : Nat}
    {u : BitVec 32} (h0 : ChdirBack rs y) (h : AtChdirPerm y.ram n u (entryAddr i) z)
    (yes : FsRun.Resolve.curSearch y.ram n u) (hn : n < 256)
    (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) (hoo : o < 256)
    (nz : o ≠ 0) (unused : inoId (chdirStoreRam y.ram i n o) o = 0) :
    SysTransition.History.Safe.Proof ((4+4)+(2+(3+(2+4)))) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧
        v.ram = chdirStoreRam y.ram i n o ∧ v.regs[15] = z.regs[15]) := by
  have frS : ChdirFrame rs (chdirStoreRam y.ram i n o) :=
    (ChdirFrame.ofBack h0).of (chdirStoreRam_same y.ram i hn hoo)
  apply (frontL h yes hn ho hoo).bind
  rintro w ⟨hw,w15⟩
  apply (chdirTestOld hoo hw.pc hw.si).bind
  rintro x1 ⟨pc1,regs1,ram1⟩
  have ax1 : x1.regs[0] = BitVec.ofNat 64 (8296*o) := by rw [regs1]; exact hw.ax
  have sp1 : x1.regs[4] = 0x123ff00 := by rw [regs1]; exact hw.sp
  have m1 : x1.ram = chdirStoreRam y.ram i n o := ram1.trans hw.ram
  have r1 : x1.regs[15] = z.regs[15] := by rw [regs1]; exact w15
  apply (chdirTestUsed hoo (pc1.trans (ite_eq_right nz)) ax1).bind
  rintro x2 ⟨pc2,_,keep2,ram2⟩
  rw [m1] at pc2
  have m2 := ram2.trans m1
  have sp2 := (keep2 4 (by decide) (by decide)).trans sp1
  have r2 := (keep2 15 (by decide) (by decide)).trans r1
  have fr2 : ChdirFrame rs x2.ram := by rw [m2]; exact frS
  refine (chdirFinishS (pc2.trans (ite_eq_left unused)) sp2 fr2).weaken
    fun t ⟨v,hv,hr,hm,h15⟩ => ⟨v,hv,hr,hm.trans m2,h15.trans r2⟩

theorem keepHeldL {rs : Direct.ProcessRun.Regs} {y z : View} {i : Fin 16} {n o : Nat}
    {u : BitVec 32} (h0 : ChdirBack rs y) (h : AtChdirPerm y.ram n u (entryAddr i) z)
    (yes : FsRun.Resolve.curSearch y.ram n u) (hn : n < 256)
    (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) (hoo : o < 256)
    (nz : o ≠ 0) (used : inoId (chdirStoreRam y.ram i n o) o ≠ 0)
    (held : inoRefs (chdirStoreRam y.ram i n o) o |||
      inoNlink (chdirStoreRam y.ram i n o) o ≠ 0) :
    SysTransition.History.Safe.Proof ((4+4)+(2+(3+(2+(2+4))))) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧
        v.ram = chdirStoreRam y.ram i n o ∧ v.regs[15] = z.regs[15]) := by
  rw [chdirStoreRam_refs] at held
  have frS : ChdirFrame rs (chdirStoreRam y.ram i n o) :=
    (ChdirFrame.ofBack h0).of (chdirStoreRam_same y.ram i hn hoo)
  apply (frontL h yes hn ho hoo).bind
  rintro w ⟨hw,w15⟩
  apply (chdirTestOld hoo hw.pc hw.si).bind
  rintro x1 ⟨pc1,regs1,ram1⟩
  have ax1 : x1.regs[0] = BitVec.ofNat 64 (8296*o) := by rw [regs1]; exact hw.ax
  have cx1 : x1.regs[1] = (inoRefs (chdirIncRam y.ram i n) o - 1).setWidth 64 := by
    rw [regs1]; exact hw.cx
  have sp1 : x1.regs[4] = 0x123ff00 := by rw [regs1]; exact hw.sp
  have m1 : x1.ram = chdirStoreRam y.ram i n o := ram1.trans hw.ram
  have r1 : x1.regs[15] = z.regs[15] := by rw [regs1]; exact w15
  apply (chdirTestUsed hoo (pc1.trans (ite_eq_right nz)) ax1).bind
  rintro x2 ⟨pc2,_,keep2,ram2⟩
  rw [m1] at pc2
  have m2 := ram2.trans m1
  have ax2 := (keep2 0 (by decide) (by decide)).trans ax1
  have cx2 := (keep2 1 (by decide) (by decide)).trans cx1
  have sp2 := (keep2 4 (by decide) (by decide)).trans sp1
  have r2 := (keep2 15 (by decide) (by decide)).trans r1
  apply (chdirTestHeld hoo (pc2.trans (ite_eq_right used)) ax2 cx2).bind
  rintro x3 ⟨pc3,keep3,ram3⟩
  rw [m2] at pc3
  have m3 := ram3.trans m2
  have sp3 := (keep3 4 (by decide) (by decide)).trans sp2
  have r3 := (keep3 15 (by decide) (by decide)).trans r2
  have fr3 : ChdirFrame rs x3.ram := by rw [m3]; exact frS
  refine (chdirFinishS (pc3.trans (ite_eq_right held)) sp3 fr3).weaken
    fun t ⟨v,hv,hr,hm,h15⟩ => ⟨v,hv,hr,hm.trans m3,h15.trans r3⟩

theorem freeOldL {rs : Direct.ProcessRun.Regs} {y z : View} {i : Fin 16}
    {n o words : Nat} {u : BitVec 32} (h0 : ChdirBack rs y)
    (h : AtChdirPerm y.ram n u (entryAddr i) z)
    (yes : FsRun.Resolve.curSearch y.ram n u) (hn : n < 256)
    (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) (hoo : o < 256)
    (nz : o ≠ 0) (used : inoId (chdirStoreRam y.ram i n o) o ≠ 0)
    (free : inoRefs (chdirStoreRam y.ram i n o) o |||
      inoNlink (chdirStoreRam y.ram i n o) o = 0)
    (inv : RamfsInv words (chdirStoreRam y.ram i n o)) (hw : words ≤ 0x40000) :
    SysTransition.History.Safe.Proof
      ((4+4)+(2+(3+(2+(2+(Direct.FsRecovery.Inode.scanCost (chdirStoreRam y.ram i n o) o 2048
        +(4+(2+4)))))))) z
      (fun w => ∃ v, ChdirReturned rs v w ∧ v.regs[0] = 0 ∧
        v.ram = chdirClearRam
          (SlotModel.FsRecovery.Inode.walk (chdirStoreRam y.ram i n o) o 2048) o ∧
        v.regs[15] = z.regs[15]) := by
  rw [chdirStoreRam_refs] at free
  have frS : ChdirFrame rs (chdirStoreRam y.ram i n o) :=
    (ChdirFrame.ofBack h0).of (chdirStoreRam_same y.ram i hn hoo)
  apply (frontL h yes hn ho hoo).bind
  rintro w ⟨hw',w15⟩
  apply (chdirTestOld hoo hw'.pc hw'.si).bind
  rintro x1 ⟨pc1,regs1,ram1⟩
  have ax1 : x1.regs[0] = BitVec.ofNat 64 (8296*o) := by rw [regs1]; exact hw'.ax
  have cx1 : x1.regs[1] = (inoRefs (chdirIncRam y.ram i n) o - 1).setWidth 64 := by
    rw [regs1]; exact hw'.cx
  have sp1 : x1.regs[4] = 0x123ff00 := by rw [regs1]; exact hw'.sp
  have m1 : x1.ram = chdirStoreRam y.ram i n o := ram1.trans hw'.ram
  have r1 : x1.regs[15] = z.regs[15] := by rw [regs1]; exact w15
  apply (chdirTestUsed hoo (pc1.trans (ite_eq_right nz)) ax1).bind
  rintro x2 ⟨pc2,dx2,keep2,ram2⟩
  rw [m1] at pc2
  have m2 := ram2.trans m1
  have ax2 := (keep2 0 (by decide) (by decide)).trans ax1
  have cx2 := (keep2 1 (by decide) (by decide)).trans cx1
  have sp2 := (keep2 4 (by decide) (by decide)).trans sp1
  have r2 := (keep2 15 (by decide) (by decide)).trans r1
  apply (chdirTestHeld hoo (pc2.trans (ite_eq_right used)) ax2 cx2).bind
  rintro x3 ⟨pc3,keep3,ram3⟩
  rw [m2] at pc3
  have m3 := ram3.trans m2
  have ax3 := (keep3 0 (by decide) (by decide)).trans ax2
  have dx3 := (keep3 2 (by decide) (by decide)).trans dx2
  have sp3 := (keep3 4 (by decide) (by decide)).trans sp2
  have r3 := (keep3 15 (by decide) (by decide)).trans r2
  apply (chdirBeginFree (pc3.trans (ite_eq_left free))).bind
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
  apply (walkL (x := x4) (m := chdirStoreRam y.ram i n o) hoo hw ax4 pc4 idx4 init
    2048 (by decide)).bind
  rintro t ⟨ht,tram⟩
  have tpc : t.pc = 0x204e47 := ht.pc
  have axt := (ht.keep 0 (by decide) (by decide)).trans ax4
  have dxt := (ht.keep 2 (by decide) (by decide)).trans dx4
  have spt := (ht.keep 4 (by decide) (by decide)).trans sp4
  have rt := (ht.keep 15 (by decide) (by decide)).trans r4
  have frT : ChdirFrame rs t.ram := fr4.of (chdirWalk_same hoo ht.scan)
  apply (clearOldL hoo tpc axt dxt).bind
  rintro x5 ⟨pc5,regs5,ram5⟩
  have fr5 : ChdirFrame rs x5.ram := by rw [ram5]; exact frT.of (chdirClearRam_same t.ram hoo)
  have r5 : x5.regs[15] = z.regs[15] := by rw [regs5]; exact rt
  refine (chdirFinishS pc5 (by rw [regs5]; exact spt) fr5).weaken
    fun s ⟨v,hv,hr,hm,h15⟩ => ⟨v,hv,hr,by rw [hm,ram5,tram,m4],h15.trans r5⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ChdirLow

namespace Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem protectedCwd (i : Fin 16) (v : BitVec 32) :
    Avoids SysTransition.Driver.Protected (Write.store (fieldAddr i 724) v).journal := by
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  exact SysTransition.Driver.protectedStore (SlotModel.ProcessRun.protectedCwd i v)
    (by omega) (.inl (by omega))

theorem ChdirLow.protectedLow {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x629300) :
    Avoids SysTransition.Driver.Protected (Write.store a v).journal :=
  SysTransition.Driver.protectedStore (SlotModel.ProcessRun.ChdirLow.protectedLow lo hi)
    (by omega) (.inl (by omega))

end Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked Safe.routeChdir
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked Safe.tail2084ec
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirDenied
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirPush
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirLeas
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirMoves
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirCall1
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirCallStep
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirArgs
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirEnter
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirUnwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirUnwindAt
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirErr
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirNoEntS
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirNotDirS
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirToPermS
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirNoSearchS
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirUnwindAtRam
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirFinishS
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirTestOld
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirTestUsed
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirTestHeld
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirBeginFree
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirRead
set_option maxHeartbeats 1800000 in
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirMask
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked chdirAdvance
set_option maxHeartbeats 1800000 in
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.eraseL
set_option maxHeartbeats 1800000 in
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.clearEntryL
set_option maxHeartbeats 1800000 in
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.walkL
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.clearOldL
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.swapL
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.dropL
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.frontL
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.keepZeroL
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.keepUnusedL
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.keepHeldL
set_option maxHeartbeats 1800000 in
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessRun
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked ChdirLow.freeOldL

namespace Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem protectedCwd (i : Fin 16) (v : BitVec 32) :
    Avoids SysTransition.Driver.Framed.Protected (Write.store (fieldAddr i 724) v).journal := by
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  exact SysTransition.Driver.Framed.protect
    (Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked.protectedCwd i v)
    (by omega) (.inl ⟨by omega,by omega⟩)

theorem ChdirLow.protectedLow {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x629300) :
    Avoids SysTransition.Driver.Framed.Protected (Write.store a v).journal :=
  SysTransition.Driver.Framed.protect
    (Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked.ChdirLow.protectedLow lo hi)
    (by omega) (.inl ⟨by omega,by omega⟩)

end Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed Safe.routeChdir
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed Safe.tail2084ec
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirDenied
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirPush
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirLeas
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirMoves
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirCall1
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirCallStep
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirArgs
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirEnter
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirUnwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirUnwindAt
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirErr
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirNoEntS
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirNotDirS
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirToPermS
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirNoSearchS
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirUnwindAtRam
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirFinishS
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirTestOld
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirTestUsed
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirTestHeld
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirBeginFree
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirRead
set_option maxHeartbeats 1800000 in
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirMask
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed chdirAdvance
set_option maxHeartbeats 1800000 in
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.eraseL
set_option maxHeartbeats 1800000 in
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.clearEntryL
set_option maxHeartbeats 1800000 in
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.walkL
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.clearOldL
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.swapL
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.dropL
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.frontL
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.keepZeroL
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.keepUnusedL
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.keepHeldL
set_option maxHeartbeats 1800000 in
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ChdirReplay.Checked
  Kernel.Proofs.Direct.SlotModel.ChdirReplay.Framed ChdirLow.freeOldL

namespace Kernel.Proofs.Direct.SlotModel.ChdirReplay
open X86Proofs
open X86 X86.Helpers X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

variable [Kernel.Proofs.NetworkConfig]

theorem chdirClosedF (o : Origin s j i ip x) (nr : regRax (s j).cpu = 16)
    (cap : field (s j) i lm.procFsCapOff = 0) :
    SysTransition.Driver.Framed.Safe.Proof (162 + ((9 + 10) + (2 + (4 + 14)))) x
      (SysTransition.Answer i x 0xfffffffffffffff3) := by
  apply AvoidCert.bind (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num : number y = 16 := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x2084ec (number y) 10 :=
    num.symm ▸ Framed.Safe.routeChdir
  apply AvoidCert.bind
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply AvoidCert.bind (Framed.Safe.tail2084ec h.pc (h.toArgs.toHeld.stack f.toCaller))
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have ram : u.ram = SysTransition.pushed y := mem.trans h.mem
  have word : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [ram,← f.spAt]
    exact f.toCaller.returnWord
  have capWord : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
    rw [ram]
    exact (fr.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 708) (by decide)).trans (congrArg UInt32.toBitVec cap))
  apply AvoidCert.bind (AvoidCert.atPc pc
    (Framed.chdirDenied u.regs u.flags u.ram ((keep 7 (by decide) (by decide)).trans f.proc)
      sp word capWord))
  intro v d
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  have rej : SysTransition.Rejected y 0x200cae 0xfffffffffffffff3 v := by
    refine ⟨d.pc,d.value,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),same,
      d.memory.trans ram⟩
    rw [d.sp,f.spAt]
    rfl
  exact FsRun.VisitMkdir.Framed.Safe.Rejected.answer rej f o (by decide)

end Kernel.Proofs.Direct.SlotModel.ChdirReplay
