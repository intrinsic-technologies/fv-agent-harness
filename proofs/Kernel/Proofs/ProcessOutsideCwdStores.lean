import Kernel.Proofs.ProcessOutsideCwdChange
import Kernel.Proofs.ProcessOutReleaseFrame

namespace Kernel.Proofs.Direct.ProcessOutside.Cwd.Change
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.ProcessRun
open SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre (cmp_eq4 ne_none jne4 dil_byte test_z)
open Kernel.Proofs.Direct.FsRecovery.Inode
open Kernel.Proofs.KernelTables.RuntimeInode.Release
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option pp.structureInstances false

abbrev Protected := Release.Protect SlotModel.SysTransition.Driver.Framed.Protected
abbrev Proof (r : Ram) := AvoidCert (Protected r) NetRun.Pid.Checked

theorem lower (r : Ram) {n : Nat} {x : View} {Q : View → Prop}
    (cert : Save.Safe.Proof n x Q) : Proof r n x Q := by
  apply cert.mono
  rintro p (old|fresh)
  · exact .inl old
  have h := fresh.area
  unfold Window at h
  exact .inr (.inr ⟨by omega,by omega⟩)

variable {r : Ram} {a : Addr} {width : Nat} {val : BitVec width}

private theorem protectLow (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + width/8 ≤ 0x629300)
    (sep : ∀ p, Window a.toNat (width/8) p → ¬ Release.Stable r p) :
    Avoids (Protected r) (Write.store a val).journal := by
  have old := SlotModel.ChdirReplay.Framed.ChdirLow.protectedLow (v := val) lo hi
  have new : Avoids (Release.Stable r) (Write.store a val).journal :=
    .store old.1 sep (by omega)
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (new.2 p b mem)⟩

theorem refApart {j : Nat} (hj : j < 256) {p : Addr} (hp : Release.Stable r p) :
    ¬ Window ((inodeAddr j).toNat + 32) 4 p := by
  obtain ⟨i,hi,h⟩ := hp
  by_cases eq : i = j
  · subst i
    rcases h with h | ⟨_,h|h⟩ <;> unfold Window at h ⊢ <;> omega
  have := inodeAddr_apart hi hj eq
  rcases h with h | ⟨_,h|h⟩ <;> unfold Window at h ⊢ <;> omega

theorem refStore {j : Nat} (hj : j < 256) {v : BitVec 32} :
    Avoids (Protected r) (Write.store (inodeAddr j + 32) v).journal := by
  have := inodeAddr_bounds hj
  have off : (inodeAddr j + 32).toNat = (inodeAddr j).toNat + 32 := fieldAddr_toNat hj (c := 32) (by decide)
  apply protectLow (by omega) (by omega)
  intro p hp here
  apply refApart hj here
  unfold Window at hp ⊢
  omega

theorem releaseStore {i : Nat} (hi : i < 256) (nz : i ≠ 0) (zero : inoNlink r i = 0)
    (lo : (inodeAddr i).toNat ≤ a.toNat)
    (hi' : a.toNat + width/8 ≤ (inodeAddr i).toNat + 8296)
    (off : a.toNat + width/8 ≤ (inodeAddr i).toNat + 28 ∨
      (inodeAddr i).toNat + 32 ≤ a.toNat) :
    Avoids (Protected r) (Write.store a val).journal := by
  have := inodeAddr_bounds hi
  apply protectLow (by omega) (by omega)
  rintro p hp ⟨j,hj,h⟩
  by_cases eq : i = j
  · subst j
    rcases h with h | ⟨root|linked,_⟩
    · unfold Window at hp h
      omega
    · exact nz root
    · exact linked zero
  have := inodeAddr_apart hi hj eq
  rcases h with h | ⟨_,h|h⟩ <;> unfold Window at hp h <;> omega

theorem cwdStore (i : Fin 16) (v : BitVec 32) :
    Avoids (Protected r) (Write.store (fieldAddr i 724) v).journal := by
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  apply Avoids.mono (Save.protect (SlotModel.ChdirReplay.Framed.protectedCwd i v)
    (by omega) (.inl ⟨by omega,by omega⟩))
  rintro p (old|fresh)
  · exact .inl old
  have h := fresh.area
  unfold Window at h
  exact .inr (.inr ⟨by omega,by omega⟩)

theorem storedFrame (m : Ram) (i : Fin 16) {n o : Nat} (hn : n < 256) (ho : o < 256) :
    Frame (Release.Stable m) m (chdirStoreRam m i n o) := by
  apply (SlotModel.FsRun.Paths.chdirStoreKeep_frame m i hn ho).mono
  intro p hp
  have area := hp.area
  have := i.isLt
  exact ⟨by unfold Window at area ⊢; omega,refApart hn hp,refApart ho hp⟩

theorem orRight {x y : BitVec 32} (h : x ||| y = 0) : y = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  have bit := congrArg (fun v : BitVec 32 => v.getLsbD k) h
  simp [BitVec.getLsbD_or, Bool.or_eq_false_iff] at bit ⊢
  exact bit.2

variable {anchor : Ram}

variable {x y : View} {m start : Ram} {i j words : Nat} {v : BitVec 32}

set_option maxHeartbeats 1800000 in
theorem eraseL (unroot : i ≠ 0) (gone : inoNlink anchor i = 0)
    (hi : i < 256) (hj : j < 2048)
    (nz : v ≠ 0) (bound : v.toNat ≤ 64*0x40000) (h : ChdirMasked x v y)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j) :
    Proof anchor 3 y (fun z => z.pc = 0x204e00 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  have idx' := (h.keep 6 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,Direct.FsRecovery.Inode.bit_addr nz]
  obtain ⟨bm1,bm2⟩ := bitmapAddr_bounds (w := (v.toNat-1)/64) (by omega)
  obtain ⟨bb1,bb2⟩ := blkAddr_bounds hi hj
  obtain ⟨ib1,ib2⟩ := inodeAddr_bounds hi
  apply AvoidCert.atPc h.pc
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204e26 rfl sameMx rfl) with
    [SlotModel.FsRecovery.Inode.andMem64,h.rdi,Direct.FsRecovery.Inode.and_value,addr]
  · exact SlotModel.FsRecovery.Inode.bitmap (by omega)
  · apply protectLow (by omega) (by omega)
    intro p hp st
    have area := st.area
    unfold Window at hp area
    omega
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204e2e rfl sameMx rfl) with
    [SlotModel.FsRecovery.Fork.storeImm32,base',idx',Direct.FsRecovery.Inode.slot_addr]
  · exact SlotModel.FsRecovery.Inode.slot hi hj
  · exact releaseStore hi unroot gone (by omega) (by omega) (by omega)
  refine AvoidCert.jump (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204e39 rfl sameMx rfl) 0x204e00
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

theorem clearEntryL (unroot : i ≠ 0) (gone : inoNlink anchor i = 0)
    (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (scan : KernelTables.RuntimeInode.Release.Scan words m i j start x.ram)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j)
    (r : ChdirRead x (inoBlk x.ram i j) y) :
    Proof anchor (Direct.FsRecovery.Inode.releaseCost (inoBlk x.ram i j)) y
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
    refine (lower anchor (Change.chdirMask zero (r.pc.trans (ite_eq_right zero)) r.block)).bind (k := 3) ?_
    intro z h
    have base' := (r.keep 0 (by decide) (by decide)).trans base
    have idx' := (r.keep 6 (by decide) (by decide)).trans idx
    apply (eraseL unroot gone hi hj zero (by omega) h base' idx').weaken
    rintro t ⟨out,regs,ram⟩
    rw [r.ram] at ram
    refine ⟨⟨out,?_,?_⟩,?_⟩
    · rw [regs]; exact keep.trans h.keep
    · rw [ram]; exact scan.step hw hi hj zero
    · simpa only [SlotModel.FsRecovery.Inode.clearEntry,ite_eq_right zero] using ram

theorem walkL (unroot : i ≠ 0) (gone : inoNlink anchor i = 0) (hi : i < 256) (hw : words ≤ 0x40000)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (pc : x.pc = 0x204e0c)
    (idx : x.regs[6] = 0)
    (init : KernelTables.RuntimeInode.Release.Scan words m i 0 x.ram x.ram)
    (j : Nat) (hj : j ≤ 2048) :
    Proof anchor (Direct.FsRecovery.Inode.scanCost m i j) x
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
    apply (lower anchor (Change.chdirRead hi lt ip base' h.idx)).bind
    intro z hz
    apply (clearEntryL unroot gone hi lt hw h.scan base' h.idx hz).bind
    rintro t ⟨ht,updated⟩
    have index := (ht.keep 6 (by decide) (by decide)).trans h.idx
    apply (lower anchor (Change.chdirAdvance lt ht.pc index)).weaken
    rintro u ⟨out,next,keep,ram⟩
    refine ⟨⟨out,next,h.keep.trans ?_,?_⟩,?_⟩
    · exact (ht.keep.mono (d := [1,6,7]) (by intro k hk; simp at hk ⊢; omega)).trans
        (keep.mono (by simp))
    · rw [ram]; exact ht.scan
    · rw [ram,updated,mem,SlotModel.FsRecovery.Inode.walk]

theorem clearOldL {x : View} {o : Nat} (unroot : o ≠ 0) (gone : inoNlink anchor o = 0)
    (hoo : o < 256) (pc : x.pc = 0x204e47)
    (ax : x.regs[0] = BitVec.ofNat 64 (8296*o)) (dx : x.regs[2] = inodeAddr o) :
    Proof anchor 4 x (fun y =>
      y.pc = 0x204e6a ∧ y.regs = x.regs ∧ y.ram = chdirClearRam x.ram o) := by
  have b := inodeAddr_bounds hoo
  have f8 := fieldAddr_toNat hoo (c := 8) (by decide)
  have f16 := fieldAddr_toNat hoo (c := 16) (by decide)
  have f40 := fieldAddr_toNat hoo (c := 40) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204e47 rfl sameMx rfl) with
    [ax,Direct.FsRecovery.Inode.size_ea]
  · exact (SlotModel.FsRecovery.Inode.inode hoo).sub 8 8 (by decide)
  · exact releaseStore hoo unroot gone (by omega) (by omega) (by omega)
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204e52 rfl sameMx rfl) with [dx]
  · exact SlotModel.FsRecovery.Inode.first hoo
  · exact releaseStore hoo unroot gone (by omega) (by omega) (by omega)
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204e59 rfl sameMx rfl) with
    [ax,SlotModel.FsRecovery.Fork.storeImm32,Direct.FsRecovery.Inode.mode_ea]
  · exact (SlotModel.FsRecovery.Inode.inode hoo).sub 16 4 (by decide)
  · exact releaseStore hoo unroot gone (by omega) (by omega) (by omega)
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204e63 rfl sameMx rfl) with
    [ax,SlotModel.FsRecovery.Inode.storeImm8,Direct.FsRecovery.Inode.name_ea]
  · exact (SlotModel.FsRecovery.Inode.inode hoo).sub 40 1 (by decide)
  · exact releaseStore hoo unroot gone (by omega) (by omega) (by omega)
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

theorem swapL {y z : View} {i : Fin 16} {n o : Nat} {u : BitVec 32}
    (h : AtChdirPerm y.ram n u (entryAddr i) z) (yes : SlotModel.FsRun.Resolve.curSearch y.ram n u)
    (hn : n < 256) (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o) :
    Proof anchor 4 z (fun w => ChdirSwapped y.ram i n o w ∧
      w.regs[15] = z.regs[15]) := by
  obtain ⟨zp,zr,zf,zm⟩ := z
  obtain ⟨pc,sp,_,cx,dx,bx,ram,jump⟩ := h
  dsimp only at pc sp cx dx bx ram jump
  subst ram
  simp only [yes,decide_true,Bool.not_true] at jump
  have ho' : memLoad y.ram (entryAddr i + 724#64) 32 = BitVec.ofNat 32 o := ho
  apply AvoidCert.atPc pc
  refine AvoidCert.jcc (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204db5 rfl sameMx rfl) 0x204d4f
    0x204db7 (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz => exact absurd (hz.symm.trans jump) (by decide)
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204db7 rfl sameMx rfl) with [sp,bx,ho']
  · exact SlotModel.ProcessRun.proc_input i (off := 724) (n := 4) (by decide)
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204dbd rfl sameMx rfl) with
    [sp,dx,SlotModel.FsRecovery.Fork.incMem32,Direct.Form.inc_value,
      Direct.FsRecovery.Inode.refs_ea]
  · exact (SlotModel.FsRecovery.Inode.inode hn).sub 32 4 (by decide)
  · exact refStore hn
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204dc3 rfl sameMx rfl) with
    [sp,bx,cx,zext32_low]
  · exact SlotModel.ProcessRun.proc_write i (off := 724) (n := 4) (by decide)
  · exact cwdStore i _
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_⟩,?_⟩
  · simp [sp]
  · simp
  · rfl
  · simp

theorem dropL {R : Ram} {i : Fin 16} {n o : Nat} {w : View} (hoo : o < 256)
    (h : ChdirSwapped R i n o w) :
    Proof anchor 4 w (fun v => ChdirFront R i n o v ∧
      v.regs[15] = w.regs[15]) := by
  obtain ⟨wp,wr,wf,wm⟩ := w
  obtain ⟨pc,sp,si,ram⟩ := h
  dsimp only at pc sp si ram
  subst ram
  apply AvoidCert.atPc pc
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204dc9 rfl sameMx rfl) with
    [sp,si,Direct.Form.mulImm32,Direct.Form.mul_value,SlotModel.FsRun.Open.Mode.scale hoo]
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204dd0 rfl sameMx rfl) with
    [sp,Direct.FsRecovery.Inode.refs_ea]
  · exact ((SlotModel.FsRecovery.Inode.inode hoo).sub 32 4 (by decide)).mono
      fun _ => SlotModel.Workspace.input
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204dd6 rfl sameMx rfl) with
    [sp,Direct.RandomRun.dec32,Direct.RandomRun.dec_value,zext32_low]
  slot_avoid_step (NetRun.Pid.stamp _ _ SlotModel.ProcessRun.ip204dd8 rfl sameMx rfl) with
    [sp,Direct.FsRecovery.Inode.refs_ea,zext32_low]
  · exact (SlotModel.FsRecovery.Inode.inode hoo).sub 32 4 (by decide)
  · exact refStore hoo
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
    (h : AtChdirPerm y.ram n u (entryAddr i) z) (yes : SlotModel.FsRun.Resolve.curSearch y.ram n u)
    (hn : n < 256) (ho : memLoad y.ram (fieldAddr i 724) 32 = BitVec.ofNat 32 o)
    (hoo : o < 256) :
    Proof anchor (4+4) z (fun v => ChdirFront y.ram i n o v ∧
      v.regs[15] = z.regs[15]) :=
  (swapL (anchor := anchor) h yes hn ho).bind fun _ hw =>
    (dropL hoo hw.1).weaken fun _ hv => ⟨hv.1,hv.2.trans hw.2⟩

end Kernel.Proofs.Direct.ProcessOutside.Cwd.Change
