import Kernel.Proofs.ProcessOutOpenBytesGuard

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (Widen)
open SlotModel.FsRecovery.Close (ReleaseAll)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev kept := Widen Bytes.Journal
abbrev Cert := Registry.PC.Avoid.OtherCert kept

def ExceptSlot (i : Nat) (p : Addr) : Prop :=
  Widen ReleaseAll p ∨ ∃ j, j < 256 ∧ j ≠ i ∧ Data j p

abbrev ScanCert (i : Nat) := Registry.PC.Avoid.OtherCert (ExceptSlot i)

theorem inp {i : Nat} (p : Addr) (h : ExceptSlot i p) : Inputs p := by
  rcases h with old | ⟨j,hj,_,field⟩
  · exact SlotModel.FsRun.SysOpen.release_input p old
  exact field.input hj

theorem sub {i : Nat} (p : Addr) (h : ExceptSlot i p) : kept p := by
  rcases h with old | ⟨j,hj,_,field⟩
  · exact Bytes.widen p (Bytes.subset p old)
  exact .inl (.inr ⟨j,hj,field⟩)

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  refine Bytes.guardStore (Registry.PC.PhysicalJournal.above lo hi) (by omega) ?_
  intro q win data
  have := data.bounds
  unfold Window at win
  omega

theorem truncStore {a : Addr} {n i : Nat} {v : BitVec n} (hi : i < 256)
    (addr : 0x429300 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x629300 ∨
      (inodeAddr i).toNat ≤ a.toNat ∧ a.toNat + n/8 ≤ (inodeAddr i).toNat + 8296) :
    Avoids (ExceptSlot i) (Write.store a v).journal := by
  have ib := inodeAddr_bounds hi
  have prev := Registry.PC.PhysicalJournal.openStore (a := a) (v := v) (by omega) (by omega)
  have rest : Avoids (fun p => ∃ j, j < 256 ∧ j ≠ i ∧ Data j p)
      (Write.store a v).journal := by
    refine .store prev.1 ?_ (by omega)
    rintro p win ⟨j,hj,ne,field⟩
    have sep := inodeAddr_apart hj hi ne
    have jb := inodeAddr_bounds hj
    have loc := field.inside
    unfold Window at win loc
    omega
  refine ⟨prev.1,?_⟩
  rintro q b mem (old | other)
  · exact prev.2 q b mem (SlotModel.FsRun.SysOpen.widen_kept q old)
  exact rest.2 q b mem other

leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Truncate.entry
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Truncate.read
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Truncate.mask
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Truncate.advance
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Truncate.leave
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Cut.call
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Cut.back
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Route.choose
leaf_journal_in Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal SlotModel.FsRun.Open.Rollback.back

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate.Survive
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Direct.FsRecovery.Inode (saved saved_scan releaseCost scanCost scale size_ea slot_addr branch32
  rol_value shr_value and_value mask_value bit_addr)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Registry.PC.Avoid (markOther)
open Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal (ScanCert truncStore sub)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem erase
    {x : View} {i j : Nat} {v : BitVec 32} {y : View} (hi : i < 256) (hj : j < 2048)
    (nz : v ≠ 0) (bound : v.toNat ≤ 64*0x40000) (h : Masked x v y)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[2] = BitVec.ofNat 64 j) :
    ScanCert i 3 y (fun z => z.pc = 0x203290 ∧ z.regs = y.regs ∧
      z.ram = memStore (unmark x.ram (v.toNat-1)) (blkAddr i j) 0#32) := by
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  have idx' := (h.keep 2 (by decide) (by decide)).trans idx
  have addr : (y.regs[1] <<< 3) + 0x429300#64 = bitmapAddr ((v.toNat-1)/64) := by
    rw [h.rcx,bit_addr nz]
  have bb := bitmapAddr_bounds (w := (v.toNat-1)/64) (by omega)
  have kb := blkAddr_bounds hi hj
  have ib := inodeAddr_bounds hi
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ ip2032b6 rfl unchanged rfl) with [FsRecovery.Inode.andMem64,h.rsi,and_value,addr]
  · exact FsRecovery.Inode.bitmap (by omega)
  · exact truncStore hi (by omega)
  slot_avoid_step (markOther _ _ ip2032be rfl unchanged rfl) with [FsRecovery.Fork.storeImm32,base',idx',slot_addr]
  · exact FsRecovery.Inode.slot hi hj
  · exact truncStore hi (by omega)
  refine AvoidCert.jump (markOther _ _ ip2032c9 rfl unchanged rfl) 0x203290 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,rfl,?_⟩
  rw [h.ram]
  rfl

variable {x y z : View} {m start : Ram} {i j words : Nat}

theorem release (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (scan : Scan words m i j start x.ram)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[2] = BitVec.ofNat 64 j)
    (r : Read x (inoBlk x.ram i j) y) :
    ScanCert i (releaseCost (inoBlk x.ram i j)) y (Next x words m i j start) := by
  have keep := r.keep.mono (d := [1,6]) (by simp)
  by_cases zero : inoBlk x.ram i j = 0
  · rw [releaseCost,ite_eq_left zero]
    apply AvoidCert.done
    refine ⟨r.pc.trans (ite_eq_left zero),keep,?_⟩
    rw [r.ram]
    exact scan.skip hj zero
  · rw [releaseCost,ite_eq_right zero]
    have bound := scan.inv.blk i j hi hj
    have ip := r.pc.trans (ite_eq_right zero)
    refine ((Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal.Checked.SlotModel.FsRun.Open.Truncate.mask zero ip r.block).mono (sub (i := i))).bind (k := 3) ?_
    intro z h
    have base' := (r.keep 0 (by decide) (by decide)).trans base
    have idx' := (r.keep 2 (by decide) (by decide)).trans idx
    apply (Survive.erase hi hj zero (by omega) h base' idx').weaken
    rintro t ⟨out,regs,ram⟩
    refine ⟨out,?_,?_⟩
    · rw [regs]
      exact keep.trans h.keep
    · rw [ram,r.ram]
      exact scan.step hw hi hj zero

theorem scanStep (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (h : Progress x words m i j y) :
    ScanCert i (3 + (releaseCost (inoBlk m i j) + 3)) y (Progress x words m i (j+1)) := by
  have pc := h.pc.trans (ite_eq_right (Nat.ne_of_lt hj))
  have base' := (h.keep 0 (by decide) (by decide)).trans base
  rw [← h.scan.suffix j (Nat.le_refl _) hj]
  apply ((Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal.Checked.SlotModel.FsRun.Open.Truncate.read hi hj pc base' h.idx).mono (sub (i := i))).bind
  intro z hz
  apply (Survive.release hi hj hw h.scan base' h.idx hz).bind
  intro t ht
  have idx := (ht.keep 2 (by decide) (by decide)).trans h.idx
  apply ((Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal.Checked.SlotModel.FsRun.Open.Truncate.advance hj ht.pc idx).mono (sub (i := i))).weaken
  rintro u ⟨out,index,keep,ram⟩
  refine ⟨out,index,h.keep.trans ?_,?_⟩
  · exact (ht.keep.mono (d := [1,2,6]) (by intro k hk; simp at hk ⊢; omega)).trans (keep.mono (by intro k hk; simp at hk ⊢; omega))
  · rw [ram]
    exact ht.scan

theorem scanLoop (hi : i < 256) (hw : words ≤ 0x40000)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (pc : x.pc = 0x20329c)
    (idx : x.regs[2] = 0) (init : Scan words m i 0 x.ram x.ram)
    (j : Nat) (hj : j ≤ 2048) :
    ScanCert i (scanCost m i j) x (Progress x words m i j) := by
  induction j with
  | zero => exact .done ⟨pc,idx,.refl _ _,init⟩
  | succ j ih =>
    rw [scanCost]
    exact (ih (by omega)).bind fun _ prev => Survive.scanStep hi hj hw base prev

theorem finish (hi : i < 256) (hw : words ≤ 0x40000)
    (ret : memLoad x.ram 0x123fec8 64 = 0x203ea9)
    (start : Enter x i y) (endLoop : Progress y words x.ram i 2048 z) :
    ScanCert i 3 z (Post x words i) := by
  have pc : z.pc = 0x2032cb := endLoop.pc
  have base := (endLoop.keep 0 (by decide) (by decide)).trans start.base
  have scan := endLoop.scan
  rw [start.ram] at scan
  have ib := inodeAddr_bounds hi
  have o8 : (inodeAddr i + 8#64).toNat = (inodeAddr i).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ ip2032cb rfl unchanged rfl) with [base,size_ea]
  · exact (FsRecovery.Inode.inode hi).sub 8 8 (by decide)
  · exact truncStore hi (by omega)
  change ScanCert i 2 ⟨0x2032d6,z.regs,z.flags,zeroSize z.ram i⟩ _
  refine (Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal.Checked.SlotModel.FsRun.Open.Truncate.leave
    hi rfl ?_ ret ?_ (clear hi hw scan)).mono sub
  · exact (endLoop.keep 4 (by decide) (by decide)).trans start.sp
  · exact (start.keep.mono (d := [0,1,2,4,5,6]) (by intro k hk; simp at hk ⊢; omega)).trans
      (endLoop.keep.mono (by intro k hk; simp at hk ⊢; omega))

theorem run (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203270) (sp : x.regs[4] = 0x123fec8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (ret : memLoad x.ram 0x123fec8 64 = 0x203ea9) :
    ScanCert i (6 + (scanCost x.ram i 2048 + 3)) x (Post x words i) := by
  refine ((Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal.Checked.SlotModel.FsRun.Open.Truncate.entry hi pc sp arg).mono (sub (i := i))).bind ?_
  intro y start
  have init : Scan words x.ram i 0 y.ram y.ram := by
    rw [start.ram]
    exact saved_scan hi hw stack inv _
  exact (Survive.scanLoop hi hw start.base start.pc start.idx init 2048 (by decide)).bind
    (k := 3) fun _ h => Survive.finish hi hw ret start h

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Truncate.Survive

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal (ScanCert sub)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {x : View} {i words : Nat}

namespace Cut.Survive
theorem run (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e9e) (sp : x.regs[4] = 0x123fed0)
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    ScanCert i (cost x.ram i) x (Back x words i) := by
  unfold cost
  apply ((Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal.Checked.SlotModel.FsRun.Open.Cut.call pc sp ino).mono (sub (i := i))).bind
  intro y h
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact inv.frame_high (pushed_frame _ _) ret_high
  have ret : memLoad y.ram 0x123fec8 64 = 0x203ea9 := by rw [h.ram,pushed_ret]
  have steps := Truncate.Survive.run hi hw inv' h.pc h.sp h.arg ret
  rw [h.ram] at steps
  exact steps.bind fun _ post => (Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes.ScanJournal.Checked.SlotModel.FsRun.Open.Cut.back h post).mono sub

end Cut.Survive

end Kernel.Proofs.Direct.SlotModel.FsRun.Open
