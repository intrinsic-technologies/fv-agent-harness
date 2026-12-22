import Kernel.Proofs.ProcessOutRemoveJournal

namespace Kernel.Proofs.Direct.ProcessOutside.PutJournal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelTables.RuntimeInode.Release
open Kernel.Proofs.Direct.FsRecovery.Inode
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Inode (clearEntry walk output)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {x y : View} {m start : Ram} {i j words n : Nat} {s dest : Addr} {Q : View → Prop}

local instance (m : Ram) (k : Nat) : Decidable (Ready m k) := by
  unfold Ready
  infer_instance

theorem during (i : Nat) (h : Cert n x Q) : FreeCert i n x Q :=
  h.mono fun _ hp => hp.imp_right And.left

theorem before (m : Ram) (i : Nat) (h : Cert n x Q) : OtherCert (protectedAt m i) n x Q :=
  h.mono fun _ hp => by
    rcases hp with (base | ⟨table,_⟩) | edit
    · exact base.imp_right And.left
    · exact .inr table
    · exact edit.imp_right And.left

theorem clearEntry_cert (hi : i < 256) (hj : j < 2048) (hw : words ≤ 0x40000)
    (scan : Scan words m i j start x.ram)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (idx : x.regs[6] = BitVec.ofNat 64 j)
    (r : Read x (inoBlk x.ram i j) y) :
    FreeCert i (releaseCost (inoBlk x.ram i j)) y
      (fun z => Next x words m i j start z ∧ z.ram = clearEntry x.ram i j) := by
  have keep := r.keep.mono (d := [1,7]) (by simp)
  by_cases zero : inoBlk x.ram i j = 0
  · rw [releaseCost,ite_eq_left zero]
    apply AvoidCert.done
    refine ⟨⟨r.pc.trans (ite_eq_left zero),keep,?_⟩,?_⟩
    · rw [r.ram]; exact scan.skip hj zero
    · simpa only [clearEntry,ite_eq_left zero] using r.ram
  · rw [releaseCost,ite_eq_right zero]
    have bound := scan.inv.blk i j hi hj
    refine (during i (Checked.SlotModel.FsRecovery.Inode.mask zero (r.pc.trans (ite_eq_right zero)) r.block)).bind (k := 3) ?_
    intro z h
    have base' := (r.keep 0 (by decide) (by decide)).trans base
    have idx' := (r.keep 6 (by decide) (by decide)).trans idx
    apply (erase hi hj zero (by omega) h base' idx').weaken
    rintro t ⟨out,regs,ram⟩
    rw [r.ram] at ram
    refine ⟨⟨out,?_,?_⟩,?_⟩
    · rw [regs]; exact keep.trans h.keep
    · rw [ram]; exact scan.step hw hi hj zero
    · simpa only [clearEntry,ite_eq_right zero] using ram

theorem walk_cert (hi : i < 256) (hw : words ≤ 0x40000)
    (base : x.regs[0] = BitVec.ofNat 64 (8296*i)) (pc : x.pc = 0x20332c)
    (idx : x.regs[6] = 0) (init : Scan words m i 0 x.ram x.ram)
    (j : Nat) (hj : j ≤ 2048) :
    FreeCert i (scanCost m i j) x (fun t => Progress x words m i j t ∧ t.ram = walk x.ram i j) := by
  induction j with
  | zero => exact .done ⟨⟨pc,idx,.refl _ _,init⟩,rfl⟩
  | succ j ih =>
    have lt : j < 2048 := hj
    rw [scanCost]
    apply (ih (by omega)).bind
    rintro y ⟨h,mem⟩
    have ip := h.pc.trans (ite_eq_right (Nat.ne_of_lt lt))
    have base' := (h.keep 0 (by decide) (by decide)).trans base
    rw [← h.scan.suffix j (Nat.le_refl _) lt]
    apply (during i (Checked.SlotModel.FsRecovery.Inode.read hi lt ip base' h.idx)).bind
    intro z hz
    apply (clearEntry_cert hi lt hw h.scan base' h.idx hz).bind
    rintro t ⟨ht,updated⟩
    have index := (ht.keep 6 (by decide) (by decide)).trans h.idx
    apply (during i (Checked.SlotModel.FsRecovery.Inode.advance lt ht.pc index)).weaken
    rintro u ⟨out,next,keep,ram⟩
    refine ⟨⟨out,next,h.keep.trans ?_,?_⟩,?_⟩
    · exact (ht.keep.mono (d := [1,6,7]) (by intro k hk; simp at hk ⊢; omega)).trans (keep.mono (by simp))
    · rw [ram]; exact ht.scan
    · rw [ram,updated,mem,walk]

theorem free_exact (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (st : Stack s) (low : dest.toNat < 2^30) (ret : memLoad x.ram s 64 = dest)
    (pc : y.pc = 0x203312) (sp : y.regs[4] = s-8)
    (base : y.regs[0] = BitVec.ofNat 64 (8296*i)) (ptr : y.regs[2] = inodeAddr i)
    (keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs)
    (ram : y.ram = saved x.ram s x.regs[5])
    (ready : Ready (saved x.ram s x.regs[5]) i) :
    FreeCert i (freeCost x.ram i) y (fun z => Exit x s dest i words z ∧
      z.ram = output x.ram s x.regs[5] i) := by
  unfold freeCost
  apply (during i (Checked.SlotModel.FsRecovery.Inode.beginScan pc)).bind
  rintro z ⟨ip,zero,keepz,ramz⟩
  have start := ramz.trans ram
  have init : Scan words x.ram i 0 z.ram z.ram := by
    rw [start]
    exact saved_scan hi hw st inv _
  have b := (keepz 0 (by decide) (by decide)).trans base
  apply (walk_cert hi hw b ip zero init 2048 (by decide)).bind
  rintro t ⟨ht,walked⟩
  have pc' : t.pc = 0x20335b := ht.pc
  have p := (keepz 2 (by decide) (by decide)).trans ptr
  apply (header hi pc' ((ht.keep 0 (by decide) (by decide)).trans b)
    ((ht.keep 2 (by decide) (by decide)).trans p)).bind
  rintro u ⟨leavePc,regs,out⟩
  have effect : Effects words i x.ram s x.regs[5] u.ram := by
    rw [out]
    have scan := ht.scan
    rw [start] at scan
    exact Direct.FsRecovery.Inode.released hi hw st ready scan
  have sp' : u.regs[4] = s-8 := by
    rw [regs]
    exact (ht.keep 4 (by decide) (by decide)).trans ((keepz 4 (by decide) (by decide)).trans sp)
  have kept : KeepsRegs [0,1,2,4,5,6,7] x.regs u.regs := by
    rw [regs]
    exact (keep.trans (keepz.mono (by simp))).trans
      (ht.keep.mono (by intro j hj; simp at hj ⊢; omega))
  apply (during i (Checked.SlotModel.FsRecovery.Inode.finish_exact hi st low ret leavePc sp' kept effect)).weaken
  rintro v ⟨hv,eq⟩
  refine ⟨hv,?_⟩
  rw [eq,out,walked,start]
  simp only [output,ite_eq_left ready]

theorem freePrefix (hi : i < 256) (st : Stack s) {bp : Addr}
    (ready : Ready (saved m s bp) i) (h : FreeCert i n x Q) :
    OtherCert (protectedAt m i) n x Q := by
  have b := inodeAddr_bounds hi
  have a : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have eq : inoNlink (saved m s bp) i = inoNlink m i :=
    (saved_frame st m bp).load_below (by decide : 0x629300 ≤ 2^64) (saved_high st) (by omega)
  have ra : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  have refs : inoRefs (saved m s bp) i = inoRefs m i :=
    (saved_frame st m bp).load_below (by decide : 0x629300 ≤ 2^64) (saved_high st) (by omega)
  apply h.mono
  intro p hp
  rcases hp with (base | ⟨_,live⟩) | edit
  · rcases base with journal | ⟨table,off | link | linked | root⟩
    · exact .inl journal
    · exact .inr ⟨table,.inl off⟩
    · exact .inr ⟨table,.inr (by unfold Window at link ⊢; omega)⟩
    · exact (linked (eq.symm.trans ready.2.2.1)).elim
    · exact (ready.1 root).elim
  · exact (live (refs.symm.trans ready.2.2.2)).elim
  · rcases edit with journal | ⟨table,off | parent⟩
    · exact .inl journal
    · exact .inr ⟨table,.inl off⟩
    · exact .inr ⟨table,.inr (by unfold Window at parent ⊢; omega)⟩

theorem noRelease (hi : i < 256) (inv : RamfsInv words x.ram) (st : Stack s)
    (low : dest.toNat < 2^30) (ret : memLoad x.ram s 64 = dest)
    (pc : y.pc = 0x203307) (sp : y.regs[4] = s-8)
    (keep : KeepsRegs [0,1,2,4,5,6,7] x.regs y.regs)
    (ram : y.ram = saved x.ram s x.regs[5])
    (stop : ¬ Ready (saved x.ram s x.regs[5]) i) :
    OtherCert (protectedAt x.ram i) 2 y (fun z => Exit x s dest i words z ∧
      z.ram = output x.ram s x.regs[5] i) := by
  apply before
  apply (Checked.SlotModel.FsRecovery.Inode.early hi inv st low ret pc sp keep ram stop).weaken
  intro z hz
  refine ⟨hz,?_⟩
  simp only [output,ite_eq_right stop]
  exact hz.effects.intact stop

end Kernel.Proofs.Direct.ProcessOutside.PutJournal

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Direct.FsRecovery.Inode
open PutJournal (noRelease before freePrefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem putWithParent {x : View} {i words : Nat} {s dest : Addr}
    (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (st : Stack s) (low : dest.toNat < 2^30)
    (pc : x.pc = 0x2032e0) (sp : x.regs[4] = s)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) (ret : memLoad x.ram s 64 = dest) :
    Registry.PC.Avoid.OtherCert (PutJournal.protectedAt x.ram i) (cost x.ram s x.regs[5] i) x
      (fun z => Exit x s dest i words z ∧
        z.ram = SlotModel.FsRecovery.Inode.output x.ram s x.regs[5] i) := by
  simp only [cost]
  apply (before x.ram i (PutJournal.Checked.SlotModel.FsRecovery.Inode.enter hi st pc sp arg)).bind
  intro y hy
  have keep := hy.keep.mono (d := [0,1,2,4,5,6,7]) (by intro j hj; simp at hj ⊢; omega)
  by_cases zero : i = 0
  · rw [ite_eq_left zero]
    exact noRelease hi inv st low ret (hy.pc.trans (ite_eq_left zero)) hy.sp keep hy.ram
      (fun h => h.1 zero)
  rw [ite_eq_right zero]
  have arg' : y.regs[7].setWidth 32 = BitVec.ofNat 32 i := by
    rw [hy.keep 7 (by decide) (by decide),arg]
  apply (before x.ram i (PutJournal.Checked.SlotModel.FsRecovery.Inode.identify hi (hy.pc.trans (ite_eq_right zero)) arg')).bind
  intro z hz
  have keep' := keep.trans (hz.keep.mono (by intro j hj; simp at hj ⊢; omega))
  have sp' := (hz.keep 4 (by decide) (by decide)).trans hy.sp
  have ram := hz.ram.trans hy.ram
  have idpc := hz.pc
  rw [hy.ram] at idpc
  by_cases unallocated : inoId (saved x.ram s x.regs[5]) i = 0
  · rw [ite_eq_left unallocated]
    exact noRelease hi inv st low ret (idpc.trans (ite_eq_left unallocated)) sp' keep' ram
      (fun h => h.2.1 unallocated)
  rw [ite_eq_right unallocated]
  apply (before x.ram i (PutJournal.Checked.SlotModel.FsRecovery.Inode.links hi (idpc.trans (ite_eq_right unallocated)) hz.base)).bind
  rintro t ⟨lpc,lregs,lram⟩
  rw [ram] at lpc
  have memt := lram.trans ram
  by_cases unlinked : inoNlink (saved x.ram s x.regs[5]) i = 0
  case neg =>
    rw [ite_eq_right unlinked]
    exact noRelease hi inv st low ret (lpc.trans (ite_eq_right unlinked))
      (by rw [lregs]; exact sp') (by rw [lregs]; exact keep') memt (fun h => unlinked h.2.2.1)
  rw [ite_eq_left unlinked]
  apply (before x.ram i (PutJournal.Checked.SlotModel.FsRecovery.Inode.refs hi (lpc.trans (ite_eq_left unlinked)) (by rw [lregs]; exact hz.base))).bind
  rintro u ⟨rpc,rregs,rram⟩
  rw [memt] at rpc
  have memu := rram.trans memt
  have regs := rregs.trans lregs
  by_cases unused : inoRefs (saved x.ram s x.regs[5]) i = 0
  · rw [ite_eq_left unused]
    have ready : Ready (saved x.ram s x.regs[5]) i := ⟨zero,unallocated,unlinked,unused⟩
    apply freePrefix hi st ready
    exact PutJournal.free_exact hi hw inv st low ret (rpc.trans (ite_eq_left unused))
      (by rw [regs]; exact sp') (by rw [regs]; exact hz.base) (by rw [regs]; exact hz.ptr)
      (by rw [regs]; exact keep') memu ready
  · rw [ite_eq_right unused]
    exact noRelease hi inv st low ret (rpc.trans (ite_eq_right unused))
      (by rw [regs]; exact sp') (by rw [regs]; exact keep') memu (fun h => unused h.2.2.2)

theorem inodePutRefs : InodePutRefs := by
  intro x i words s dest hi hw inv st low pc sp arg ret
  exact (putWithParent hi hw inv st low pc sp arg ret).mono fun _ hp => .inl hp

theorem inodePut : InodePut := by
  intro x i words s dest hi hw inv st low pc sp arg ret
  exact (inodePutRefs hi hw inv st low pc sp arg ret).mono fun _ hp => .inl hp

end Kernel.Proofs.Direct.ProcessOutside
