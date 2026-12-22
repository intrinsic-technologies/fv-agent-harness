import Kernel.Proofs.ProcessFilePoolPut
import Kernel.Proofs.FamilyExecSlotSweepPlan

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Pool
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs X86Proofs.Refine
open Kernel.Proofs.Direct.FsRecovery.Inode (saved saved_frame saved_high)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.FsRecovery.Fork (slot_addr flag_addr)
open Kernel.Proofs.Direct.ProcessFilePool (Tracked peerStore ofilePut)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x y : View} {i : Fin 16} {d : Fin 32} {s bp bx dest : Addr} {j : Fin 128}
  {v : BitVec 16} {words : Nat} {U : Fin 4 → Prop} {execOnly : Bool}

theorem clearAllAvoid (peer : i ≠ 1) (pc : x.pc = clearPc false) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) :
    Tracked Reap.ReleaseAll OtherSite 5 x (Cleared x false i d) := by
  apply Tracked.withHeaders
  have half : Inside Workspace (fdAddr lm i d) 2 := by
    have sub := (Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub
  have cell := fd_nat i d
  have flag := fd_nat2 i d
  apply AvoidCert.atPc (pc := 0x2022d9) pc
  slot_avoid_step (markOther _ _ ip2022d9 rfl unchanged rfl) with
    [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,ptr,idx,slot_addr]
  · exact half.mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ ip2022e2 rfl unchanged rfl) with [storeImm16X,ptr,idx,slot_addr]
  · exact half
  · exact peerStore peer (by omega) (by omega)
  slot_avoid_step (markOther _ _ ip2022ed rfl unchanged rfl) with [Form.storeImm8,ptr,idx,flag_addr]
  · exact (Fork.slot i d).sub 2 1 (by decide)
  · exact peerStore peer (by omega) (by omega)
  slot_avoid_step (markOther _ _ ip2022f6 rfl unchanged rfl) with [Direct.PrepMap.test32,handle_low]
  refine AvoidCert.jcc (markOther _ _ ip2022f8 rfl unchanged rfl) 0x2022d0 0x2022fa
    (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_⟩
  · apply ite_congr
    · exact propext (handle_test _ (handle x.ram i d))
    · intro; rfl
    · intro; rfl
  · simp [handle]
  · intro k hk free
    have ne : 7 ≠ k := fun e => free (by simp [e])
    simp [ne]
  · rfl

theorem clearExecAvoid (peer : i ≠ 1) (pc : x.pc = clearPc true) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) :
    Tracked Reap.ReleaseAll OtherSite 5 x (Cleared x true i d) := by
  apply Tracked.withHeaders
  have half : Inside Workspace (fdAddr lm i d) 2 := by
    have sub := (Fork.slot i d).sub 0 2 (by decide)
    rw [show fdAddr lm i d + BitVec.ofNat 64 0 = fdAddr lm i d from BitVec.add_zero _] at sub
    exact sub
  have cell := fd_nat i d
  have flag := fd_nat2 i d
  apply AvoidCert.atPc (pc := 0x202334) pc
  slot_avoid_step (markOther _ _ Form16.ip202334 rfl unchanged rfl) with
    [Direct.FsRecovery.Form16.read16X,Direct.FsRecovery.Form16.halfword,ptr,idx,slot_addr]
  · exact half.mono fun _ => Workspace.input
  slot_avoid_step (markOther _ _ ip20233d rfl unchanged rfl) with [storeImm16X,ptr,idx,slot_addr]
  · exact half
  · exact peerStore peer (by omega) (by omega)
  slot_avoid_step (markOther _ _ ip202348 rfl unchanged rfl) with [Form.storeImm8,ptr,idx,flag_addr]
  · exact (Fork.slot i d).sub 2 1 (by decide)
  · exact peerStore peer (by omega) (by omega)
  slot_avoid_step (markOther _ _ ip202351 rfl unchanged rfl) with [Direct.PrepMap.test32,handle_low]
  refine AvoidCert.jcc (markOther _ _ ip202353 rfl unchanged rfl) 0x202320 0x202355
    (by decide +kernel) rfl (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_⟩
  · apply ite_congr
    · exact propext (handle_test _ (handle x.ram i d))
    · intro; rfl
    · intro; rfl
  · simp [handle]
  · intro k hk free
    have ne : 7 ≠ k := fun e => free (by simp [e])
    simp [ne]
  · rfl

theorem clearCell (peer : i ≠ 1) (pc : x.pc = clearPc execOnly) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val) :
    Tracked Reap.ReleaseAll OtherSite 5 x (Cleared x execOnly i d) := by
  cases execOnly
  · exact Pool.clearAllAvoid peer pc ptr idx
  exact Pool.clearExecAvoid peer pc ptr idx

theorem callPut (pc : x.pc = decPc execOnly) (sp : x.regs[4] = s) (st : Room s 48)
    (arg : x.regs[7] = v.setWidth 64) (slot : v.toNat = j.val + 1) :
    Registry.PC.ReapJournal.Cert 2 x (PutCall x s (backPc execOnly) j) := by
  cases execOnly
  · exact Registry.PC.ReapJournal.callPutAll pc sp st arg slot
  exact Reap.callPutExec pc sp st arg slot

theorem loopPutAvoid (pc : x.pc = decPc execOnly) (sp : x.regs[4] = s) (st : Room s 48)
    (rbp : x.regs[5] = bp) (rbx : x.regs[3] = bx)
    (arg : x.regs[7] = v.setWidth 64) (slot : v.toNat = j.val + 1)
    (live : (openFile x.ram j).refs ≠ 0) (tables : FdTables x.ram)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (keep : ∀ q, U q → UsedAt (putMemory (saved x.ram s (backPc execOnly)) (s-8) bp bx j) q) :
    Tracked (Reap.ReleaseP U) OtherSite (callCost x.ram execOnly s bp bx j) x
      (AfterPut x execOnly s bp bx j words) := by
  unfold callCost
  apply (Tracked.journal (U := U) (Pool.callPut pc sp st arg slot)).bind
  intro y h
  have t := st.inode (by decide)
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact inv.frame_high (saved_frame t _ _) (saved_high t)
  have tables' : FdTables y.ram := by
    rw [h.ram]
    exact (saved_tables st _ _).1 tables
  have live' : (openFile y.ram j).refs ≠ 0 := by
    rw [h.ram,same_file (saved_objects st _ _)]
    exact live
  have ret : memLoad y.ram (s-8) 64 = backPc execOnly := by
    rw [h.ram,saved]
    exact memLoad_memStore_same64 _ _ _
  have bp' := (h.keep 5 (by decide) (by decide)).trans rbp
  have bx' := (h.keep 3 (by decide) (by decide)).trans rbx
  have low : (backPc execOnly).toNat < 2^30 := by cases execOnly <;> decide
  have cert := ofilePut (U := U) (words := words) live' tables' hw inv'
    (Room.next (n := 40) st) low h.pc h.sp h.arg ret (by rw [h.ram,bp',bx']; exact keep)
  rw [h.ram,bp',bx'] at cert
  apply cert.bind
  intro z hz
  apply (Tracked.journal (U := U)
    (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.after_call hz.pc)).weaken
  rintro u ⟨ip,regs,ram⟩
  refine ⟨ip,?_,?_⟩
  · rw [regs]
    intro k hk free
    by_cases eq : k = 4
    · subst k
      rw [hz.sp,BitVec.sub_add_cancel,sp]
    simp at free
    exact (hz.keep k hk (by simp; omega)).trans (h.keep k hk (by simp; omega))
  · have e := hz.effect
    rw [h.ram,bp',bx'] at e
    rw [ram]
    exact e

theorem releaseCellAvoid (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (ptr : x.regs[3] = proc lm i) (test : ¬ skip execOnly x.ram i d)
    (h : Cleared x execOnly i d y)
    (keep : ∀ q, U q → UsedAt (cellMemory x.ram execOnly s bp i d) q) :
    Tracked (Reap.ReleaseP U) OtherSite (releaseSteps x.ram execOnly s bp i d) y
      (Cell x execOnly s bp i d words) := by
  have keepRegs : KeepsRegs [0,1,2,6,7] x.regs y.regs := h.keep.mono (by simp)
  unfold releaseSteps
  by_cases zero : handle x.ram i d = 0
  · rw [ite_eq_left zero]
    apply Tracked.done
    refine ⟨h.pc.trans (ite_eq_left zero),keepRegs,?_⟩
    rw [h.ram]
    exact .empty test zero
  rw [ite_eq_right zero]
  unfold cellMemory at keep
  rw [ite_eq_right test,ite_eq_right zero] at keep
  have slot := index_handle v.tables zero
  have live : (openFile y.ram (fileIndex (handle x.ram i d))).refs ≠ 0 := by
    rw [h.ram,same_file (clear_objects x.ram i d)]
    exact balanced_live v.bal slot
  have tables : FdTables y.ram := by
    rw [h.ram]
    exact (clear_tables x.ram i d).1 v.tables
  have cert := Pool.loopPutAvoid (execOnly := execOnly) (U := U) (words := words) (h.pc.trans (ite_eq_right zero))
    ((keepRegs 4 (by decide) (by decide)).trans sp) st
    ((keepRegs 5 (by decide) (by decide)).trans rbp)
    ((keepRegs 3 (by decide) (by decide)).trans ptr)
    h.arg slot live tables hw (by rw [h.ram]; exact clear_inv v.inv i d)
    (by rw [h.ram]; exact keep)
  rw [h.ram] at cert
  apply cert.weaken
  intro z hz
  refine ⟨hz.pc,keepRegs.trans hz.keep,.put test zero ?_⟩
  have effect := hz.effect
  rw [h.ram] at effect
  exact effect

theorem cellAvoid (peer : i ≠ 1) (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (pc : x.pc = loopPc execOnly) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val)
    (keep : ∀ q, U q → UsedAt (cellMemory x.ram execOnly s bp i d) q) :
    Tracked (Reap.ReleaseP U) OtherSite (cellCost x.ram execOnly s bp i d) x
      (Cell x execOnly s bp i d words) := by
  unfold cellCost
  apply (Tracked.journal (U := U)
    (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.select pc ptr idx)).bind
  rintro y ⟨ip,regs,ram⟩
  by_cases test : skip execOnly x.ram i d
  · rw [ite_eq_left test] at ip ⊢
    apply Tracked.done
    refine ⟨ip,?_,?_⟩
    · rw [regs]; exact .refl _ _
    · rw [ram]; exact .kept test
  rw [ite_eq_right test] at ip ⊢
  apply ((clearCell (execOnly := execOnly) (d := d) peer ip (by rw [regs,ptr]) (by rw [regs,idx])).mono
    fun _ h => Reap.ReleaseAll.of h).bind
  intro z h
  have cleared : Cleared x execOnly i d z := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [← ram]; exact h.pc
    · rw [← ram]; exact h.arg
    · rw [← regs]; exact h.keep
    · rw [← ram]; exact h.ram
  exact Pool.releaseCellAvoid (execOnly := execOnly) v hw sp st rbp ptr test cleared keep

theorem nextCellAvoid (peer : i ≠ 1) (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (ptr : x.regs[3] = proc lm i) (h : Iteration x execOnly s bp i words d.val y)
    (keep : ∀ q, U q → UsedAt (sweepMemory x.ram execOnly s bp i 32) q) :
    Tracked (Reap.ReleaseP U) OtherSite
      (cellCost (sweepMemory x.ram execOnly s bp i d.val) execOnly s bp i d + 3)
      y (Iteration x execOnly s bp i words (d.val+1)) := by
  have pc : y.pc = loopPc execOnly := h.pc.trans (ite_eq_right (Nat.ne_of_lt d.isLt))
  have step : sweepMemory x.ram execOnly s bp i (d.val+1) =
      cellMemory (sweepMemory x.ram execOnly s bp i d.val) execOnly s bp i d := by
    rw [sweepMemory]
    exact dite_eq_left d.isLt
  have keepCell : ∀ q, U q → UsedAt (cellMemory y.ram execOnly s bp i d) q := by
    intro q hq
    have later := noAlloc_sweep x.ram (execOnly := execOnly) (bp := bp) (i := i) st
      (k := d.val+1) (l := 32) (by omega) q (keep q hq)
    rw [h.sweep.ram,← step]
    exact later
  have run := Pool.cellAvoid (execOnly := execOnly) (U := U) (words := words) (d := d) peer (h.sweep.valid st v) hw
    ((h.keep 4 (by decide) (by decide)).trans sp) st
    ((h.keep 5 (by decide) (by decide)).trans rbp) pc
    ((h.keep 3 (by decide) (by decide)).trans ptr) h.idx keepCell
  rw [h.sweep.ram] at run
  apply run.bind
  intro z hz
  have idx := (hz.keep 14 (by decide) (by decide)).trans h.idx
  apply (Tracked.journal (U := U)
    (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.advance
      (d := d) hz.pc idx)).weaken
  intro t ht
  refine ⟨ht.pc,ht.idx,h.keep.trans ?_,?_⟩
  · intro k hk free
    simp at free
    exact (ht.keep k hk (by simp; omega)).trans (hz.keep k hk (by simp; omega))
  · rw [ht.ram]
    exact .step d.isLt h.sweep hz.effect

theorem sweepAvoid (peer : i ≠ 1) (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (pc : x.pc = loopPc execOnly) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = 0) (keep : ∀ q, U q → UsedAt (sweepMemory x.ram execOnly s bp i 32) q)
    (k : Nat) (bound : k ≤ 32) :
    Tracked (Reap.ReleaseP U) OtherSite (sweepCost x.ram execOnly s bp i k) x
      (Iteration x execOnly s bp i words k) := by
  induction k with
  | zero => exact .done ⟨pc,idx,.refl _ _,.zero⟩
  | succ k ih =>
    have hk : k < 32 := by omega
    rw [sweepCost,dite_eq_left hk]
    exact (ih (by omega)).bind fun _ prev =>
      Pool.nextCellAvoid (execOnly := execOnly) (d := ⟨k,hk⟩) peer v hw sp st rbp ptr prev keep

theorem closeTable (peer : i ≠ 1) (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 72)
    (low : dest.toNat < 2^30) (pc : x.pc = startPc false)
    (sp : x.regs[4] = s) (arg : x.regs[7] = proc lm i) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x false s i) q) :
    Tracked (Reap.ReleaseP U) OtherSite (cost x false s i) x
      (Exit x false s dest i words) := by
  unfold cost
  apply (Tracked.journal (U := U) (Registry.PC.ReapJournal.enterAll pc arg sp st)).bind
  intro y h
  have valid : Valid words y.ram := by rw [h.ram]; exact v.save st _ _ _
  have run := Pool.sweepAvoid (execOnly := false) (U := U) (words := words) peer valid hw h.sp st.loop h.bp h.pc h.ptr h.idx
    (by rw [h.ram]; exact keep) 32 (by decide)
  rw [h.ram] at run
  exact run.bind fun _ step => Tracked.journal (U := U)
    (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.finish st ret low h step)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.Pool
