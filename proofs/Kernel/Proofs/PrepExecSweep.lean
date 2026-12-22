import Kernel.Proofs.PrepExecSweepLeaves
import Kernel.Proofs.PrepExecFollow

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs X86Proofs.Refine
open Kernel.Proofs.Direct.FsRecovery.Inode (saved saved_frame saved_high)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x y : View} {i : Fin 16} {d : Fin 32} {s bp bx dest : Addr} {j : Fin 128}
  {v : BitVec 16} {words : Nat} {U : Fin 4 → Prop}

theorem loopPutExec (pc : x.pc = decPc true) (sp : x.regs[4] = s) (st : Room s 48)
    (rbp : x.regs[5] = bp) (rbx : x.regs[3] = bx)
    (arg : x.regs[7] = v.setWidth 64) (slot : v.toNat = j.val + 1)
    (live : (openFile x.ram j).refs ≠ 0) (tables : FdTables x.ram)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (keep : ∀ q, U q → UsedAt (putMemory (saved x.ram s (backPc true)) (s-8) bp bx j) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (callCost x.ram true s bp bx j) x
      (AfterPut x true s bp bx j words) := by
  unfold callCost
  apply (ReleaseP.ofJournal (U := U) (callPutExec pc sp st arg slot)).bind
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
  have ret : memLoad y.ram (s-8) 64 = backPc true := by
    rw [h.ram,saved]
    exact memLoad_memStore_same64 _ _ _
  have bp' := (h.keep 5 (by decide) (by decide)).trans rbp
  have bx' := (h.keep 3 (by decide) (by decide)).trans rbx
  have low : (backPc true).toNat < 2^30 := by decide
  have cert := ofilePutAvoid (U := U) (words := words) live' tables' hw inv'
    (Room.next (n := 40) st) low h.pc h.sp h.arg ret (by rw [h.ram,bp',bx']; exact keep)
  rw [h.ram,bp',bx'] at cert
  apply cert.bind
  intro z hz
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.after_call hz.pc)).weaken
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

theorem releaseCellExec (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (ptr : x.regs[3] = proc lm i) (test : ¬ skip true x.ram i d)
    (h : Cleared x true i d y)
    (keep : ∀ q, U q → UsedAt (cellMemory x.ram true s bp i d) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (releaseSteps x.ram true s bp i d) y
      (Cell x true s bp i d words) := by
  have keepRegs : KeepsRegs [0,1,2,6,7] x.regs y.regs := h.keep.mono (by simp)
  unfold releaseSteps
  by_cases zero : handle x.ram i d = 0
  · rw [ite_eq_left zero]
    apply AvoidCert.done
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
  have cert := loopPutExec (U := U) (words := words) (h.pc.trans (ite_eq_right zero))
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

theorem cellExec (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (pc : x.pc = loopPc true) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = BitVec.ofNat 64 d.val)
    (keep : ∀ q, U q → UsedAt (cellMemory x.ram true s bp i d) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (cellCost x.ram true s bp i d) x
      (Cell x true s bp i d words) := by
  unfold cellCost
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.select pc ptr idx)).bind
  rintro y ⟨ip,regs,ram⟩
  by_cases test : skip true x.ram i d
  · rw [ite_eq_left test] at ip ⊢
    apply AvoidCert.done
    refine ⟨ip,?_,?_⟩
    · rw [regs]; exact .refl _ _
    · rw [ram]; exact .kept test
  rw [ite_eq_right test] at ip ⊢
  apply ((clearExecAvoid (i := i) (d := d) ip (by rw [regs,ptr]) (by rw [regs,idx])).mono
    fun _ h => ReleaseAll.of h).bind
  intro z h
  have cleared : Cleared x true i d z := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [← ram]; exact h.pc
    · rw [← ram]; exact h.arg
    · rw [← regs]; exact h.keep
    · rw [← ram]; exact h.ram
  exact releaseCellExec v hw sp st rbp ptr test cleared keep

theorem nextCellExec (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (ptr : x.regs[3] = proc lm i) (h : Iteration x true s bp i words d.val y)
    (keep : ∀ q, U q → UsedAt (sweepMemory x.ram true s bp i 32) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U)
      (cellCost (sweepMemory x.ram true s bp i d.val) true s bp i d + 3)
      y (Iteration x true s bp i words (d.val+1)) := by
  have pc : y.pc = loopPc true := h.pc.trans (ite_eq_right (Nat.ne_of_lt d.isLt))
  have step : sweepMemory x.ram true s bp i (d.val+1) =
      cellMemory (sweepMemory x.ram true s bp i d.val) true s bp i d := by
    rw [sweepMemory]
    exact dite_eq_left d.isLt
  have keepCell : ∀ q, U q → UsedAt (cellMemory y.ram true s bp i d) q := by
    intro q hq
    have later := noAlloc_sweep x.ram (execOnly := true) (bp := bp) (i := i) st
      (k := d.val+1) (l := 32) (by omega) q (keep q hq)
    rw [h.sweep.ram,← step]
    exact later
  have run := cellExec (U := U) (words := words) (d := d) (h.sweep.valid st v) hw
    ((h.keep 4 (by decide) (by decide)).trans sp) st
    ((h.keep 5 (by decide) (by decide)).trans rbp) pc
    ((h.keep 3 (by decide) (by decide)).trans ptr) h.idx keepCell
  rw [h.sweep.ram] at run
  apply run.bind
  intro z hz
  have idx := (hz.keep 14 (by decide) (by decide)).trans h.idx
  apply (ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRecovery.Close.advance
      (d := d) hz.pc idx)).weaken
  intro t ht
  refine ⟨ht.pc,ht.idx,h.keep.trans ?_,?_⟩
  · intro k hk free
    simp at free
    exact (ht.keep k hk (by simp; omega)).trans (hz.keep k hk (by simp; omega))
  · rw [ht.ram]
    exact .step d.isLt h.sweep hz.effect

theorem sweepExec (v : Valid words x.ram) (hw : words ≤ 0x40000)
    (sp : x.regs[4] = s) (st : Room s 48) (rbp : x.regs[5] = bp)
    (pc : x.pc = loopPc true) (ptr : x.regs[3] = proc lm i)
    (idx : x.regs[14] = 0) (keep : ∀ q, U q → UsedAt (sweepMemory x.ram true s bp i 32) q)
    (k : Nat) (bound : k ≤ 32) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (sweepCost x.ram true s bp i k) x
      (Iteration x true s bp i words k) := by
  induction k with
  | zero => exact .done ⟨pc,idx,.refl _ _,.zero⟩
  | succ k ih =>
    have hk : k < 32 := by omega
    rw [sweepCost,dite_eq_left hk]
    exact (ih (by omega)).bind fun _ prev =>
      nextCellExec (d := ⟨k,hk⟩) v hw sp st rbp ptr prev keep

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
