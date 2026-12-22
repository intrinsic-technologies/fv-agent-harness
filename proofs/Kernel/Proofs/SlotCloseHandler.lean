import Kernel.Proofs.SlotCloseBody

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {i : Fin 16} {d : Fin 32} {s dest : Addr} {words : Nat} {x y z : View} {U : Fin 4 → Prop}

theorem Reap.invokeAvoid (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 56)
    (nz : handle x.ram i d ≠ 0) (h : Cleared x i d y) (c : Called y s (selected x.ram i d) z)
    (keep : ∀ q, U q → UsedAt (putMemory (entryRam x.ram i d s x.regs[5]) (s-8-8) (s-8)
      x.regs[3] (selected x.ram i d)) q) :
    Kernel.Proofs.Registry.PC.Avoid.OtherCert (Close.Reap.ReleaseP U)
      (putCost (entryRam x.ram i d s x.regs[5]) (s-8-8) (s-8) x.regs[3] (selected x.ram i d))
      z (Released x i d s words) := by
  have bx := (c.keep 3 (by decide) (by decide)).trans (h.keep 3 (by decide) (by decide))
  have ram : z.ram = entryRam x.ram i d s x.regs[5] := by
    rw [c.ram,h.ram,h.keep 5 (by decide) (by decide)]
    rfl
  have tables : FdTables z.ram := by
    rw [ram]
    exact (entry_tables st _ _ _ _).1 v.tables
  have inv : RamfsInv words z.ram := by
    rw [ram]
    exact entry_inv st v.inv i d _
  have live : (openFile z.ram (selected x.ram i d)).refs ≠ 0 := by
    rw [ram,same_file (entry_objects st _ _ _ _)]
    exact balanced_live v.bal (index_handle v.tables nz)
  have ret : memLoad z.ram (s-8-8) 64 = 0x202b1d := by
    rw [ram]
    exact (pair_words st _ _).2
  have run := Close.Reap.ofilePutAvoid (U := U) live tables hw inv (nested st)
    (by decide : (0x202b1d : Addr).toNat < 2^30) c.pc c.sp c.arg ret
    (by rw [ram,c.bp,bx]; exact keep)
  rw [ram,c.bp,bx] at run
  apply run.weaken
  intro u hu
  refine ⟨hu.pc,hu.sp.trans (BitVec.sub_add_cancel _ _),?_,nz,?_⟩
  · intro k hk free
    simp at free
    exact (hu.keep k hk (by simp; omega)).trans
      ((c.keep k hk (by simp; omega)).trans (h.keep k hk (by simp; omega)))
  · have e := hu.effect
    rw [ram,c.bp,bx] at e
    exact e

theorem Reap.releaseAvoid (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 56)
    (sp : x.regs[4] = s) (nz : handle x.ram i d ≠ 0) (h : Cleared x i d y)
    (keep : ∀ q, U q → UsedAt (putMemory (entryRam x.ram i d s x.regs[5]) (s-8-8) (s-8)
      x.regs[3] (selected x.ram i d)) q) :
    Kernel.Proofs.Registry.PC.Avoid.OtherCert (Close.Reap.ReleaseP U) (releaseCost x.ram i d s x.regs[5] x.regs[3]) y
      (Released x i d s words) := by
  unfold releaseCost
  have step := Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.call
    h.pc ((h.keep 4 (by decide) (by decide)).trans sp) st h.ax (index_handle v.tables nz)
  exact (Close.Reap.ReleaseP.ofJournal (U := U) step).bind fun _ c => Reap.invokeAvoid v hw st nz h c keep

theorem Reap.sysCloseAvoid (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 56)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x202ac0) (sp : x.regs[4] = s)
    (arg : x.regs[7] = proc lm i) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x i s) q) :
    Kernel.Proofs.Registry.PC.Avoid.OtherCert (Close.Reap.ReleaseP U) (cost x i s) x (Exit x i s dest words) := by
  unfold cost
  apply (Close.Reap.ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.lookup pc arg)).bind
  intro y h
  by_cases ok : result x i = 0
  · rw [ite_eq_left ok]
    unfold output at keep
    rw [ite_eq_left ok] at keep
    obtain ⟨fd,nz⟩ := success ok
    have run := Close.Reap.clearAvoid (d := index x) (h.pc.trans (ite_eq_left ok))
      ((h.keep 7 (by decide) (by decide)).trans arg)
      ((h.keep 6 (by decide) (by decide)).trans fd) (by rw [h.ram]; exact nz)
    apply (run.mono fun _ hp => Close.Reap.ReleaseAll.of hp).bind
    intro z g
    have cleared : Cleared x i (index x) z :=
      ⟨g.pc,by rw [← h.ram]; exact g.ax,h.keep.trans g.keep,by rw [← h.ram]; exact g.ram⟩
    exact (Reap.releaseAvoid v hw st sp nz cleared keep).bind fun _ r =>
      Close.Reap.ReleaseP.ofJournal (U := U)
        (Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.finish st low ret ok r)
  · rw [ite_eq_right ok]
    exact Close.Reap.ReleaseP.ofJournal (U := U)
      (Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.invalid st low sp ret h ok)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Replay
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {j : Nat} {i : Fin 16} {s dest : Addr} {words : Nat} {x : View}
  {U : Fin 4 → Prop}

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Replay
