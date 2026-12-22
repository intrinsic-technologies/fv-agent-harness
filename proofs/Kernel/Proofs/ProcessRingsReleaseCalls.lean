import Kernel.Proofs.ProcessRingsReleaseReplay
import Kernel.Proofs.ProcessRingsReleasePlan
import Kernel.Proofs.SlotCloseHandler
import Kernel.Proofs.VisitDupFileBody

set_option maxRecDepth 8192

release_rows Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.Reap for
  invokeAvoid releaseAvoid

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

variable {i : Fin 16} {s dest : Addr} {words : Nat} {x : View} {U : Fin 4 → Prop}

theorem Reap.Live.sysCloseAvoid (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 56)
    (low : dest.toNat < 2^30) (pc : x.pc = 0x202ac0) (sp : x.regs[4] = s)
    (arg : x.regs[7] = proc lm i) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x i s) q) :
    ProcessRings.Release.OtherCode (Close.Reap.ReleaseP U) (cost x i s) x (Exit x i s dest words) := by
  unfold cost
  apply (Close.Reap.Live.ofJournal (U := U)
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
    apply (ProcessRings.Release.Code.narrow (T := Close.Reap.ReleaseP U)
      Close.Reap.Live.allRows run (fun _ hp => Close.Reap.ReleaseAll.of hp)).bind
    intro z g
    have cleared : Cleared x i (index x) z :=
      ⟨g.pc,by rw [← h.ram]; exact g.ax,h.keep.trans g.keep,by rw [← h.ram]; exact g.ram⟩
    exact (Reap.Live.releaseAvoid v hw st sp nz cleared keep).bind fun _ r =>
      Close.Reap.Live.ofJournal (U := U)
        (Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.finish st low ret ok r)
  · rw [ite_eq_right ok]
    exact Close.Reap.Live.ofJournal (U := U)
      (Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.SysClose.invalid st low sp ret h ok)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.Live
open Kernel.Proofs.Direct.ProcessRings.Release (Code OtherCode)
open Kernel.Proofs.Registry.PC
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP Room ofilePutAvoid putCost putMemory
  PutEffect UsedAt)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p : Fin 16} {s : Addr} {j : Fin 128} {words : Nat} {y z : View} {U : Fin 4 → Prop}

theorem invoke (c : Calling s p j y z) (live : (openFile z.ram j).refs ≠ 0)
    (tables : FdTables z.ram) (hw : words ≤ 0x40000) (inv : RamfsInv words z.ram)
    (st : Room (s-8) 40)
    (keep : ∀ q, U q → UsedAt (putMemory z.ram (s-8) z.regs[5] z.regs[3] j) q) :
    OtherCode (FsRecovery.Close.Reap.ReleaseP U)
      (putCost z.ram (s-8) z.regs[5] z.regs[3] j + 2) z (Put s j words y z) := by
  have ret : memLoad z.ram (s-8) 64 = 0x202e90 := by
    rw [c.ram]
    exact Kernel.Proofs.KernelObjects.Ramfs.memLoad_memStore_same64 _ _ _
  refine Code.bind (FsRecovery.Close.Reap.Live.ofilePutAvoid (U := U) live tables hw inv st (by decide) c.pc c.sp c.arg
    ret keep) ?_
  intro u hu
  refine Code.fixed (P := FsRecovery.Close.Reap.ReleaseAll)
    ?_ (fun _ hp => FsRecovery.Close.Reap.ReleaseAll.of hp) FsRecovery.Close.Reap.Live.allRows
  apply AvoidCert.atPc hu.pc
  slot_avoid_step (Avoid.markOther _ _ ip202e90 rfl unchanged rfl) with []
  slot_avoid_step (Avoid.markOther _ _ ip202e93 rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,hu.effect⟩
  · simpa using hu.sp.trans (BitVec.sub_add_cancel s 8)
  · simpa using (hu.keep 15 (by decide) (by decide)).trans c.r15
  · simpa using (hu.keep 12 (by decide) (by decide)).trans c.r12
  · intro k hk ne
    simp at ne
    obtain ⟨a,b,c,d,e,f⟩ := ne
    simp [Ne.symm c,Ne.symm f]
    exact hu.keep k hk (by simp; omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.Live

release_rows Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap for
  releasePathU sys_dup2V
