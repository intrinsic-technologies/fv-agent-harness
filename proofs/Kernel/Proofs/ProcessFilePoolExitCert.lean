import Kernel.Proofs.ProcessFilePoolSweep
import Kernel.Proofs.RunGuardPhysicalReleasePlan

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Pool
open Kernel.Proofs.Direct.ProcessFilePool (Tracked)
open Kernel.Proofs.Registry.PC
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open FsRecovery.Close (Room Valid save3 sweepCost sweepMemory Result ReleaseP UsedAt NoAllocation)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources records)
open Direct.FsRun (poolWords pool_size)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {i : Fin 16} {a ret : Addr} {x y z : View} {U : Fin 4 → Prop}

private theorem atClose (peer : i ≠ 1) (h : AtClose x i a ret y) (ha : ExitStack a) (r : Resources i x.ram)
    (keep : ∀ q, U q → UsedAt (closedRam x i a) q) :
    Tracked (FsRecovery.Close.Reap.ReleaseP U) Avoid.OtherSite (closeCost x i a) y (HandlesDone x i a ret) := by
  have st := Room.next (n := 72) (exit_room ha)
  have v : Valid poolWords y.ram := by
    have hv := close_resources ha r
    rw [h.ram]
    exact ⟨hv.fd,hv.balanced,hv.ramfs⟩
  have step := FsRecovery.Close.Pool.closeTable (U := U) (i := i) (dest := 0x200f9b)
    (words := poolWords) peer v (Nat.le_of_lt pool_size.2.2) st (by decide) h.pc h.sp h.arg h.word
    (by rw [FsRecovery.Close.output,h.ram,h.bp,h.regs.statusWord,h.regs.proc]; exact keep)
  rw [FsRecovery.Close.cost,h.ram,h.bp,h.regs.statusWord,h.regs.proc] at step
  apply step.weaken
  intro z hz
  refine ⟨hz.pc,by simpa only [BitVec.sub_add_cancel] using hz.sp,h.regs.keep hz.keep,
    (hz.keep 5 (by decide) (by decide)).trans h.bp,(hz.keep 12 (by decide) (by decide)).trans h.r12,
    (hz.keep 13 (by decide) (by decide)).trans h.r13,?_,?_,?_⟩
  · apply h.saved.frame (exit_area ha)
    apply (hz.effect.stack st).mono
    intro p hp
    have := ha.word
    unfold Window at hp
    omega
  · have eq := hz.ram
    rw [FsRecovery.Close.output,h.ram,h.bp,h.regs.statusWord,h.regs.proc] at eq
    exact eq
  · have e := hz.effect
    rw [h.ram,h.bp,h.regs.statusWord,h.regs.proc] at e
    exact e

private theorem handles (peer : i ≠ 1) (pc : x.pc = 0x200f70) (sp : x.regs[4] = a+40)
    (arg : x.regs[7] = entryAddr i) (ha : ExitStack a) (fetch : memLoad x.ram (a+40) 64 = ret)
    (r : Resources i x.ram) (keep : ∀ q, U q → UsedAt (closedRam x i a) q) :
    Tracked (FsRecovery.Close.Reap.ReleaseP U) Avoid.OtherSite (14 + closeCost x i a) x
      (HandlesDone x i a ret) :=
  (Tracked.journal (U := U)
    (ReapJournal.Checked.SlotModel.ProcessRun.exit_prologue
      pc sp arg ha fetch)).bind fun _ h => atClose peer h ha r keep

theorem procRelease (peer : i ≠ 1) (pc : x.pc = 0x200f70) (sp : x.regs[4] = a+40)
    (arg : x.regs[7] = entryAddr i) (ha : ExitStack a) (fetch : memLoad x.ram (a+40) 64 = ret)
    (r : Resources i x.ram) (keep : ∀ q, U q → UsedAt (releasedRam x i a) q) :
    Tracked (FsRecovery.Close.Reap.ReleaseP U) Avoid.OtherSite (releaseCost x i a) x (Released x i a ret) := by
  have mono := noAlloc_release x i ha
  unfold releaseCost
  apply (handles peer pc sp arg ha fetch r (fun q hq => mono q (keep q hq))).bind
  intro y h
  have small : (cwd y.ram i).toNat < 256 := by rw [h.cwd_eq ha]; exact r.cwd
  have step := ReapJournal.Checked.SlotModel.ProcessRun.exit_directory
    h.pc h.sp h.regs.proc (exit_room ha) small (Nat.le_of_lt pool_size.2.2) (h.valid ha r).inv
  rw [h.ram,h.bp] at step
  apply (Tracked.journal (U := U) step).weaken
  intro z hz
  refine ⟨hz.pc,hz.sp,h.regs.keep hz.keep,(hz.keep 5 (by decide) (by decide)).trans h.bp,
    (hz.keep 12 (by decide) (by decide)).trans h.r12,
    (hz.keep 13 (by decide) (by decide)).trans h.r13,?_,y,h,small,hz⟩
  exact h.saved.frame (exit_area ha) ((hz.stack ha small).mono fun _ hp => hp.1)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Pool
