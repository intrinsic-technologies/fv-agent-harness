import Kernel.Proofs.FsSyscallSweep
import Kernel.Proofs.ProcessRunCleanup
import Kernel.Proofs.PrepCleanupReleaseCerts
import Kernel.Proofs.PrepCleanupReleaseDirectory

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open FsRecovery.Close (Room Valid save3 sweepCost sweepMemory Result ReleaseP UsedAt NoAllocation)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources records)
open Direct.FsRun (poolWords pool_size)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {i : Fin 16} {a ret : Addr} {x y z : View} {U : Fin 4 → Prop}

def releasedRam (x : View) (i : Fin 16) (a : Addr) : Ram :=
  FsRecovery.Inode.output (dropCwd (closedRam x i a) i a) (a-8) (a+32)
    (cwd (closedRam x i a) i).toNat

theorem refs_big (c : BitVec 32) :
    (Kernel.Proofs.KernelObjects.Proc.inodeRefs c).toNat = 0x222b00 + 8296 * c.toNat := by
  have hc := c.isLt
  unfold Kernel.Proofs.KernelObjects.Proc.inodeRefs
  rw [BitVec.add_comm]
  simp only [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_setWidth,BitVec.reduceToNat]
  rw [Nat.mod_eq_of_lt (a := c.toNat) (by omega)]
  omega

theorem exit_below (ha : ExitStack a) : (a - 8).toNat = a.toNat - 8 := by
  have := ha.lo
  rw [BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; simp; omega)]
  rfl

theorem noAlloc_dropCwd (m : Ram) (i : Fin 16) (ha : ExitStack a) :
    NoAllocation m (dropCwd m i a) := by
  have f := field_nat i (off := 724) (by decide)
  have g := refs_big (cwd m i)
  have hc := (cwd m i).isLt
  have b := exit_below ha
  have := ha.lo
  have := ha.hi
  unfold dropCwd
  exact ((FsRecovery.Close.noAlloc_below _ _ (by omega)).trans
    (FsRecovery.Close.noAlloc_above _ _ (by omega) (by omega))).trans
    (FsRecovery.Close.noAlloc_above _ _ (by omega) (by omega))

theorem noAlloc_release (x : View) (i : Fin 16) (ha : ExitStack a) :
    NoAllocation (closedRam x i a) (releasedRam x i a) := by
  have b := exit_below ha
  have := ha.lo
  have := ha.hi
  have st : Direct.FsRecovery.Inode.Stack (a-8) := by
    unfold Direct.FsRecovery.Inode.Stack
    omega
  have hc := (cwd (closedRam x i a) i).isLt
  exact (noAlloc_dropCwd _ i ha).trans
    (FsRecovery.Close.noAlloc_inodeOutput _ (by omega) st)

theorem AtClose.sweepAvoid (h : AtClose x i a ret y) (ha : ExitStack a) (r : Resources i x.ram)
    (keep : ∀ q, U q → UsedAt (closedRam x i a) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (closeCost x i a) y (HandlesDone x i a ret) := by
  have st := Room.next (n := 72) (exit_room ha)
  have v : Valid poolWords y.ram := by
    have hv := close_resources ha r
    rw [h.ram]
    exact ⟨hv.fd,hv.balanced,hv.ramfs⟩
  have step := FsRecovery.Close.closeTableAvoid (U := U) (i := i) (dest := 0x200f9b)
    (words := poolWords) v (Nat.le_of_lt pool_size.2.2) st (by decide) h.pc h.sp h.arg h.word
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

theorem exitHandlesAvoid (pc : x.pc = 0x200f70) (sp : x.regs[4] = a+40)
    (arg : x.regs[7] = entryAddr i) (ha : ExitStack a) (fetch : memLoad x.ram (a+40) 64 = ret)
    (r : Resources i x.ram) (keep : ∀ q, U q → UsedAt (closedRam x i a) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (14 + closeCost x i a) x
      (HandlesDone x i a ret) :=
  (FsRecovery.Close.ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.ProcessRun.exit_prologue
      pc sp arg ha fetch)).bind fun _ h => h.sweepAvoid ha r keep

theorem exitReleaseAvoid (pc : x.pc = 0x200f70) (sp : x.regs[4] = a+40)
    (arg : x.regs[7] = entryAddr i) (ha : ExitStack a) (fetch : memLoad x.ram (a+40) 64 = ret)
    (r : Resources i x.ram) (keep : ∀ q, U q → UsedAt (releasedRam x i a) q) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (releaseCost x i a) x (Released x i a ret) := by
  have mono := noAlloc_release x i ha
  unfold releaseCost
  apply (exitHandlesAvoid pc sp arg ha fetch r (fun q hq => mono q (keep q hq))).bind
  intro y h
  have small : (cwd y.ram i).toNat < 256 := by rw [h.cwd_eq ha]; exact r.cwd
  have step := Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.ProcessRun.exit_directory
    h.pc h.sp h.regs.proc (exit_room ha) small (Nat.le_of_lt pool_size.2.2) (h.valid ha r).inv
  rw [h.ram,h.bp] at step
  apply (FsRecovery.Close.ReleaseP.ofJournal (U := U) step).weaken
  intro z hz
  refine ⟨hz.pc,hz.sp,h.regs.keep hz.keep,(hz.keep 5 (by decide) (by decide)).trans h.bp,
    (hz.keep 12 (by decide) (by decide)).trans h.r12,
    (hz.keep 13 (by decide) (by decide)).trans h.r13,?_,y,h,small,hz⟩
  exact h.saved.frame (exit_area ha) ((hz.stack ha small).mono fun _ hp => hp.1)

theorem Released.releasedRam (h : Released x i a ret z) : z.ram = releasedRam x i a := by
  obtain ⟨y,hy,_,hd⟩ := h.trace
  rw [hd.ram,hy.ram,hy.bp]
  rfl

end Kernel.Proofs.Direct.SlotModel.ProcessRun
