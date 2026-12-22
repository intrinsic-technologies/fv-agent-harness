import Kernel.Proofs.ProcessFilePoolOpenRollback
import Kernel.Proofs.ProcessFilePoolOpenSuccess
import Kernel.Proofs.ProcessOutOpenTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records poolWords)
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState} {k : Nat}
  {rs : Direct.ProcessRun.Regs} {m : Ram} {z y u x : View} {p : Fin 16} {i : Nat}

theorem tailPlan {d : Fin 32} (put : InodePutIntact) (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a)) (rt : RuntimeTables w x.ram) (hi : i < 256)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10)
    (proc : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (fd : x.regs[2] = BitVec.ofNat 64 d.val) (before : Open.Saved rs x.ram)
    (free : slotNumber x.ram p d = 0) (key : Open.Mode.bits x.ram i ≠ 0x4000 → i ≠ 2)
    (lo : x.regs[13].setWidth 32 ≠ 0 → 4 ≤ i ∧ 3 ≤ (inoParent x.ram i).toNat) :
    ∃ cost, Returned e sig Step cost k a (TailEnd w e sig b k a rs x i p d) := by
  have work : Open.Mode.bits x.ram i ≠ 0x4000 → i ≠ 3 := by
    intro nb e
    rw [e] at nb
    exact nb rt.dir.mode
  have low : Open.Mode.bits x.ram i ≠ 0x4000 → 3 ≤ i := by
    intro nonDir
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | ok
    · exact (nonDir (by unfold Open.Mode.bits; rw [rt.boot.key.root_mode]; decide)).elim
    · exact (nonDir (by unfold Open.Mode.bits; rw [rt.boot.key.dir_mode]; decide)).elim
    · exact (key nonDir rfl).elim
    · exact ok
  cases selected : Open.Mode.choice x with
  | some j =>
    have success := Open.Mode.Pool.success (words := poolWords) (p := p) (d := d) low hi (by unfold poolWords; decide)
      rt.boot.fs pc sp bp proc ino fd before selected
    refine Pool.maskStep (b := b) handler rd kc mt success (fun hit => Pool.disjoint mt free selected hit) ?_
    rintro l c v seg out rel
    exact ⟨0,Returned.here ⟨seg,v,⟨.ok selected out,successTables rt hi key work free out,free⟩,rel⟩⟩
  | none =>
    by_cases old : x.regs[13].setWidth 32 = 0
    · have failure := Open.Mode.Pool.existingError
        hi pc sp bp ino old before selected
      refine Pool.maskStep (b := b) handler rd kc mt failure (by rintro _ _ ⟨_,eq,_⟩; cases eq) ?_
      rintro l c v seg out rel
      exact ⟨0,Returned.here ⟨seg,v,⟨.full selected old out,exhaustedTables hi rt out,free⟩,rel⟩⟩
    · obtain ⟨lo4,_⟩ := lo old
      obtain ⟨cost,path⟩ := Pool.rollbackPlan (words := poolWords) (b := b) (k := k) put handler rd kc mt hi
        (by unfold poolWords; decide) rt.boot.fs pc sp bp ino old before selected
      refine ⟨cost,Returned.weaken path ?_⟩
      rintro l c ⟨seg,v,out,rel⟩
      exact ⟨seg,v,⟨.undo selected old out,failedTables lo4 hi rt out,free⟩,rel⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

copy_replay Kernel.Proofs.FilePoolOpenTail [
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Returned,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Step =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.Step,
  Kernel.Proofs.Direct.ProcessOutside.InodePut =>
    Kernel.Proofs.Direct.ProcessOutside.InodePutIntact,
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.tailPlan =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool.tailPlan
] in
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.existingTailPlan
  Kernel.Proofs.Direct.ProcessOutside.OpenVisit.createdTailPlan
