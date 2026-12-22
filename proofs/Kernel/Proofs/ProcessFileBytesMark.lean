import Kernel.Proofs.ProcessFileBytesObserve
import Kernel.Proofs.ProcessFileBytesStageFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.DwordCompare.Write (Source)
open ProcessFiles (size_read generation_read)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k n : Nat} {C : Prop} {s ret v : Addr} {x y : View} {o : Fin 128} {i : Fin 16}
    {a : PlatformState} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Unwritten.initial (r : Unwritten x o v) (fs : RamfsInv FsRun.poolWords x.ram) :
    r.holds x.ram := by
  have live := r.live
  rw [size_read] at live
  have lim := fs.size r.u.val r.u.isLt
  have idx : r.pos/4096 < 2048 := by omega
  have first := Point.ofSample (u := r.u) fs (.refl _) live
  rw [ProcessFiles.WriteLeaf.sampleAt x.ram r.u idx,← generation_read x.ram r.u] at first
  exact first

abbrev Marked (w : InitialWorld) (C : Prop) (x : View) (o : Fin 128) (v : Addr)
    (e : PlatformEnv) (sig : SignalSchedule) :=
  SlotModel.RamfsWrite.Observed.Tick w C (fun r : Unwritten x o v => r.holds) e sig

abbrev Staging.Track (w : InitialWorld) (C : Prop) (i : Fin 16) :=
  SlotModel.HighCert.FileTrack (CopyGuard.Entry i) w C Staging.Keep (fun _ => False)
    (Staging.emptyLog w)

theorem Staging.mark (hw : valid w)
    (run : Staging.Track w C i n y Q) (handler : SlotModel.Trap.Handler w e sig)
    (ready : SlotModel.HighCert.Ready w e a) (seg : SlotModel.Trap.Segments a)
    (same : Direct.HighCert.Matches (fun _ => False) y (view a))
    (fr : Frame (Resume.StableByte w) y.ram a.cpu.external)
    (kc : SysTransition.kernelCode a.cpu.CS)
    (init : ∀ r : Unwritten x o v, r.holds a.cpu.external) :
    ProcessFiles.Ordinary.Cost e sig (Marked w C x o v e sig) n k a (fun _ d =>
      SlotModel.HighCert.TrapResult (fun _ => False) w e a Q d ∧
      SysTransition.kernelCode d.cpu.CS ∧ ∀ r : Unwritten x o v, r.holds d.cpu.external) := by
  have plan := Staging.follow (k := k) hw run handler ready seg same fr kc
  refine CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.mapState
    (H := fun _ b => ∀ r : Unwritten x o v, r.holds b.cpu.external)
    (Q := Marked w C x o v e sig) plan init ?_) (fun z => ⟨z.1.1,z.1.2,z.2⟩)
  intro j b d obs _ step holds
  refine ⟨⟨step.1,holds⟩,?_⟩
  intro r
  apply Point.frame (holds r)
  intro q hp
  rcases hp with inode | pool
  · exact step.2.1 q (Inodes.metadata q inode)
  exact step.2.2 q pool

theorem Staging.beginMarked (hw : valid w)
    (src : Source w i s ret (view a))
    (run : Staging.Track w C i n (view a) Q) (handler : SlotModel.Trap.Handler w e sig)
    (ready : SlotModel.HighCert.Ready w e a) (seg : SlotModel.Trap.Segments a)
    (kc : SysTransition.kernelCode a.cpu.CS) :
    ProcessFiles.Ordinary.Cost e sig (Marked w C (view a) o v e sig) n k a (fun _ d =>
      SlotModel.HighCert.TrapResult (fun _ => False) w e a Q d ∧
      SysTransition.kernelCode d.cpu.CS ∧ ∀ r : Unwritten (view a) o v, r.holds d.cpu.external) :=
  Staging.mark hw run handler ready seg (.refl _) (.refl _) kc
    (fun r => r.initial src.tables.boot.fs)

end Kernel.Proofs.Direct.ProcessFileBytes
