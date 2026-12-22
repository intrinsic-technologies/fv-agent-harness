import Kernel.Proofs.ProcessFileBytesCoupled
import Kernel.Proofs.ProcessFileBytesSites
import Kernel.Proofs.ProcessFilesWriteLeafSpliceProof

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.RamfsWrite
open SlotModel.DwordCompare.Write (Source Regular FileEntry fileIndex filePos)
open ProcessFiles (size_read generation_read)
open ProcessFiles.WriteLeaf (Owned sampleFrame poolBuffer poolOffset)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

structure Unwritten (x : View) (o : Fin 128) (v : Addr) where
  u : ProcessView.Files.Inode
  pos : Nat
  live : pos < ProcessView.Files.size x.ram u
  miss : ¬ (u.val = fileIndex x o ∧ 0 < v.toInt ∧
    (filePos x.ram o).toNat ≤ pos ∧ pos < (filePos x.ram o).toNat + v.toNat)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {s ret v : Addr} {x y : View} {o : Fin 128} {i : Fin 16} {C : Prop} {n : Nat}

def Unwritten.holds (r : Unwritten x o v) : Ram → Prop :=
  Point r.u r.pos (ProcessView.Files.generation x.ram r.u) (ProcessView.Files.byte x.ram r.u r.pos)

theorem Unwritten.track (r : Unwritten x o v)
    (hw : valid w) (src : Source w i s ret x) (reg : Regular x i o)
    (entry : FileEntry x i s ret o y) (own : Owned x.ram)
    (plan : Prediction (fileIndex x o) x.ram (filePos x.ram o)
      (SlotModel.DwordCompare.Write.size x) n v) :
    ByteTrack w C SlotModel.SysTransition.PhysKeep r.holds n y (fun z => r.holds z.ram) := by
  have fs := src.tables.boot.fs
  have live := r.live
  rw [size_read] at live
  have limit := fs.size r.u.val r.u.isLt
  have idx : r.pos/4096 < 2048 := by omega
  have pool : PoolFrame x.ram y.ram :=
    entry.frame.mono fun _ hp => ⟨poolBuffer src.area x hp,poolOffset o hp⟩
  have run := plan.observe (C := C) (u := r.u) hw (physAway w)
    (fileStart src reg entry) own fs live r.miss
  rw [sampleFrame fs r.u.isLt idx pool,ProcessFiles.WriteLeaf.sampleAt x.ram r.u idx,
    ← generation_read x.ram r.u] at run
  exact run.weaken fun _ z => z.2

variable [Kernel.Proofs.NetworkConfig]

theorem observedBody (hw : valid w) (C : Prop)
    (handler : SlotModel.Trap.Handler w e sig)
    (src : Source w i s ret x) (reg : Regular x i o) (own : Owned x.ram) :
    ∃ n v, 0 < n ∧ CountOrFull v ∧
      ∀ {k : Nat} {b : PlatformState} {y : View}, FileEntry x i s ret o y →
        SlotModel.HighCert.Ready w e b → SlotModel.Trap.Segments b →
        HighCert.Matches (fun _ => False) y (view b) →
        Frame (Resume.StableByte w) y.ram b.cpu.external → SysTransition.kernelCode b.cpu.CS →
        ProcessFiles.Ordinary.Cost e sig (Observed.Tick w C
          (fun r : Unwritten x o v => r.holds) e sig)
          n k b (fun _ c => SlotModel.HighCert.TrapResult (fun _ => False) w e b
            (Recorded w y (s-64) (fileIndex x o) x.ram v) c ∧
            SysTransition.kernelCode c.cpu.CS ∧ ∀ r : Unwritten x o v, r.holds c.cpu.external) := by
  obtain ⟨n,v,pos,small,plan,sites⟩ := paired hw C src reg
  refine ⟨n,v,pos,small,?_⟩
  intro k b y entry ready seg same fr kc
  refine Observed.follow (P := fun r : Unwritten x o v => r.holds) hw (sites y entry)
    (fun r => r.track hw src reg entry own plan) ?_ handler ready seg same fr kc
  intro r m t h f
  exact Point.stable hw h f

end Kernel.Proofs.Direct.ProcessFileBytes
