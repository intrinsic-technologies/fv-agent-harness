import Kernel.Proofs.ProcessFilesRenameTransition
import Kernel.Proofs.ProcessFilesRenameData
import Kernel.Proofs.ProcessFilesMkdirDelta

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessFiles (generation_read size_read block_read poolAddress)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem Accepted.payload {i : Fin 16} {m n : Ram} (ok : Accepted i m n) : Payload m n := by
  obtain ⟨_,hi,_,_,_,_,_,same | moved⟩ := ok
  · rw [same.2]
    exact .table (.refl _)
  exact moved.2.2.payload hi

theorem Payload.delta {x y : PlatformState} {p : Fin 16}
    (f : Payload x.cpu.external y.cpu.external)
    (fs : RamfsInv Direct.FsRun.poolWords x.cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external) :
    Delta x y p := by
  intro u live
  rw [generation_read] at live
  have same : generation y.cpu.external u = generation x.cpu.external u := by
    rw [generation_read,generation_read,f.id u.isLt live]
  refine ⟨fun ch => (ch same).elim,fun _ ch => (ch ?_).elim⟩
  have len : inoSize x.cpu.external u.val = inoSize y.cpu.external u.val :=
    f u.val u.isLt live 8 64 (by decide)
  apply List.ext_getElem
  · simp only [contents,List.length_ofFn,size_read,len]
  intro pos _ lt
  rw [contents,List.length_ofFn,size_read] at lt
  have limit := fs.size u.val u.isLt
  have idx : pos / 4096 < 2048 := by omega
  simp only [contents,List.getElem_ofFn,byte,block_read _ u idx,← f.block u.isLt live idx]
  split
  · rfl
  · unfold ramReadByte
    exact congrArg (fun v : Option UInt8 => v.getD 0)
      (pool _ (poolAddress (pos := pos) (fs.blk _ _ u.isLt idx)))

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.Rename.Trace (Payload)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h : PlatformState} {i : Fin 16} {j t l : Nat} {ip : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem Arrived.renameTable (arr : Arrived w e sig b j i ip 15 l h) :
    Frame (Window 0x222ae0 0x206800) (traceWith e sig b j).cpu.external h.cpu.external := by
  refine arr.scalar.tables.mono ?_
  intro p hp
  exact .inl (.inr ⟨hp.1,by unfold Window at hp; omega⟩)

theorem RenameAt.payload (out : RenameAt w e sig b j i ip t c) :
    Payload (traceWith e sig b j).cpu.external c.cpu.external := by
  have keep {m n : Ram} (fr : Frame SlotModel.SysSeek.ReadByte m n) : Payload m n :=
    .ofSurvive (.of_agree (rowMeta fr))
  rcases out.transition with fr | ⟨_,_,_,before,_,_,_,_,_,_,accepted,after⟩
  · exact keep fr
  exact ((keep before).trans accepted.payload).trans (keep after)

theorem RenameAt.delta (out : RenameAt w e sig b j i ip t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) :
    ProcessView.Files.Delta (traceWith e sig b j) c i := by
  apply out.payload.delta ent.src.resources.tables.boot.fs
  obtain ⟨_,_,_,_,h,arr,path,_⟩ := out
  have world := ent.here.boot.1
  have initial : Frame c6iMetalLayout.ramfsPool.contains
      (traceWith e sig b j).cpu.external (traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  refine initial.trans (arr.pool.trans ?_)
  exact path.fold (fun _ x => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external x.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans (pathPool world hit.1)

end Kernel.Proofs.Direct.ProcessFiles
