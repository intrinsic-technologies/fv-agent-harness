import Kernel.Proofs.ProcessFileRegularCountRelease
import Kernel.Proofs.ProcessFileRegularResult
import Kernel.Proofs.ProcessFilesClose
import Kernel.Proofs.ProcessFilesDup
import Kernel.Proofs.SysCallDup2HandlerRetention
import Kernel.Proofs.SysCallDup2Bridge
import Kernel.Proofs.SysCallDup2Typed

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open SlotModel.FsRun.Dup2
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem slotAccount {m : Ram} {i : Fin 16} {d : Addr} (old : account m)
    (small : d.toNat < 32) (a : BitVec 16) (b : BitVec 8) :
    account (SlotModel.FsRun.Fcntl.put m i d a b) := by
  refine stable ((put_outside (p := i) small m a b).mono ?_) old
  intro p hp win
  have loc := SlotModel.FsRun.Fcntl.slot_nat i small
  unfold Window at win
  rcases hp with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · omega
  · unfold Window at row
    omega
  · unfold Window at cwd
    omega
  · unfold Window at state
    omega

theorem incrementAccount {m : Ram} {n : BitVec 16} (old : account m)
    (ok : SlotModel.FsRun.Fcntl.Valid n)
    (live : (openFile m ⟨n.toNat-1,by have := ok.2; omega⟩).refs ≠ 0)
    (lim : ∀ j, (openFile m j).refs ≤ 512) :
    account (SlotModel.FsRun.Fcntl.counted m n) := by
  have addr := SlotModel.FsRun.Fcntl.ref_nat ok
  have hi := ok.2
  have fr := SlotModel.FsRun.Fcntl.counted_frame m ok
  have low : Frame (fun p => p.toNat < 0x211d60) m (SlotModel.FsRun.Fcntl.counted m n) := by
    refine fr.mono ?_
    intro p hp bad
    unfold Window at bad
    omega
  have fixed (u : Nat) (hu : u < 256) :
      ProcessFilePool.Accounting.Same m (SlotModel.FsRun.Fcntl.counted m n) u :=
    ProcessFilePool.Accounting.Same.off hu (counted_wf m ok) (.inl (by omega))
  refine kept old (fun u hu => (fixed u hu).2) (fun u hu => (fixed u hu).1) ?_ ?_
  · apply sameDescriptions
    intro k
    refine ⟨?_,counted_fields ok m k⟩
    constructor
    · intro zero
      apply Classical.byContradiction
      intro was
      exact refs_counted' ok k (lim k) was zero
    intro zero
    apply Classical.byContradiction
    intro busy
    exact (counted_survivors ok live k busy).1 zero
  refine sameDirs ?_ (ProcessFilePool.Accounting.cwdLow low)
  intro i
  have eq : SlotModel.Schedule.stateWord (SlotModel.FsRun.Fcntl.counted m n) i =
      SlotModel.Schedule.stateWord m i := ProcessFilePool.Accounting.stateLow low i
  unfold active
  rw [eq]

theorem sourceAccount {x y : View} {i : Fin 16}
    (old : account x.ram) (caller : SlotModel.FsRun.Fcntl.Caller x i 0x200cae)
    (bal : FsRun.Balanced x.ram) (body : Body x y) (ok : ¬ Early x i) :
    account (SlotModel.FsRun.Fcntl.counted (frame (x.regs[4]-40) y)
      (SlotModel.FsRun.Fcntl.file y.ram i y.regs[6])) := by
  obtain ⟨small,_,valid⟩ := notEarly ok
  have first : account (frame (x.regs[4]-40) y) := by
    obtain ⟨area,low⟩ := stackArea caller.stack
    have before : account y.ram := by rw [body.ram]; exact old
    refine stable ((frame_frame area y).mono ?_) before
    intro p hp win
    have := (inside hp).2
    unfold Window at win
    omega
  refine incrementAccount first (by rw [file_body body]; exact valid)
    (source_live body caller bal small valid) ?_
  intro k
  rw [frame_refs body caller k]
  exact refs_bound bal k

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
