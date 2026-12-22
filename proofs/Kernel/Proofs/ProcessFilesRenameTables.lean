import Kernel.Proofs.ProcessFilesRenameDelta
import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.ProcessFileRegularLive
import Kernel.Proofs.ProcessFileRegularResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open SlotModel.DwordCompare.Write (position)
open SlotModel.FsRun.Rename.Trace (Payload)
open ProcessView.Files (Description Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr}

theorem RenameAt.descriptions (out : RenameAt w e sig b j i ip t c) :
    Frame (Window 0x211d60 0xc00) (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,h,arr,_,_,_,_,_,_,_,_,_,_,_,rel,answer⟩ := out
  have pre : Frame (Window 0x211d60 0xc00) (traceWith e sig b j).cpu.external h.cpu.external :=
    arr.records.mono fun _ hp => .inr (by unfold Window at hp; omega)
  have files : Frame Registry.fileBytes h.cpu.external c.cpu.external := by
    rcases answer with failed | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ret⟩
    · exact (failed.1.actual rel).result.effect.files
    exact (ret.1.actual rel).result.effect.files
  exact pre.trans (files.mono fun _ hp => .inr (by unfold Window at hp; omega))

namespace Regular

variable {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem LiveTables.renamed (old : LiveTables m) (ino : Payload m n)
    (files : Frame (Window 0x211d60 0xc00) m n) : LiveTables n := by
  constructor
  · intro u active
    have md : inoMode m u.val = inoMode n u.val := ino _ u.isLt active 16 32 (by decide)
    have len : inoSize m u.val = inoSize n u.val := ino _ u.isLt active 8 64 (by decide)
    unfold Node
    rw [← md,← len]
    exact old.nodes u (fun zero => active ((ino.id u.isLt active).symm.trans zero))
  intro k busy u obj active
  have bounds := ofileAddr_bounds k.isLt
  have area : Inside (Window 0x211d60 0xc00) (ofileAddr k.val) 24 :=
    ⟨by omega,by omega,fun _ _ _ => by unfold Window; omega⟩
  have row : (openFile n k).refs = (openFile m k).refs := by
    have first := area.sub 0 4 (by decide)
    rw [BitVec.add_zero] at first
    rw [FsRun.file_read,FsRun.file_read]
    exact congrArg BitVec.toNat (files.load (n := 32) first)
  have kind : ofKind n k.val = ofKind m k.val := files.load (n := 32) (area.sub 4 4 (by decide))
  have object : ofObj n k.val = ofObj m k.val := files.load (n := 32) (area.sub 8 4 (by decide))
  have pos : position n k = position m k := files.load (n := 64) (area.sub 16 8 (by decide))
  have before := old.rows k (by rw [← row]; exact busy) u (by rw [← object]; exact obj)
    (fun zero => active ((ino.id u.isLt active).symm.trans zero))
  have mode : inoMode m u.val = inoMode n u.val := ino _ u.isLt active 16 32 (by decide)
  unfold Row
  rw [← mode,pos]
  constructor
  · intro reg
    exact before.1 (kind.symm.trans reg)
  intro dir
  exact before.2 (kind.symm.trans dir)

theorem renameLiveTables : AtResult LiveTables RenameAt := by
  intro w e sig boot j i n ip t c _ _ ans old
  exact old.renamed ans.payload ans.descriptions

end Regular
end Kernel.Proofs.Direct.ProcessFiles
