import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.ProcessFilesMkdirResult
import Kernel.Proofs.ProcessFilesMkdir
import Kernel.Proofs.ProcessFilesReadValue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.FsRun.Paths (OtherRecords)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure DirectoryMade (m n : Ram) (i : Nat) : Prop where
  pos : 0 < i
  bound : i < 256
  free : inoId m i = 0
  other : Frame (OtherRecords i) m n
  tag : inoMode n i &&& 0xf000 = 0x4000
  empty : inoSize n i = 0
  holes : ∀ j, j < 2048 → inoBlk n i j = 0

def MkdirPreserved : Prop :=
  ∀ {P : Ram → Prop}, (∀ {m n}, Frame ReadByte m n → P m → P n) →
    (∀ {m n i}, DirectoryMade m n i → P m → P n) → AtResult P MkdirAt

theorem mkdirRow {P : Ram → Prop} (denied : DenialRow P) (scalar : ScalarRow P)
    (step : AtResult P MkdirAt) : CallRow P (fun nr => nr = 12) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,_,stop⟩ := mkdirResult ent call nr cap next.order (.inl next.user)
  exact scalar ent call cov next le stop.1 stop.2.1 stop.2.2.1 (step ent call stop old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
