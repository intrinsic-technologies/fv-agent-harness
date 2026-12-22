import Kernel.Proofs.ProcessFileBlocksFrame
import Kernel.Proofs.ProcessFileRegularBlock
import Kernel.Proofs.ScheduleRunParkWakeFrame
import Kernel.Proofs.ProcessFilesSeek

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (onReads choose ReadByte)
open FsRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem CheckedBlocks.read {m n : Ram} (old : CheckedBlocks m) (fr : Frame ReadByte m n) :
    CheckedBlocks n :=
  old.frame (fr.mono fun _ hp => .inl (.inl hp))

theorem CheckedBlocks.replyFrame : Regular.ReplyFrame CheckedBlocks := by
  intro i m n fr old
  exact old.read (fr.mono fun _ hp => onReads i hp)

theorem CheckedBlocks.wakeFrame : Regular.WakeFrame CheckedBlocks := by
  intro i m n fr old
  exact old.frame ((RunGuardCold.ParkWake.tables fr).mono fun _ hp => .inl hp)

theorem CheckedBlocks.seek [Kernel.Proofs.NetworkConfig] : Regular.AtResult CheckedBlocks SeekAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,_,x,_,_,start,_,_,_,_,_,_,_,_,_,v,ret,vm⟩ := ans
  have pre : Frame ReadByte (traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => ReadByte.input hp).trans
      (start.frame.mono fun _ hp => onReads i hp)
  let q := choose x.ram i x.regs[6] x.regs[2] x.regs[1]
  have post : Frame Metadata (q.update x.ram) c.cpu.external := by
    refine (ret.frame.mono ?_).trans
      (vm.mem.mono fun _ hp => Records.input (TableBytes.records (.inl hp)))
    exact fun _ hp => SlotModel.SysRead.Secure.dispatch_records (TableBytes.records (.inl hp))
  exact ((old.read pre).frame ((q.fields x.ram).mono fun _ hp => .inl hp)).frame post

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
