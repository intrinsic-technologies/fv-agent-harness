import Kernel.Proofs.ProcessFileStatWords
import Kernel.Proofs.ProcessFileRegularDispatch
import Kernel.Proofs.ProcessFileRegularFrame
import Kernel.Proofs.FamilyFilesChmodTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte onReads)
open SlotModel.FsRun.FamilyFiles (scratchRecords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem StatStop.reads {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {j t : Nat} {i : Fin 16} {ip : Addr}
    (out : StatStop w e sig b j i ip t c) :
    Frame ReadByte (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨_,_,h,arr,_,_,_,_,fr,_⟩ := out
  obtain ⟨_,_,_,src,_,_,_,_,_,_,_,_,fresh,hd,mt⟩ := arr
  have initial : Frame ReadByte (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => ReadByte.input hp).trans
      ((RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => onReads i hp)
  refine initial.trans ((scratchRecords fr).mono ?_)
  rintro p (hp | hp)
  · exact hp.records
  exact ⟨by omega,by omega⟩

namespace Regular

theorem statTables : AtResult Tables StatStop := by
  intro w e sig b j i n ip t c _ _ out old
  exact old.frame (StatStop.reads out)

theorem statRow {P : Ram → Prop} (denied : DenialRow P) (scalar : ScalarRow P)
    (step : AtResult P StatStop) : CallRow P (fun nr => nr = 8) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,_,out⟩ := statVisitResult ent call nr cap statSigned next.order (.inl next.user)
  exact scalar ent call cov next le out.1.1 out.1.2.1 out.1.2.2 (step ent call out old)

end Regular
end Kernel.Proofs.Direct.ProcessFiles
