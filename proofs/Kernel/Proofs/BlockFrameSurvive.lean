import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.FsRecoverySysCloseChannels

namespace Kernel.Proofs.Direct.BlockFrame
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open FsRun (number fileKind object KeepsPipe SameChannels RuntimeTables ChannelEdge ChannelPath)
open SlotModel.FsRecovery.Close (Survivors file_fields active_used)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {s : TraceStates} {k l : Nat} {i : Slot}

theorem Same.of_survivors (le : k ≤ l) (rt : RuntimeTables w (s l).cpu.external)
    (files : Survivors (s k).cpu.external (s l).cpu.external)
    (word : ∀ f, ramReadU32 (s l).cpu.external (Transport.fdAddr link i f) =
      ramReadU32 (s k).cpu.external (Transport.fdAddr link i f))
    (keep : ∀ p : Nat, p < 4 →
      ramReadU32 (s l).cpu.external (Transport.pipeAddr link p) = 1 → KeepsPipe s k l p) :
    Same s i k l := by
  have index (f : Fin 32) : number (s l).cpu.external i f = number (s k).cpu.external i f := by
    unfold number
    rw [FsRun.fd_low,FsRun.fd_low,word f]
  have fields (f : Fin 32) (o : Fin 128) (num : number (s k).cpu.external i f = o.val + 1) :
      fileKind (s l).cpu.external (o.val + 1) = fileKind (s k).cpu.external (o.val + 1) ∧
      object (s l).cpu.external (o.val + 1) = object (s k).cpu.external (o.val + 1) := by
    have held : slotNumber (s l).cpu.external i f = o.val + 1 := by
      rw [FsRun.slot_read]
      exact (index f).trans num
    obtain ⟨_,tag,obj⟩ := files o (FsRun.active_refs rt.balanced held)
    obtain ⟨tk,ok⟩ := file_fields (s k).cpu.external o (idx := o.val+1) rfl
    obtain ⟨tl,ol⟩ := file_fields (s l).cpu.external o (idx := o.val+1) rfl
    exact ⟨tl.symm.trans (tag.trans tk),ol.symm.trans (obj.trans ok)⟩
  refine ⟨index,fields,?_,word⟩
  intro f o num tag boot
  obtain ⟨kind,obj⟩ := fields f o num
  have late := (index f).trans num
  have nz : number (s l).cpu.external i f ≠ 0 := by rw [late]; omega
  have used := active_used rt nz (by rw [late,kind]; exact tag)
  rw [late,obj] at used
  exact FsRun.boot_after boot le (keep _ boot.1 used)

variable {e : PlatformEnv} {sig : SignalSchedule} {init b c : PlatformState} {P : Check}

theorem Interior.span (start : traceWith e sig init k = b) (cov : CoveredPrefix e sig init k)
    (path : Span e sig P k b l c)
    (kernel : ∀ {t a d o}, P t a d o → a.cpu.CPL = 0) :
    Interior (traceWith e sig init) k l := by
  obtain ⟨_,_,steps⟩ := path.traced start cov
  intro j lo hi
  rw [kernel (steps j (by omega) hi)]
  decide

end Kernel.Proofs.Direct.BlockFrame
