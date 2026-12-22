import Kernel.Proofs.FamilyFilesFstatSlot
import Kernel.Proofs.AssemblyRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open RunGuardCold (AnswerReady refusedReady)
open SlotModel.FsRun.FamilyFiles (FileAnswer FileVisit)
open Kernel.Proofs.Direct.ProcessRun (field lm)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k n m : Nat} {i : Fin 16} {ip r : Addr}

theorem visitReady {c l : Nat} {d : PlatformState}
    (p : Here w e sig b (k+1) (traceWith e sig b (k+1)))
    (src : LaterUser w e sig b k (traceWith e sig b k) i)
    (log : UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) (hc : 0 < c)
    (path : Span e sig (PidStep w e sig) (k+1) (traceWith e sig b (k+1)) l d)
    (len : k+1+c ≤ l) (v : FileVisit w e sig b k n i ip r l d) :
    AnswerReady w e sig b (UserResources w) i r l d := by
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨common,reg⟩ := v.commons p.boot src.user chk src.registered
  have h := src.resources
  have start := BootLayout.resourceIssued h.io h.dma v.issued
  have fr := v.records
  have res : UserResources w d := by
    apply h.keep (h.tables.of_present (fr.mono fun _ hq => ⟨hq.records,hq.call i⟩)
      v.result.selected.ready.present)
      (BootLayout.resourcePidSpan p.boot.1 start.1 start.2 v.history)
    exact fr.mono fun _ hq => ⟨hq.records,hq.call i⟩
  have ticks := path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ hit =>
    ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩
  refine ⟨⟨k+1,_,c,p,hc,ticks,len⟩,
    ⟨k,by omega,src.user.cpu.ready.slot.user.cpl⟩,v.result.answer.toAtSchedule,
    ⟨_,v.result.answer.words⟩,v.currentWord,?_,v.result.selected,v.result.data,
    v.conditions,common,reg,v.peers src.peers,res⟩
  exact (ProcessRun.field_load d i (off := 688) (by decide)).trans
    (congrArg UInt32.toBitVec v.runnable)

def FstatBad (s : TraceStates) (k : Nat) (i : Fin 16) : Prop :=
  32 ≤ (regRdi (s k).cpu).toNat ∨
    ((regRdi (s k).cpu).toNat < 32 ∧
      ¬ SlotModel.FsRun.Fcntl.Valid
        (SlotModel.FsRun.Fcntl.file (s k).cpu.external i (regRdi (s k).cpu)))

end Kernel.Proofs.Direct.Assembly.Slice.FamilyFiles
