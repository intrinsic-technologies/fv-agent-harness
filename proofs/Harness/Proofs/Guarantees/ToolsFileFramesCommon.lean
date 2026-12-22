import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.Guarantees.OccupancyFiles
import Harness.Proofs.ProcessWorkspaceStartViewDispatch
import Harness.Proofs.ProcessWorkspaceStartViewFileWriteTables
import Harness.Proofs.ProcessWorkspaceStartViewFileOpenTables
import Harness.Proofs.ProcessWorkspaceStartViewCloseTables
import Harness.Proofs.ProcessWorkspaceStartViewFileStatTables
import Harness.Proofs.ProcessWorkspaceStartViewFileChmodTables
import Harness.Proofs.ProcessWorkspaceStartViewFileListDirectoryTables
import Harness.Proofs.ProcessWorkspaceStartViewFileMkdirTables
import Harness.Proofs.ProcessWorkspaceStartViewFileRenameTables
import Harness.Proofs.ProcessWorkspaceStartViewFileForkTables
import Harness.Proofs.ProcessWorkspaceStartViewFileDupTables
import Kernel.Proofs.ProcessFilesDomainComplete
import Kernel.Proofs.ProcessForkReply
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open JobChannel.HTTPS.Agent Harness.Spec.Runtime
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Proofs.Direct
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall PidStep)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {i : Fin 16} {j t n k : Nat} {ip : Addr}

local notation "checkedTrace" => Kernel.Proofs.Checked.Execution.traceWith

theorem toolsPidSlots (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (issued : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (checkedTrace e sig b (j+1)) k a) :
    Frame (c6iMetalLayout.slotRange i).contains (checkedTrace e sig b j).cpu.external a.cpu.external := by
  have hw := ent.here.boot.1
  refine Frame.trans ?_ ((ProcessFiles.pidReads issued.env hw pre i).mono fun _ hp => .inl hp)
  rw [issued.call.result]
  exact SlotModel.SysTransition.callSlot hw ent.src.user.cpu.conditions.precise e (sig j) n ip i

private theorem toolsResultBytes {num m : Nat} (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : ProcessView.nr (traceWith e sig b) j = num)
    (arr : ProcessFiles.Arrived w e sig b j i ip (ProcessView.nr (traceWith e sig b) j)
      m (traceWith e sig b m))
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (body : ∀ {n : Nat} {pc : Addr},
      PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n pc → (checkedTrace e sig b j).cpu.GPR[0].toNat = num →
      (ProcessFiles.CheckedNumber num →
        ProcessRun.field (checkedTrace e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) →
      ProcessFiles.Domain (checkedTrace e sig b j).cpu.external →
      j < t → (checkedTrace e sig b t).cpu.RIP = 0x200cae →
      ∃ u ≤ t, ProcessView.Files.Applied (checkedTrace e sig b) j u ∧
        Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
          ¬ ProcessView.output (checkedTrace e sig b j) i p)
          (checkedTrace e sig b j).cpu.external (checkedTrace e sig b u).cpu.external) :
    Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
      ¬ ProcessView.output (traceWith e sig b j) i p)
      (traceWith e sig b m).cpu.external (traceWith e sig b t).cpu.external := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have numAt : (checkedTrace e sig b j).cpu.GPR[0].toNat = num := by
    rw [← pre]
    exact nr
  have seen := app.pc
  rw [sim.state cov] at seen
  have found : ∃ u ≤ t, ProcessView.Files.Applied (checkedTrace e sig b) j u ∧
      Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
        ¬ ProcessView.output (checkedTrace e sig b j) i p)
        (checkedTrace e sig b j).cpu.external (checkedTrace e sig b u).cpu.external := by
    by_cases deny : ProcessFiles.CheckedNumber num ∧
        ProcessRun.field (checkedTrace e sig b j) i ProcessRun.lm.procFsCapOff = 0
    · have checked := deny.1
      rw [← numAt] at checked
      obtain ⟨u,le,applied,_,_,path,_,reply,_⟩ :=
        ProcessFiles.denialResult issued checked deny.2 app.order (.inr seen)
      have slots := toolsPidSlots ent issued path
      have tail := ProcessFiles.forkReplyReads issued.env ent.here.boot.1 reply i
      exact ⟨u,le,applied,fun p hp => (tail p (.inl hp.1)).trans (slots p hp.1)⟩
    have dom := ProcessFiles.domainAtCall boot (cov.mono app.order) call
    rw [pre] at dom
    exact body ent issued numAt (fun ck cap => deny ⟨ck,cap⟩) dom app.order seen
  obtain ⟨u,le,applied,fr⟩ := found
  have same := ProcessFiles.unique (ProcessFiles.physicalApplied sim (cov.mono le) applied) app
  subst u
  obtain ⟨_,_,path,_,hist,_⟩ := arr
  have start := hist.fold (fun _ x => Frame (c6iMetalLayout.slotRange i).contains
    (checkedTrace e sig b j).cpu.external x.cpu.external) (toolsPidSlots ent issued path)
    fun _ _ _ _ prev _ hit => prev.trans ((SlotModel.ClockRow.checkedOutside hit.1.kernel).mono
      (SlotModel.NanoTime.slot_outside ent.here.boot.1 i))
  rw [sim.state cov,pre]
  exact fun p hp => (fr p hp).trans (start p hp.1).symm

theorem toolsFileFrameOfDomain {num : Nat} (mem : num ∈ [1,4,5,8,10,11,12,15,22,28])
    (body : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
      {i : Fin 16} {j t n : Nat} {pc : Addr},
      PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n pc → (checkedTrace e sig b j).cpu.GPR[0].toNat = num →
      (ProcessFiles.CheckedNumber num →
        ProcessRun.field (checkedTrace e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) →
      ProcessFiles.Domain (checkedTrace e sig b j).cpu.external →
      j < t → (checkedTrace e sig b t).cpu.RIP = 0x200cae →
      ∃ u ≤ t, ProcessView.Files.Applied (checkedTrace e sig b) j u ∧
        Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
          ¬ ProcessView.output (checkedTrace e sig b j) i p)
          (checkedTrace e sig b j).cpu.external (checkedTrace e sig b u).cpu.external) :
    AfterStart (fun r k n => ∀ i j l, k ≤ j → l ≤ k+n →
      ProcessView.Next r.state i j l → ProcessView.Call large r.state i j →
      ProcessView.Registers r.state j l → ProcessView.Files.Number (r.state j) i →
      ProcessView.nr r.state j = num →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)) := by
  intro r ed run k n first cov i j l lo hi next call regs number nr
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have issued : ProcessView.Call pin r.state i j := by rw [pin_eq_pinned]; exact call
  have files : ProcessView.Files.History pin r.state k (k+n) := by
    rw [pin_eq_pinned]
    exact (Harness.Proofs.Headline.occupancyFiles.1 r ed run _ cov).history k n first rfl
  obtain ⟨m,t,ip,jm,mt,tl,arr,applied,ax,iff⟩ :=
    fileFrameInterval boot (cov.mono hi) files lo hi issued number next
  apply iff.mpr
  refine ⟨?_,toolsResultBytes boot (cov.mono (Nat.le_trans (Nat.le_of_lt tl) hi)) issued
    nr arr applied body⟩
  have nums : ProcessView.nr r.state j ∈ [1,4,5,8,10,11,12,15,22,28] := by rw [nr]; exact mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nums
  rcases nums with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  · exact fileWriteTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileOpenTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileCloseTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileStatTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileChmodTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileListDirectoryTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileMkdirTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileRenameTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileForkTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax
  · exact fileDupTables boot (cov.mono hi) issued next regs number eq jm mt tl arr applied ax

theorem toolsFileFrameOfResult {num : Nat} (mem : num ∈ [1,4,5,8,10,11,12,15,22,28])
    (body : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
      {i : Fin 16} {j t n : Nat} {pc : Addr},
      PhysicalEntry LiveQueueVisits w e sig b j i →
      IssuedCall w e sig b j i n pc → (checkedTrace e sig b j).cpu.GPR[0].toNat = num →
      (ProcessFiles.CheckedNumber num →
        ProcessRun.field (checkedTrace e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) →
      j < t → (checkedTrace e sig b t).cpu.RIP = 0x200cae →
      ∃ u ≤ t, ProcessView.Files.Applied (checkedTrace e sig b) j u ∧
        Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
          ¬ ProcessView.output (checkedTrace e sig b j) i p)
          (checkedTrace e sig b j).cpu.external (checkedTrace e sig b u).cpu.external) :
    AfterStart (fun r k n => ∀ i j l, k ≤ j → l ≤ k+n →
      ProcessView.Next r.state i j l → ProcessView.Call large r.state i j →
      ProcessView.Registers r.state j l → ProcessView.Files.Number (r.state j) i →
      ProcessView.nr r.state j = num →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i)) := by
  apply toolsFileFrameOfDomain mem
  intro w e sig b i j t n pc ent issued number allowed _dom order seen
  exact body ent issued number allowed order seen

end Harness.Proofs.ProcessWorkspace.StartView
