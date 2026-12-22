import Kernel.Proofs.RunServiceAsync
import Kernel.Proofs.RunServiceRxEmpty
import Kernel.Proofs.RunMacEarly

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {d : Ena.Device} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b a x y c : PlatformState} {i j k : Nat} {t u : BusCpu} {o : StepObs}
  {w : InitialWorld} {J : Strengthening} {I : Invariant}

theorem noQueue (idle : d.rx = none) (cfg : Ena.Config) (m : Ram)
    (f : Option ByteArray) (i : Ena.Input) :
    Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m f i = beginStep cfg d m := by
  apply rx_unavailable_async
  intro q hit
  rw [idle] at hit
  contradiction

def BeforeRx (e : PlatformEnv) (x : PlatformState) (t : BusCpu) : Prop :=
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)
  io.nic.rx = none ∨ io.nic.ctrl.rxPool = []

theorem BeforeRx.ofAbsent (idle : (complete e x t).1.nic.dev.rx = none) :
    BeforeRx e x t := by
  let i := e.nicInput x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
  left
  have async := RunService.async x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) i
  cases eq : io.nic.rx with
  | none => rfl
  | some q =>
    obtain ⟨_,_,hit⟩ := async.queue q eq
    have bad := idle.symm.trans hit
    cases bad

theorem BeforeRx.complete_eq (h : BeforeRx e x t) (rx : Rx) :
    complete (withRx e rx) x t = complete e x t := by
  let i := e.nicInput x.stepNum
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
  have same (f : Option ByteArray) :
      Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg io.nic io.ram f i = beginStep x.nic.cfg io.nic io.ram := by
    rcases h with off | pool
    · exact noQueue off _ _ _ _
    · exact rx_empty_async pool _ _ _ _
  let finish := fun (s : Kernel.Proofs.Checked.Ena.Step x.nic.cfg io.ram) =>
    (({cpu := {t with external := s.ram},nic := ⟨x.nic.cfg,s.nic⟩,stepNum := x.stepNum + 1,
       tsc := tscAfter e x 1,rxCursor := x.rxCursor + s.rxFrames.length} : PlatformState),
     ({portReads := extractNewPortReads x.cpu.traceEventsRev.length t.traceEventsRev,
       portWrites := extractNewPortWrites x.cpu.traceEventsRev.length t.traceEventsRev,
       mmioWrites := io.mmioWrites,txFrames := io.txFrames,rxFrames := s.rxFrames,
       uartWrites := t.external.writesRev.reverse,deviceJournal := io.journal ++ s.journal} : StepObs))
  exact congrArg finish ((same (rx x.stepNum)).trans (same (e.rxFrames x.stepNum)).symm)

theorem BeforeRx.edge (h : BeforeRx e (raiseSignal (sig k) x) t)
    (issue : BusStep e (raiseSignal (sig k) x) t) (edge : Edge e sig k x c o) :
    ColdRx e sig k x c o := by
  intro rx
  have right : BusStep (withRx e rx) (raiseSignal (sig k) x) t := issue
  unfold Edge at *
  rw [right.retire,h.complete_eq rx,← issue.retire]
  exact edge

theorem absent (edge : Edge e sig k x c o) (idle : c.nic.dev.rx = none) :
    ColdRx e sig k x c o := by
  obtain ⟨t,issue,rfl,rfl⟩ := retired_iff.mp edge
  exact (BeforeRx.ofAbsent (e := e) (x := raiseSignal (sig k) x) (t := t) idle).edge issue edge

end Kernel.Proofs.Direct.RunIngress
