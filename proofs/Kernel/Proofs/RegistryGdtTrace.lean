import Kernel.Proofs.EntryRestoreRepScheduled
import Kernel.Proofs.ConsoleRunLeafPlan
import Kernel.Proofs.LoaderBoundaryLive
import Kernel.Proofs.RegistryGdt
import Kernel.Proofs.UserRunTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Gdt
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Direct Direct.EntryRestore Direct.EntryRestore.Rep
open Direct.UserRun (TableFrame)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {o r : StepObs} {k i j : Nat} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {dest : Destination} {job : Wipe}
  {t : BusCpu} {eff : Direct.Effect}

theorem enter (trip : Nmi.LiveRoundTrip w e sig k a d c o r) : TableFrame a d := by
  have hw := trip.raised.world
  have save := Nmi.enter_frame e (raiseSignal (sig k) a)
  rw [(raised_fields (sig k) a).2.2.2.2.1] at save
  exact (save.mono fun _ hp => (fixed hw hp).1.1).trans
    (trip.enter.frame.mono fun _ hp => (fixed hw hp).1.2)

theorem leave (trip : Nmi.LiveRoundTrip w e sig k a d c o r) : TableFrame d c :=
  TableFrame.leave trip.raised.world (enter trip) trip.trip

omit [Kernel.Proofs.NetworkConfig] in
theorem low (hw : valid w) (issue : LoaderBoundary.Issued e (raiseSignal (sig k) a) t eff)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) t c o) : TableFrame a c :=
  (TableFrame.raise a (sig k)).trans
    ((issue.frame.mono fun _ => LoaderBoundary.Workspace.descriptors).trans
      (svc.frame.mono fun _ hp => (fixed hw hp).1.2))

theorem high (h : HighCert.Trace D J w e sig k a c o) : TableFrame a c := by
  cases h with
  | issue step => exact loader_issue step
  | enter _ trip => exact enter trip
  | leave _ trip => exact leave trip

theorem quiet (h : NicExec.Quiet w e sig k a c o) : TableFrame a c := by
  cases h with
  | issue _ step => exact TableFrame.live step
  | enter _ trip => exact enter trip
  | leave trip => exact leave trip

theorem output (h : Console.ReportStep dest w e sig b k a c o) : TableFrame a c := by
  rcases h with ⟨q,_⟩ | pause | ⟨_,⟨_,issued⟩,_⟩
  · exact quiet q
  · exact quiet pause.quiet
  · exact uart issued

theorem report (h : Console.Report.Check dest w e sig b k a c o) : TableFrame a c := by
  rcases h with rpt | ⟨_,cpu⟩
  · exact output rpt
  · exact TableFrame.live cpu.witness

theorem repEnter (pre : Live.Ready w e (normalized a))
    (t : RunNmi.RepRoundTrip w e sig k a d c o r) : TableFrame a d :=
  TableFrame.enter pre.cpu.world (b := a) ⟨pre.precise.dma,pre.precise.ready⟩
    t.trip.enter t.uniformEnter.1

theorem erase (h : Wipe.Checked w e sig job k a c o) : TableFrame a c := by
  cases h with
  | ordinary hit => exact wipe hit
  | enter _ pre t => exact repEnter pre t
  | leave _ pre t => exact TableFrame.leave pre.cpu.world (repEnter pre t) t.trip

theorem reportSpan (path : Span e sig (Console.Report.Check dest w e sig b) i a j c) :
    TableFrame a c :=
  path.fold (fun _ s => TableFrame a s) (Frame.refl _) fun _ _ _ _ prev _ h =>
    prev.trans (report h)

end Kernel.Proofs.Registry.Gdt
