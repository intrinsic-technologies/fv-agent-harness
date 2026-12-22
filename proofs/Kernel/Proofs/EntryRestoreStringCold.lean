import Kernel.Proofs.EntryRestoreStringDevices
import Kernel.Proofs.PagingInit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff.StringReady
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Nat} {o : StepObs}

theorem replayES (he : EnvValid c6iMetalLayout e) (edge : Edge e sig i a c o)
    (check : BootPair.ReplayCheck w e (raiseSignal (sig i) a)) : c.cpu.ES = a.cpu.ES := by
  cases check with
  | issue proof =>
    obtain ⟨_,site,g⟩ := proof.site
    obtain ⟨_,_,step,actual⟩ := Verified.issue site.checked proof.boundary proof.clear site.bytes g
    exact (LoaderBoundary.issuedFields edge step actual).1
  | enter ready ctx pending =>
    have step := (Nmi.uniform_enter ready ctx pending).1
    rw [← (PlatformStepResult.next.inj (step.retire.symm.trans edge)).1]
    exact LoaderBoundary.raiseES (sig i) a
  | leave paused =>
    have step := (Nmi.uniform_leave paused he).1
    rw [← (PlatformStepResult.next.inj (step.retire.symm.trans edge)).1]
    exact LoaderBoundary.raiseES (sig i) a

theorem coldES (hb : Booted pin w e b) (h : ColdPhase.At w e sig b i a) :
    a.cpu.ES = b.cpu.ES :=
  h.path.fold (fun _ x => x.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev edge step => (replayES hb.2.1 edge step.replay).trans prev)

theorem paging (hb : Booted pin w e b) (pg : Paging.Exit w e sig b i) :
    StringReady (traceWith e sig b i) := by
  refine ⟨?_,?_⟩
  · rw [coldES hb pg.2.2.1]
    exact (boot hb).es
  · rw [pg.2.2.2.flags]
    rfl

end Kernel.Proofs.Direct.EntryRestore.Handoff.StringReady
