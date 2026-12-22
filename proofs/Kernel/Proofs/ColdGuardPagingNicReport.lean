import Kernel.Proofs.ColdGuardPagingNicExchange
import Kernel.Proofs.ColdGuardPagingNicTx
import Kernel.Proofs.BootContinuationToReport
import Kernel.Proofs.RunGuardJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j k l t : Nat} {o : StepObs}

theorem NicAdmin.ReadCheck.beforeConsole (h : NicAdmin.ReadCheck w e sig i b c o)
    (edge : Edge e sig i b c o) : NicExec.BeforeConsole i b c o := by
  rcases h with cpu | dma | load | bar
  · exact cpu.1.beforeConsole
  · exact NicExec.beforeFlow edge dma
  · exact NicExec.beforeLoad load
  · exact NicExec.beforeBar bar

theorem BootPair.BeforeReport.read (pre : BootPair.BeforeReport w e sig model k i b)
    (path : Span e sig (NicAdmin.ReadCheck w e sig) i b j c)
    (live : NicBar.Ready w e c)
    (frame : Frame (Registry.nicFixed w) b.cpu.external c.cpu.external) :
    BootPair.BeforeReport w e sig model k j c :=
  pre.through (path.map fun _ _ _ _ edge chk => chk.beforeConsole edge) live.toReady frame

theorem RunGuardCold.Response.reportInput (out : RunGuardCold.Response w e sig model l a i b)
    (hb : Booted pin w e model) (start : NicExec.Start w e a) :
    NicExec.Counters b.cpu.external ∧
    ∃ k, 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧ BootPair.BeforeReport w e sig model k i b := by
  obtain ⟨r,d,_,before,bar⟩ := out.boot.history
  obtain ⟨k,lo,hi,session,_⟩ := out.timed
  have serial := (start.serial hb out.ingress.start).through
    (out.ingress.path.map (fun _ _ _ _ _ h => h.beforeConsole))
    out.boot.read.ready.toReady out.boot.read.frame
  exact ⟨start.counters before bar,k,lo,hi,serial,session,out.boot.kept⟩

end Kernel.Proofs.Direct
