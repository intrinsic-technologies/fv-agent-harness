import Kernel.Proofs.NicAdminMacAbort
import Kernel.Proofs.NicExecClear
import Kernel.Proofs.NicAdminMacUser
import Kernel.Proofs.RunMacAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c d : PlatformState} {k l i j n : Nat} {dest : Destination}
  {Q : Resume.Post}

theorem Recovering.beforeReset (h : Recovering b)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (NicExec.ClearStep w e sig) i b k a)
    (write : NicExec.ResetWrite w e sig 0x209454 k a l d)
    (rest : Span e sig Silent l d j c) : Span e sig Silent i b j c := by
  have quiet : Span e sig (NicExec.Quiet w e sig) i b k a :=
    path.map fun _ _ _ _ _ chk => chk.1
  have cfg := path.fold (fun _ x => x.nic.cfg.dma = c6iMetalLayout.nicDma) dma
    (fun _ _ _ _ prev _ chk => by rw [chk.1.tracked.cfg,prev])
  obtain ⟨pre,silent⟩ := h.through dma quiet
  exact (silent.trans (pre.reset cfg write)).trans rest

theorem Continuing.offline (cur : RunMac.Cursor w e sig b₀ i b)
    (reset : b.nic.dev = ResetPhase.resetting.device) : Continuing w e sig b₀ i := by
  refine .inr ⟨?_,cur.fresh.off⟩
  rw [cur.state]
  exact Stopped.reset reset

end Kernel.Proofs.Direct.NicAdmin.Mac
