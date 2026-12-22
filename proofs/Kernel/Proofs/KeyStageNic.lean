import Kernel.Proofs.KeyStageNicBar
import Kernel.Proofs.BootContinuationRamfs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {k i j : Nat} {o : StepObs}

theorem NicExec.Guarded.staging (h : NicExec.Guarded w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o :=
  h.1.staging hw dma bar edge

theorem NicExec.InitCheck.staging (h : NicExec.InitCheck w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o := by
  rcases h with cpu | mmio
  · exact cpu.staging hw dma bar edge
  · exact mmio.staging hw dma bar edge

theorem BootPair.Response.initSpan (resp : BootPair.Response w e sig b i a j d) :
    Span e sig (NicExec.InitCheck w e sig) i a j d := by
  obtain ⟨_,_,prologue,_,writes⟩ := resp.history
  exact (prologue.map (Q := NicExec.InitCheck w e sig) (fun _ _ _ _ _ chk => .inl chk)).trans
    (writes.map fun _ _ _ _ _ chk => .inr chk)

end Kernel.Proofs.Direct
