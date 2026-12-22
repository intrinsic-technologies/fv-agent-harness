import Kernel.Proofs.DmaRunBoot
import Kernel.Proofs.DmaRunAsyncFrame

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false

theorem online_step (e : PlatformEnv) {a : PlatformState} {t : BusCpu}
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (onl : Online a) (idle : BootIdle a.nic.dev)
    (quiet : barEvents a.nic.cfg a.cpu.external = [])
    (bar : Frame a.nic.cfg.bar0Range.contains a.cpu.external t.external.ram)
    (flag : ramReadU32 t.external.ram KernelLinkMap.pinned.nicOnlineFlag = 1)
    (paid : EventBudget a.nic.dev) (regs : NicBar.AenqRegs a.nic.cfg a.cpu.external) :
    let out := complete e a t
    Online out.1 ∧ BootIdle out.1.nic.dev ∧
      EventStep a.nic.dev out.1.nic.dev (e.nicInput a.stepNum) out.2.deviceJournal := by
  let i := e.nicInput a.stepNum
  let io := applyBar0Writes a.nic.cfg a.nic.dev t.external.ram i
  exact online_of_rx e dma onl idle quiet bar flag
    (async_frame a.nic.cfg io.nic io.ram (e.rxFrames a.stepNum) i) paid regs

end Kernel.Proofs.Direct.DmaRun
