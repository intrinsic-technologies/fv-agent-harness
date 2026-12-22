import Kernel.Proofs.EntryRestoreHandoffEnter
import Kernel.Proofs.RegistryConsole
import Kernel.Proofs.ConsoleRunFields

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable Kernel.Proofs.Registry Rep

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b c : PlatformState} {i j : Nat} {online : Bool}

namespace Entered
variable (h : Entered w e sig i b j c)
include h

theorem service (s : ServiceInput b.cpu.external) : ServiceInput c.cpu.external := by
  refine s.console h.ready.cpu.world (h.frame.mono ?_) h.mapped.page
  rintro p ⟨stable,page,_,stack⟩
  refine ⟨page,?_,stable⟩
  unfold Window at stack ⊢
  omega

theorem nicFields : Frame Console.Report.NicFields b.cpu.external c.cpu.external := by
  refine h.frame.mono fun p hp => ⟨?_,?_,(Console.Report.fieldsStable h.ready.cpu.world p hp).1⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    unfold Console.Report.NicFields Window at hp
    omega
  · unfold Console.Report.NicFields Window at hp
    unfold Window
    omega

theorem flag : ramReadU32 c.cpu.external MacLog.flag = ramReadU32 b.cpu.external MacLog.flag :=
  Console.Report.flagFrame h.nicFields

theorem status (up : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i online)
    (start : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (PC.protect (EntryCheck w e sig)) i b j c) :
    Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j online :=
  up.through start cov dma path (fun _ _ _ _ _ step => step.1.barFrame) h.flag

theorem fields (start : traceWith e sig b₀ i = b)
    (pub : PublishedStatus (traceWith e sig b₀) (obsWith e sig b₀) i online)
    (hist : MacLog.At w e sig b₀ i) :
    Console.Report.Fields w.deviceMac online
      (ramReadU16 b.cpu.external KernelLinkMap.pinned.adminCountAddr).toNat c.cpu.external :=
  (Console.Report.Fields.entry start pub hist).frame h.nicFields

end Entered
end Kernel.Proofs.Direct.EntryRestore.Handoff
