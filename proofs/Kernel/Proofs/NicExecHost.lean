import Kernel.Proofs.NicExecDirectionHost
import Kernel.Proofs.NicExecBeforePost
import Kernel.Proofs.NicExecAdminCursor
import Kernel.Proofs.NicExecStopBar
import Kernel.Proofs.FlowCertAdminBar
import Kernel.Proofs.FlowCertOffer
import Kernel.Proofs.FlowCertEarlySpan
import Kernel.Proofs.FlowCertHostWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i j : Nat} {r : Regs}

theorem hostStringEarly (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (cold : DmaCold.Ready b) (pc : b.cpu.RIP = 0x2098e2)
    (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 208 i b (fun j c =>
      StringStep b c ∧ HostEntry w e b c ∧ NicBar.Ready w e c ∧ EarlySpan w e sig i b j c) := by
  have plan := hostSetupString (i := i) (sig := sig) he h.toReady cold h.dmaBacked pc sp bp
  apply plan.history.weaken
  rintro j c ⟨path,_,fields,entry⟩
  have idle : AdminIdle b.nic.dev := by rw [cold.dev]; exact AdminIdle.reset
  exact ⟨fields,entry,entry.barReady h (path.map fun _ _ _ _ _ g => g.1),
    idle.record h.precise path⟩

theorem HostEntry.queuePages (entry : HostEntry w e b c) :
    Frame (Window 0x1601000 0x7000) b.cpu.external c.cpu.external := by
  apply entry.frame.mono
  intro p hp
  rw [InterruptFrame.inside]
  unfold Window at hp
  unfold hostOutside Window
  omega

theorem hostCursor (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (cold : DmaCold.Ready b) (pc : b.cpu.RIP = 0x2098e2)
    (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (cur : RunMac.Cursor w e sig a i b) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 208 i b (fun j c =>
      RunMac.Cursor w e sig a j c ∧ StringStep b c ∧ HostEntry w e b c ∧
      NicBar.Ready w e c ∧ EarlySpan w e sig i b j c ∧ Span e sig NicAdmin.Silent i b j c) := by
  apply (hostStringEarly (i := i) (sig := sig) he h cold pc sp bp).weaken
  rintro j c ⟨fields,entry,ready,early⟩
  have path : Span e sig (Guarded w e sig) i b j c := early.path.map fun _ _ _ _ _ q => q.1
  have silent := NicExec.pagesSilent path cold
  have issued := NicExec.flowIssued path ready.cpu.core.priv
  exact ⟨cur.through h.cpu.world issued silent,fields,entry,ready,early,silent⟩

end Kernel.Proofs.Direct.FlowCert
