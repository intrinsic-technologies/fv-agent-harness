import Kernel.Proofs.FlowCertProtectedSites
import Kernel.Proofs.RegistryPCGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Registry
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i n : Nat} {a b : PlatformState} {q : FeatureReq} {cmd : ByteArray}
variable {r : Regs} {ret value : Addr}

theorem submitExitProtected (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (proof : PC.Guard n (view b) (SubmitExit r ret value (view b))) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) n i b
      (fun _ c => SubmitResult w e r ret value b c) := by
  apply (PC.followGuard (sig := sig) (i := i) he h.toReady proof).history.weaken
  rintro j c ⟨path,_,live,y,done,hc,kept⟩
  exact SubmitResult.ofExit h
    (path.map fun _ _ _ _ _ g => g.1) live done hc kept

theorem submitRxProtected (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (ip : b.cpu.RIP = 0x209f53) (base : b.cpu.GPR[14] = 0x123ff60)
    (bx : b.cpu.GPR[3] = 0x123fed8) (ax : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (cmd : SubmitInput rxSqBytes b.cpu.external) (reply : SqStack 0x1044 b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 14 i b (fun _ c => SubmitRx w e b c) := by
  have proof := PC.Checked.FlowCert.submitRxSq (x := view b) ip base bx ax cmd reply
  apply (PC.followGuard (sig := sig) (i := i) he h.toReady proof).history.weaken
  rintro j c ⟨path,_,live,y,done,hc,kept⟩
  exact SubmitRx.ofRoute h
    (path.map fun _ _ _ _ _ g => g.1) live done hc kept

theorem featureProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cert : PC.Guard n (view b) (FeatureCall q (view b)))
    (lo : 0x1220000 ≤ q.sp) (sep : q.sp + 8 ≤ q.src) (hi : q.src + 64 ≤ 0x123fff8) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) n i b (fun _ c => FeatureEntry w e q b c) := by
  apply (PC.followGuard (sig := sig) (i := i) he h cert).weaken
  rintro _ c ⟨live,y,done,hc,kept⟩
  exact FeatureEntry.ofCall live done hc kept lo sep hi

theorem getGroupsProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x209a8e) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 15 i b
      (fun _ c => FeatureEntry w e getGroupsReq b c) :=
  featureProtected he h (PC.Checked.FlowCert.getGroupsGuard pc sp bp) (by decide) (by decide) (by decide)

theorem setGroupsProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x209b2a) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80)
    (ax : b.cpu.GPR[0] = 0x1f) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 17 i b
      (fun _ c => FeatureEntry w e setGroupsReq b c) :=
  featureProtected he h (PC.Checked.FlowCert.setGroupsGuard pc sp bp ax) (by decide) (by decide) (by decide)

theorem setMtuProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x209ba6) (sp : b.cpu.GPR[4] = 0x123fd60) (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 17 i b
      (fun _ c => FeatureEntry w e setMtuReq b c) :=
  featureProtected he h (PC.Checked.FlowCert.setMtuGuard pc sp bp) (by decide) (by decide) (by decide)

theorem disableProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x2092b0) (sp : b.cpu.GPR[4] = 0x123fe90) (bp : b.cpu.GPR[5] = 0x123ffd0)
    (r14 : b.cpu.GPR[14] = 0xa8000040) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 17 i b
      (fun _ c => FeatureEntry w e disableReq b c) :=
  featureProtected he h (PC.Checked.FlowCert.disableGuard pc sp bp r14) (by decide) (by decide) (by decide)

end Kernel.Proofs.Direct.FlowCert
