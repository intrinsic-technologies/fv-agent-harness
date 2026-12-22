import Kernel.Proofs.ColdGuardPagingNicBarPC
import Kernel.Proofs.ColdGuardPagingNicState
import Kernel.Proofs.FlowCertProtectedCalls
import Kernel.Proofs.BootContinuationAdmin
import Kernel.Proofs.BootContinuationHighTrace
import Kernel.Proofs.ColdGuardPagingNicFrame
import Kernel.Proofs.NicExecAdminCursor

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b : PlatformState} {i k : Nat} {r : Regs}

namespace NicExec

theorem adminCursorPC (cur : RunMac.Cursor w e sig model i b) (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (start : DmaCold.Ready b) (pc : b.cpu.RIP = 0x208dcb)
    (sp : b.cpu.GPR[4] = 0x123fe90) (bp : b.cpu.GPR[5] = 0x123ffd0)
    (base : b.cpu.GPR[14] = 0xa8000040)
    (response : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 66101 i b (fun j c =>
      RunMac.Cursor w e sig model j c ∧ AdminStart w e sig i b j c) := by
  have zero := FlowCert.nicPagesProtected (sig := sig) (i := i) he h.toReady start h.dmaBacked pc sp
  refine (zero.history.map (Q := PC.protect (AdminCheck w e sig))
    fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩).bind (m := 20) ?_
  rintro t a ⟨pages,_,cleared⟩
  have zeros := pages.map (Q := FlowCert.Guarded w e sig) fun _ _ _ _ _ q => q.1
  have ready := clearedReady h zeros cleared
  have ptr : regWord a.nic.cfg a.cpu.external Reg.mmioResp 8 = 0x1600000 := by
    rw [cleared.nic,DmaCold.reg_frame cleared.bar Reg.mmioResp 8 (by decide),response]
  have current := cur.through h.cpu.world (flowIssued zeros ready.cpu.core.priv)
    (pagesSilent zeros start)
  have writes := current.adminPlan he ready (.reset cleared.ready) cleared.pc
    ((cleared.regs 14 (by decide) (by decide)).trans base) ptr
  have bar := NicBar.protectCost writes ready.cpu.free
    (fun eq => NicBar.ip208de8.notExec (cleared.pc.symm.trans eq))
  refine (bar.history.map (Q := PC.protect (AdminCheck w e sig))
    fun _ _ _ _ _ q => ⟨.inr (.inl q.1),q.2⟩).bind (m := 13) ?_
  rintro l d ⟨bars,_,after,programmed,regs,addr⟩
  have call := FlowCert.attributesProtected (i := l) (sig := sig) he programmed.ready.toReady
    programmed.pc (by rw [programmed.regs,cleared.sp])
    (by rw [programmed.regs,cleared.regs 5 (by decide) (by decide),bp])
  refine (call.history.map (Q := PC.protect (AdminCheck w e sig))
    fun _ _ _ _ _ q => ⟨.inr (.inr q.1),q.2⟩).weaken ?_
  rintro j c ⟨calls,_,entry⟩
  have path : AdminHistory w e sig i b t a l d j c :=
    ⟨zeros,cleared,bars.map (fun _ _ _ _ _ q => q.1),programmed,
      calls.map (fun _ _ _ _ _ q => q.1),entry⟩
  exact ⟨after.through h.cpu.world (path.call.map fun _ _ _ _ _ q => .quiet q) path.callSilent,
    path.finish base regs addr⟩

end NicExec

namespace BootPair

theorem BeforeReport.adminPC (pre : BeforeReport w e sig model k i b)
    (cur : RunMac.Cursor w e sig model i b) (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (start : DmaCold.Ready b) (pc : b.cpu.RIP = 0x208dcb)
    (sp : b.cpu.GPR[4] = 0x123fe90) (bp : b.cpu.GPR[5] = 0x123ffd0)
    (base : b.cpu.GPR[14] = 0xa8000040)
    (response : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (counters : NicExec.Counters b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Paired w e sig (NicExec.AdminCheck w e sig))) 66101 i b
      (fun j c => RunMac.Cursor w e sig model j c ∧ NicExec.AdminStart w e sig i b j c ∧
        BeforeReport w e sig model k j c ∧ NicExec.Counters c.cpu.external) := by
  have plan := NicExec.adminCursorPC cur he h start pc sp bp base response
  apply (plan.history.map (Q := PC.protect (Paired w e sig (NicExec.AdminCheck w e sig)))
    (fun _ _ _ _ _ q => ⟨⟨q.1,q.1.modelReplay⟩,q.2⟩)).weaken
  rintro j c ⟨path,_,cursor,out⟩
  exact ⟨cursor,out,pre.through (path.map fun _ _ _ _ edge q => q.1.beforeConsole edge)
    out.ready.toReady out.registryFrame,out.counters counters⟩

theorem ResetState.adminPC (pre : ResetState w e sig model k r i b)
    (he : EnvValid c6iMetalLayout e) (dma : DmaCold.Ready b) (pc : b.cpu.RIP = 0x208dcb)
    (sp : b.cpu.GPR[4] = 0x123fe90) (bp : b.cpu.GPR[5] = 0x123ffd0)
    (base : b.cpu.GPR[14] = 0xa8000040)
    (response : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (PC.protect (Paired w e sig (NicExec.AdminCheck w e sig))) 66101 i b
      (fun j c => NicExec.AdminStart w e sig i b j c ∧ ResetState w e sig model k r j c) := by
  apply (pre.report.adminPC pre.mac he pre.ready dma pc sp bp base response pre.words.counters).weaken
  rintro _ _ ⟨cur,out,report,_⟩
  exact ⟨out,out.ready,report,cur,pre.words.admin out⟩

end BootPair
end Kernel.Proofs.Direct
