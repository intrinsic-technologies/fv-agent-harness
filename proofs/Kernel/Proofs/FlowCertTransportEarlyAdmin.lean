import Kernel.Proofs.FlowCertTransportEarlyPages
import Kernel.Proofs.FlowCertTransportEarlyReset

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open NicExec (AdminCheck AdminStart AdminHistory clearedReady flowIssued pagesSilent)
open EntryRestore.Handoff (StringStep)
open BootPair
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b : PlatformState} {i k l : Nat} {r : Regs}

theorem adminCursorKept (cur : RunMac.Cursor w e sig model i b) (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (start : DmaCold.Ready b) (pc : b.cpu.RIP = 0x208dcb)
    (sp : b.cpu.GPR[4] = 0x123fe90) (bp : b.cpu.GPR[5] = 0x123ffd0)
    (base : b.cpu.GPR[14] = 0xa8000040)
    (response : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (Kept (AdminCheck w e sig)) 66101 i b (fun j c =>
      RunMac.Cursor w e sig model j c ∧ AdminStart w e sig i b j c) := by
  have zero := nicPagesKept (sig := sig) (i := i) he h.toReady start h.dmaBacked pc sp
  refine (zero.history.map (Q := Kept (AdminCheck w e sig))
    fun _ _ _ _ _ q => q.relabel (.inl q.logged.1)).bind (m := 20) ?_
  rintro t a ⟨pages,_,cleared⟩
  have zeros := pages.map (Q := FlowCert.Guarded w e sig) fun _ _ _ _ _ q => q.logged.1
  have ready := clearedReady h zeros cleared
  have ptr : regWord a.nic.cfg a.cpu.external Reg.mmioResp 8 = 0x1600000 := by
    rw [cleared.nic,DmaCold.reg_frame cleared.bar Reg.mmioResp 8 (by decide),response]
  have current := cur.through h.cpu.world (flowIssued zeros ready.cpu.core.priv)
    (pagesSilent zeros start)
  have writes := current.adminPlan he ready (.reset cleared.ready) cleared.pc
    ((cleared.regs 14 (by decide) (by decide)).trans base) ptr
  have bar := Bar.protectCost writes h.cpu.world ready.cpu.free
    (fun eq => NicBar.ip208de8.notExec (cleared.pc.symm.trans eq))
    (fun eq => Bar.firstNotRx NicBar.ip208de8 (cleared.pc.symm.trans eq))
  refine (bar.history.map (Q := Kept (AdminCheck w e sig))
    fun _ _ _ _ _ q => q.relabel (.inr (.inl q.logged.1))).bind (m := 13) ?_
  rintro l d ⟨bars,_,after,programmed,regs,addr⟩
  have call := attributesKept (i := l) (sig := sig) he programmed.ready.toReady
    programmed.pc (by rw [programmed.regs,cleared.sp])
    (by rw [programmed.regs,cleared.regs 5 (by decide) (by decide),bp])
  refine (call.history.map (Q := Kept (AdminCheck w e sig))
    fun _ _ _ _ _ q => q.relabel (.inr (.inr q.logged.1))).weaken ?_
  rintro j c ⟨calls,_,entry⟩
  have path : AdminHistory w e sig i b t a l d j c :=
    ⟨zeros,cleared,bars.map (fun _ _ _ _ _ q => q.logged.1),programmed,
      calls.map (fun _ _ _ _ _ q => q.logged.1),entry⟩
  exact ⟨after.through h.cpu.world (path.call.map fun _ _ _ _ _ q => .quiet q) path.callSilent,
    path.finish base regs addr⟩

theorem adminReportKept (pre : BeforeReport w e sig model k i b)
    (cur : RunMac.Cursor w e sig model i b) (he : EnvValid c6iMetalLayout e)
    (h : NicBar.Ready w e b) (start : DmaCold.Ready b) (pc : b.cpu.RIP = 0x208dcb)
    (sp : b.cpu.GPR[4] = 0x123fe90) (bp : b.cpu.GPR[5] = 0x123ffd0)
    (base : b.cpu.GPR[14] = 0xa8000040)
    (response : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (counters : NicExec.Counters b.cpu.external) :
    Resume.PlanCost e sig (Kept (Paired w e sig (NicExec.AdminCheck w e sig))) 66101 i b
      (fun j c => RunMac.Cursor w e sig model j c ∧ NicExec.AdminStart w e sig i b j c ∧
        BeforeReport w e sig model k j c ∧ NicExec.Counters c.cpu.external) := by
  have plan := adminCursorKept cur he h start pc sp bp base response
  apply (plan.history.map (Q := Kept (Paired w e sig (NicExec.AdminCheck w e sig)))
    (fun _ _ _ _ _ q => q.relabel ⟨q.logged.1,q.logged.1.modelReplay⟩)).weaken
  rintro j c ⟨path,_,cursor,out⟩
  exact ⟨cursor,out,pre.through (path.map fun _ _ _ _ edge q => q.logged.1.beforeConsole edge)
    out.ready.toReady out.registryFrame,out.counters counters⟩

theorem adminStateKept (pre : ResetState w e sig model k r i b)
    (he : EnvValid c6iMetalLayout e) (dma : DmaCold.Ready b) (pc : b.cpu.RIP = 0x208dcb)
    (sp : b.cpu.GPR[4] = 0x123fe90) (bp : b.cpu.GPR[5] = 0x123ffd0)
    (base : b.cpu.GPR[14] = 0xa8000040)
    (response : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (Kept (Paired w e sig (NicExec.AdminCheck w e sig))) 66101 i b
      (fun j c => NicExec.AdminStart w e sig i b j c ∧ ResetState w e sig model k r j c) := by
  apply (adminReportKept pre.report pre.mac he pre.ready dma pc sp bp base response pre.words.counters).weaken
  rintro _ _ ⟨cur,out,report,_⟩
  exact ⟨out,out.ready,report,cur,pre.words.admin out⟩

theorem resetAdminKept (out : RunGuardCold.Response w e sig model l a i b)
    (hb : Booted pin w e model) (start : NicExec.Start w e a) :
    Resume.Plan e sig (Kept (Paired w e sig (ResetStep w e sig))) i b (fun j c =>
      StringStep b c ∧ ResetBranch w e sig model l a i b j c ∧
      (c.cpu.RIP = 0x208ed0 → ∃ q : NicAdmin.Probe, q.Active c)) := by
  apply ((resetPlanKept out hb start).map (Q := Kept (Paired w e sig (ResetStep w e sig)))
    (fun _ _ _ _ _ chk => chk.relabel ⟨.inl chk.logged.1.1,chk.logged.1.2⟩)).bind
  rintro u d ⟨fields,res,active,read,k,lo,hi,pre⟩
  rcases res.exit with ⟨pc,dma⟩ | timeout
  · have setup := out.boot.read.setup
    have bp := (res.regs 5 (by decide) (by decide)).trans setup.bp
    have plan := adminStateKept pre hb.2.1 dma pc res.sp bp (res.base setup.base) res.address
    apply (plan.history.plan.map (Q := Kept (Paired w e sig (ResetStep w e sig)))
      (fun _ _ _ _ _ chk => chk.relabel ⟨.inr chk.logged.1.1,chk.logged.1.2⟩)).weaken
    rintro j c ⟨path,cost,admin,post⟩
    refine ⟨fields.trans (StringStep.admin admin),
      ⟨res.registryFrame.trans admin.registryFrame,⟨k,lo,hi,post⟩,
        .inl ⟨u,d,read,res,pc,dma,path.map (fun _ _ _ _ _ chk => chk.logged.1.1),cost,admin⟩⟩,?_⟩
    rw [admin.pc]
    intro bad
    exact False.elim ((by decide : (0x2098a0 : Addr) ≠ 0x208ed0) bad)
  · exact .here ⟨fields,⟨res.registryFrame,⟨k,lo,hi,pre⟩,.inr ⟨read,res,timeout⟩⟩,fun _ => active⟩

end Kernel.Proofs.Direct.NetRun.Early
