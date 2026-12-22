import Kernel.Proofs.FlowCertTransportEarlyWait
import Kernel.Proofs.ColdGuardPagingNicJoinPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicAdmin Kernel.Proofs.Checked.Ena Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k n : Nat}
  {a b : PlatformState}

theorem init_resetKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (dev : b.nic.dev = {}) (ip : b.cpu.RIP = 0x208d7d) (base : (view b).reg 14 = 0xa8000040) :
    Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) 3 i b
      (ResetPost w e sig .resetting 0x208d95 i b) :=
  Bar.protectCost (init_reset he h dev ip base) h.cpu.world h.cpu.free
    (fun eq => NicBar.ip208d7d.notExec (ip.symm.trans eq))
    (fun eq => Bar.firstNotRx NicBar.ip208d7d (ip.symm.trans eq))

theorem init_releaseKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (dev : b.nic.dev = { resetting := true })
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (ip : b.cpu.RIP = 0x208dac) (base : (view b).reg 14 = 0xa8000040) :
    Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) 1 i b
      (ResetPost w e sig .released 0x208db4 i b) :=
  Bar.protectCost (init_release he h dev ptr ip base) h.cpu.world h.cpu.free
    (fun eq => NicBar.ip208dac.notExec (ip.symm.trans eq))
    (fun eq => Bar.firstNotRx NicBar.ip208dac (ip.symm.trans eq))

theorem checkWaitKept (r : ResetPhase) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = r.device) (ip : b.cpu.RIP = r.beforeWait) (sp : b.cpu.GPR[4] = 0x123fe90)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ WaitChecked w e sig r i b j c ∧ ∃ q : Probe, q.Active c) := by
  refine (enterWaitKept (i := i) (sig := sig) r he h idle ip sp ptr).plan.bind ?_
  rintro k a ⟨first,call⟩
  have rate : NanoTime.mhz a.cpu.external ≠ 0 := by
    rw [reset_frequency h.cpu.world call.frame]; exact nz
  refine (wait_statusKept (i := k) (sig := sig) he (.inr rfl) call.ready call.pc call.sp call.back
    r.return_low call.args call.dev call.ptr rate).bind ?_
  rintro j c ⟨second,out⟩
  exact checkedWaitKept call he (first.trans second) out

theorem waitAtKept (log : ResetLog w e sig i b k a) (fields : StringStep b a)
    (r : ResetPhase) (he : EnvValid c6iMetalLayout e)
    (idle : a.nic.dev = r.device) (pc : a.cpu.RIP = r.beforeWait)
    (ptr : regWord a.nic.cfg a.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) k a
      (fun j c => StringStep b c ∧ WaitChecked w e sig r i b j c ∧ ∃ q : Probe, q.Active c) := by
  refine (checkWaitKept (i := k) (sig := sig) r he log.ready idle pc log.sp ptr
    (log.frequency nz)).weaken ?_
  rintro j c ⟨last,out,active⟩
  exact ⟨fields.trans last,⟨log.trans out.toResetLog,out.pending,out.address,out.armed,out.exit,active⟩,active⟩

theorem barWaitKept (log : ResetLog w e sig i b k a) (fields : StringStep b a)
    (r : ResetPhase) (he : EnvValid c6iMetalLayout e)
    (bar : Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) n k a
      (ResetPost w e sig r r.beforeWait k a)) (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) k a
      (fun j c => StringStep b c ∧ WaitChecked w e sig r i b j c ∧ ∃ q : Probe, q.Active c) := by
  refine (bar.history.plan.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr (.inr (.inr chk.logged.1))))).bind ?_
  rintro j c ⟨path,_,out⟩
  have step := StringStep.through path (fun _ _ _ _ x => StringStep.bar x.logged.1)
  exact waitAtKept (log.bar out) (fields.trans step) r he out.dev out.pc out.address nz

theorem resetRunKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = {}) (ip : b.cpu.RIP = 0x208cce)
    (base : b.cpu.GPR[14] = 0xa8000040) (sp : b.cpu.GPR[4] = 0x123fe90)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ ResetReturn w e sig i b j c ∧ ∃ q : Probe, q.Active c) := by
  refine (probe_capsKept (sig := sig) (i := i) he h idle ip base sp ptr nz).bind ?_
  rintro k a ⟨first,out,route⟩
  have log := ResetLog.caps sp out
  rcases route with ⟨pc,cold⟩ | fail
  · refine (waitAtKept log first .cold he cold pc out.active.poll.address nz).bind ?_
    rintro j c ⟨second,wait,active⟩
    rcases wait.exit with ⟨atReset,idleC⟩ | fail
    · have reset := init_resetKept (sig := sig) (i := j) he wait.ready idleC atReset (wait.base base)
      refine (barWaitKept wait.toResetLog second .resetting he reset nz).bind ?_
      rintro l d ⟨third,check,current⟩
      rcases check.exit with ⟨atRelease,idleD⟩ | fail
      · have release := init_releaseKept (sig := sig) (i := l) he check.ready idleD check.address
          atRelease (check.base base)
        apply (barWaitKept check.toResetLog third .released he release nz).weaken
        rintro _ _ ⟨last,result,final⟩
        exact ⟨last,result.finish,final⟩
      · exact .here ⟨third,check.failed fail,current⟩
    · exact .here ⟨second,wait.failed fail,active⟩
  · exact .here ⟨first,⟨log,out.active.pending_empty,out.active.poll.address,.inr fail,⟨_,out.active⟩⟩,_,out.active⟩

open BootPair

variable {model : PlatformState} {l : Nat}

theorem resetPlanKept (out : RunGuardCold.Response w e sig model l a i b)
    (hb : Booted pin w e model) (start : NicExec.Start w e a) :
    Resume.Plan e sig (Kept (Paired w e sig (NicAdmin.ReadCheck w e sig))) i b (fun j c =>
      StringStep b c ∧ NicAdmin.ResetReturn w e sig i b j c ∧
      (∃ q : NicAdmin.Probe, q.Active c) ∧ Span e sig (NicAdmin.ReadCheck w e sig) i b j c ∧
      ∃ k, 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧ ResetState w e sig model k a.cpu.GPR j c) := by
  obtain ⟨k,lo,hi,pre⟩ := out.resetStart hb start
  have read := out.boot.read
  have plan := resetRunKept (i := i) (sig := sig) hb.2.1 read.ready read.idle read.pc
    read.setup.base read.setup.sp read.response pre.report.session.nonzero
  have paired := planPairedWith (w := w) (H := Span e sig (NicAdmin.ReadCheck w e sig) i b)
    plan (.zero _ _) (fun edge chk prev => ⟨chk.logged.1.modelReplay,prev.snoc edge chk.logged.1⟩)
  apply (paired.map (Q := Kept (Paired w e sig (NicAdmin.ReadCheck w e sig)))
    (fun _ _ _ _ _ chk => chk.1.relabel ⟨chk.1.logged.1,chk.2⟩)).weaken
  rintro j c ⟨⟨fields,res,active⟩,path⟩
  have fr := res.registryFrame
  have post : AfterRead w e sig model k i b j c :=
    ⟨path,fr,pre.report.roles.frame hb.1 fr,NicAdmin.ReadCheck.advance pre.mac hb.1 path res.silent,
      pre.report.session.preserved hb.1 fr⟩
  exact ⟨fields,res,active,path,k,lo,hi,pre.read post res.ready (pre.words.reset hb.1 res.frame)⟩

end Kernel.Proofs.Direct.NetRun.Early
