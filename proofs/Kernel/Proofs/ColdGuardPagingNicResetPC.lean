import Kernel.Proofs.ColdGuardPagingNicWaitPC
import Kernel.Proofs.ColdGuardPagingNicTriggers
import Kernel.Proofs.NicAdminResetRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open LoaderBoundary Kernel.Proofs.Checked.Ena Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k n : Nat}
  {a b : PlatformState}

theorem checkWaitPC (r : ResetPhase) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = r.device) (ip : b.cpu.RIP = r.beforeWait) (sp : b.cpu.GPR[4] = 0x123fe90)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ WaitChecked w e sig r i b j c ∧ ∃ q : Probe, q.Active c) := by
  refine (enterWaitPC (i := i) (sig := sig) r he h idle ip sp ptr).plan.bind ?_
  rintro k a ⟨first,call⟩
  have rate : NanoTime.mhz a.cpu.external ≠ 0 := by
    rw [reset_frequency h.cpu.world call.frame]; exact nz
  refine (wait_statusPC (i := k) (sig := sig) he (.inr rfl) call.ready call.pc call.sp call.back
    r.return_low call.args call.dev call.ptr rate).bind ?_
  rintro j c ⟨second,out⟩
  exact call.checkedPC he (first.trans second) out

theorem ResetLog.waitAtPC (log : ResetLog w e sig i b k a) (fields : StringStep b a)
    (r : ResetPhase) (he : EnvValid c6iMetalLayout e)
    (idle : a.nic.dev = r.device) (pc : a.cpu.RIP = r.beforeWait)
    (ptr : regWord a.nic.cfg a.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k a
      (fun j c => StringStep b c ∧ WaitChecked w e sig r i b j c ∧ ∃ q : Probe, q.Active c) := by
  refine (checkWaitPC (i := k) (sig := sig) r he log.ready idle pc log.sp ptr
    (log.frequency nz)).weaken ?_
  rintro j c ⟨last,out,active⟩
  exact ⟨fields.trans last,⟨log.trans out.toResetLog,out.pending,out.address,out.armed,out.exit,active⟩,active⟩

theorem ResetLog.barWaitPC (log : ResetLog w e sig i b k a) (fields : StringStep b a)
    (r : ResetPhase) (he : EnvValid c6iMetalLayout e)
    (bar : Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) n k a
      (ResetPost w e sig r r.beforeWait k a)) (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k a
      (fun j c => StringStep b c ∧ WaitChecked w e sig r i b j c ∧ ∃ q : Probe, q.Active c) := by
  refine (bar.history.plan.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inr chk.1)),chk.2⟩)).bind ?_
  rintro j c ⟨path,_,out⟩
  have step := StringStep.through path (fun _ _ _ _ x => StringStep.bar x.1)
  exact (log.bar out).waitAtPC (fields.trans step) r he out.dev out.pc out.address nz

theorem resetRunPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = {}) (ip : b.cpu.RIP = 0x208cce)
    (base : b.cpu.GPR[14] = 0xa8000040) (sp : b.cpu.GPR[4] = 0x123fe90)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ ResetReturn w e sig i b j c ∧ ∃ q : Probe, q.Active c) := by
  refine (Probe.probe_capsPC (sig := sig) (i := i) he h idle ip base sp ptr nz).bind ?_
  rintro k a ⟨first,out,route⟩
  have log := ResetLog.caps sp out
  rcases route with ⟨pc,cold⟩ | fail
  · refine (log.waitAtPC first .cold he cold pc out.active.poll.address nz).bind ?_
    rintro j c ⟨second,wait,active⟩
    rcases wait.exit with ⟨atReset,idleC⟩ | fail
    · have reset := init_resetPC (sig := sig) (i := j) he wait.ready idleC atReset (wait.base base)
      refine (wait.toResetLog.barWaitPC second .resetting he reset nz).bind ?_
      rintro l d ⟨third,check,current⟩
      rcases check.exit with ⟨atRelease,idleD⟩ | fail
      · have release := init_releasePC (sig := sig) (i := l) he check.ready idleD check.address
          atRelease (check.base base)
        apply (check.toResetLog.barWaitPC third .released he release nz).weaken
        rintro _ _ ⟨last,result,final⟩
        exact ⟨last,result.finish,final⟩
      · exact .here ⟨third,check.failed fail,current⟩
    · exact .here ⟨second,wait.failed fail,active⟩
  · exact .here ⟨first,⟨log,out.active.pending_empty,out.active.poll.address,.inr fail,⟨_,out.active⟩⟩,_,out.active⟩

end Kernel.Proofs.Direct.NicAdmin
