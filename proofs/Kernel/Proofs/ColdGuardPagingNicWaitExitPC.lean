import Kernel.Proofs.ColdGuardPagingNicWaitEntryPC
import Kernel.Proofs.EntryRestoreStringPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open LoaderBoundary Kernel.Proofs.Checked.Ena Kernel.Proofs.Direct.Service
open EntryRestore.Nic
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {a b c : PlatformState} {r : ResetPhase} {s ret : Addr}

theorem WaitSample.exitPC (sample : WaitSample w e sig r s ret i b k a)
    (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (low : ret.toNat < 2^30) (args : Expected r b.cpu.GPR) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k a
      (fun j c => StringStep a c ∧ WaitReturn w e sig r s ret i b j c) := by
  rcases sample.sample with ⟨value,ready⟩|dead
  · have live : (view a).regs[1].setWidth 32 ≠ 0xffffffff := by
      change a.cpu.GPR[1].setWidth 32 ≠ 0xffffffff
      rw [value]
      split <;> decide
    have bits : (view a).regs[1].setWidth 32 &&& b.cpu.GPR[7].setWidth 32 =
        b.cpu.GPR[6].setWidth 32 := by
      change a.cpu.GPR[1].setWidth 32 &&& _ = _
      rw [value]
      exact args
    exact (sample.finishPC he
      (Direction.Checked.EntryRestore.Nic.Wait.success (x := view a) hs low sample.pc sample.sp
      sample.bp sample.saved sample.keep live bits).direction (fun _ => ready)).plan
  · have sentinel : (view a).regs[1].setWidth 32 = 0xffffffff := by
      change a.cpu.GPR[1].setWidth 32 = 0xffffffff
      rw [dead]; rfl
    exact (sample.finishPC he
      (Direction.Checked.EntryRestore.Nic.Wait.failure (x := view a) hs low sample.pc sample.sp
      sample.saved sample.keep sentinel).direction (fun bad => False.elim (bad rfl))).plan

theorem WaitEntered.checkedPC (call : WaitEntered w e sig r i b k a)
    (he : EnvValid c6iMetalLayout e) (step : StringStep b c)
    (out : WaitReturn w e sig r 0x123fe88 r.returnTo k a j c) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) j c
      (fun l d => StringStep b d ∧ WaitChecked w e sig r i b l d ∧ ∃ q : Probe, q.Active d) := by
  obtain ⟨q,phase,act⟩ := out.active
  refine (Probe.comparePC (i := j) (sig := sig) he out.ready act
    (Direction.Checked.NicAdmin.ResetPhase.branch (x := view c) r out.pc).direction).plan.weaken ?_
  rintro l d ⟨third,cmp⟩
  refine ⟨step.trans third,⟨⟨cmp.ready,by rw [cmp.regs]; exact out.sp,?_,?_,
    (call.silent.trans out.silent).trans cmp.silent,
    (call.boot.trans out.boot).trans cmp.boot⟩,
    cmp.active.pending_empty,cmp.active.poll.address,cmp.active.armed,?_,⟨q,cmp.active⟩⟩,q,cmp.active⟩
  · rw [cmp.regs]
    exact (call.regs.mono (by simp)).trans (out.regs.mono (by simp))
  · refine call.frame.trans (Frame.trans (out.frame.mono ?_) (cmp.frame.mono fun _ hp => hp.1.1.1))
    intro p hp
    refine ⟨hp.1,?_⟩
    change ¬ Window 0x123fe28 96 p
    have away := hp.2
    unfold Window at *
    omega
  · have dest : d.cpu.RIP = r.afterWait c.cpu.GPR := cmp.pc
    unfold ResetPhase.afterWait at dest
    split at dest
    · exact .inr dest
    · rename_i ok
      have same := cmp.keep
      rw [phase] at same
      exact .inl ⟨dest,same (out.success ok)⟩

end Kernel.Proofs.Direct.NicAdmin
