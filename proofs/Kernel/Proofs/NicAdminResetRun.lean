import Kernel.Proofs.NicAdminWaitPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k n : Nat}
  {a b c : PlatformState} {r : ResetPhase} {next : Addr}

structure ResetReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop
    extends ResetLog w e sig i b j c where
  pending : c.nic.dev.ctrl.txPending = []
  address : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  exit : (c.cpu.RIP = 0x208dcb ∧ DmaCold.Ready c) ∨ c.cpu.RIP = 0x208ed0
  active : ∃ q : Probe, q.Active c

theorem ResetLog.caps (sp : b.cpu.GPR[4] = 0x123fe90)
    (out : Probe.Exchange w e sig (Probe.requestCaps b.cpu.external) 0x123fe78
      [0,1,2,3,6,12,15] i b j c) : ResetLog w e sig i b j c := by
  refine ⟨out.ready,(out.regs 4 (by decide) (by decide)).trans sp,
    out.regs.mono (by simp),out.frame.mono ?_,out.silent,out.boot⟩
  intro p hp
  refine ⟨hp.1,?_⟩
  have off := hp.2
  change ¬ Window 0x123fe78 24 p
  unfold Window at *
  omega

theorem ResetLog.bar (log : ResetLog w e sig i b k a)
    (out : ResetPost w e sig r next k a j c) : ResetLog w e sig i b j c :=
  ⟨out.ready,by rw [out.regs,log.sp],by rw [out.regs]; exact log.regs,
    log.frame.trans (out.frame.mono fun _ hp => hp.1.1),log.silent.trans out.silent,log.boot.trans out.boot⟩

theorem WaitChecked.failed (out : WaitChecked w e sig r i b j c)
    (pc : c.cpu.RIP = 0x208ed0) : ResetReturn w e sig i b j c :=
  ⟨out.toResetLog,out.pending,out.address,.inr pc,out.active⟩

theorem WaitChecked.finish (out : WaitChecked w e sig .released i b j c) :
    ResetReturn w e sig i b j c := by
  rcases out.exit with ⟨pc,released⟩|fail
  · exact ⟨out.toResetLog,out.pending,out.address,.inl ⟨pc,released,out.armed⟩,out.active⟩
  · exact out.failed fail

end Kernel.Proofs.Direct.NicAdmin
