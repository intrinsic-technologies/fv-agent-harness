import Kernel.Proofs.DmaRunPollInputs
import Kernel.Proofs.EgressRunIdleRank
import Kernel.Proofs.RunGuardPhysicalTeardownRetire

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open EgressRun RunService
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j p : Nat} {o : StepObs} {f : ByteArray}

theorem Track.poll (old : Track True w e sig b j p f k x)
    (hb : Booted pin w e b) (hist : DmaRun.History (traceWith e sig b) (obsWith e sig b) k)
    (edge : Edge e sig k x y o) (empty : o.mmioWrites = [])
    (cpu : CpuDma e sig k x) (reg : RegisterStep e sig k x y o) :
    Track True w e sig b j p f (k+1) y := by
  obtain ⟨_,active⟩ := old.receiver
  have dma := active.scheduled.dma
  have safe := cpu.preserves empty reg
  obtain ⟨m,ret,fr⟩ := cpu
  have inputs := fr.mono DmaRun.input_dma
  have wait : DmaRun.Waiting x.nic.cfg x.nic.dev x.cpu.external := by
    have h := hist.admin.origin.waiting
    change DmaRun.Waiting (raiseSignal (sig k) (traceWith e sig b k)).nic.cfg
      (raiseSignal (sig k) (traceWith e sig b k)).nic.dev
      (raiseSignal (sig k) (traceWith e sig b k)).cpu.external at h
    rw [(raised_fields _ _).1,(raised_fields _ _).2.2.2.2.1,old.actual] at h
    exact h
  obtain ⟨_,hc,config⟩ := reg.2
  rw [Option.some.inj (hc.symm.trans ret)] at config
  refine (old.retire (B := True) hb edge safe (Passive.empty empty).noTx
    ⟨m,ret,inputs.mono fun _ hp => hp.1⟩ ?_).1
  intro n hn events i
  have eq := Option.some.inj (hn.symm.trans ret)
  subst n
  exact old.phase.poll i dma (NicBar.AdminRegs.keep old.reg config)
    (by rw [← old.actual]; exact hist.read) (events.trans empty)
    (wait.frame dma inputs) active.tx (by rw [← old.actual]; exact DmaRun.admin_open_at hb sig k)

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
