import Kernel.Proofs.NicExecDirectionJoin
import Kernel.Proofs.NicExecDirectionSilent
import Kernel.Proofs.NicExecShutdownMac

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j k : Nat} {r : Regs}

theorem AtWait.finishShutdownBoot (start : AtWait w e b a)
    (out : NicAdmin.StopReturn w e sig j a k c)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (saved : Saved r b.cpu.external)
    (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (path : BootThroughReset w e sig i b j a) (fields : StringStep b c) :
    Resume.Plan e sig (PC.protect (ShutdownStep w e sig)) k c (fun l d =>
      StringStep b d ∧ AtReport w e sig b₀ b r false (failureCode (view b)) l d ∧
      d.nic.dev = NicAdmin.ResetPhase.resetting.device ∧ BootThroughReset w e sig i b l d) := by
  have tail := start.resumeReportBootPC out he hb (pre.span hb path.noTx) saved bound
  apply (tail.map (Q := PC.protect (ShutdownStep w e sig))
    (fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩)).weaken
  rintro l d ⟨suffix,report,reset,t,x,log,rest,boot⟩
  obtain ⟨q,_,active⟩ := out.active
  have retry := log.silent ⟨q,active⟩
  exact ⟨fields.trans suffix,report,reset,
    path.extend (out.silent.trans (retry.trans rest))
      (out.boot.trans ((log.bootSpan ⟨q,active⟩).trans boot))⟩

end Kernel.Proofs.Direct.NicExec
