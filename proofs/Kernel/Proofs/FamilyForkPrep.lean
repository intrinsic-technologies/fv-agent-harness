import Kernel.Proofs.FamilyForkSave
import Kernel.Proofs.FamilyForkJournal
import Kernel.Proofs.ProcessRunCandidate
import Kernel.Proofs.NicAdminMacKernel
import Kernel.Proofs.AssemblyStrongTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

omit [Kernel.Proofs.NetworkConfig] in
theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.ProcessRun.fork_save_fp
    {rs : Regs} {p c : Fin 16} {x : View}
    (pc : x.pc = 0x201484) (sp : x.regs[4] = 0x123fef0) (a : ForkLocals rs p c x.regs) :
    Kernel.Proofs.Registry.PC.Journal.Cert 2 x
      (ForkCall rs p c x.ram 0x2074b0 0x20148c (entryAddr p)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip201484 rfl unchanged) with [a.parent]
  refine AvoidCert.call (mark _ _ ip201487 rfl unchanged) 0x2074b0 0x20148c
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · apply Kernel.Proofs.Registry.PC.Journal.above <;> simp [sp] <;> omega
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp,a.keep ?_,by simp [sp],?_⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [sp,word64_at]

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.ProcessRun.ForkAtTarget.choose
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.Schedule.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k j : Nat}
  {a b c : PlatformState} {p : Fin 16} {x : View} {pc ret : Addr} {o : StepObs}

abbrev SaveB (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (p : Fin 16) : Check :=
  fun k a c o => SaveCheck w e sig p k a c o ∧ RunMac.BeforeStore e (raiseSignal (sig k) a)

theorem SaveB.strong (he : EnvValid c6iMetalLayout e) (edge : Edge e sig j a c o)
    (h : Ctl (SaveB w e sig p) j a c o) (model : PlatformState) :
    Assembly.Slice.StrongTick w e sig model j a c o :=
  ⟨⟨Ctl.checked he edge ⟨h.1.1,h.2⟩ model,.inl ⟨h.1.2,h.1.1.live.quiet.2.2⟩⟩,
    RunIngress.PairedAll.any (.inr (.inl ⟨p,h.1.1⟩))⟩

end Kernel.Proofs.Direct.Schedule.Family
