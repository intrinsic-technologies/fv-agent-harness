import Kernel.Proofs.HighCertPoll
import Kernel.Proofs.HighCertBook
import Kernel.Proofs.SlotModelPrior

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.UserRun (Prior TableFrame UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j : Nat} {b c : PlatformState} {o : StepObs}
variable {u : Fin 16} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem TrapSecure.prior (h : TrapSecure D J w e sig i b c o) : Prior sig (i+1) c := by
  cases h with
  | issue t _ => exact .fixed t.clear t.fixed
  | pause p => exact p.prior

theorem KernelTrace.prior (h : KernelTrace D J w e sig i b c o) : Prior sig (i+1) c := by
  cases h with
  | issue t => exact .fixed t.clear t.fixed
  | pause p => exact .kernel (.inl p.slot)

theorem KernelSecure.prior (h : KernelSecure D J w e sig i b c o) : Prior sig (i+1) c :=
  h.kernel.prior

theorem KernelSecure.present (h : KernelSecure D J w e sig i b c o) :
    Backing b.cpu.external c.cpu.external :=
  fun _ before => h.kernel.trace.present before

theorem PollCheck.prior (h : PollCheck u w e sig i b c o) : Prior sig (i+1) c := by
  rcases h with (ordinary | irq | ⟨_,test⟩) | write
  · exact ordinary.prior
  · exact irq.prior
  · obtain ⟨_,hit,svc⟩ := test.bus
    exact .fixed test.clear (hit.fixed svc)
  · exact write.prior

theorem PollCheck.descriptors (h : PollCheck u w e sig i b c o) : TableFrame b c := by
  rcases h with (ordinary | irq | ⟨_,test⟩) | write
  · exact ordinary.descriptors
  · exact trapDescriptors irq
  · exact .stable test.ready.world test.frame
  · exact write.descriptors

omit [Kernel.Proofs.NetworkConfig] in
private theorem memory_from {K : Check} (path : Span e sig K i b j c)
    (present : ∀ {k x y obs}, K k x y obs → Backing x.cpu.external y.cpu.external)
    (tables : TableFrame b c) (keep : Kept b c) (old : UserMemory b.cpu.external) :
    UserMemory c.cpu.external := by
  have backed : Backing b.cpu.external c.cpu.external :=
    path.fold (fun _ state => Backing b.cpu.external state.cpu.external) (fun _ h => h)
      fun _ _ _ _ prev _ step p hp => present step p (prev p hp)
  exact ⟨old.holes.slot keep.tables,old.installed.frame tables.fields,
    fun p hp => backed p (old.trap p hp),fun p hp => backed p (old.nmi p hp),
    fun t p hp => backed p (old.slots t p hp)⟩

theorem TrapSecure.priorBlock (path : Span e sig (TrapSecure D J w e sig) i b j c)
    (start : Prior sig i b) : Prior sig j c :=
  path.fold (Prior sig) start fun _ _ _ _ _ _ step => step.prior

theorem TrapSecure.memory (path : Span e sig (TrapSecure D J w e sig) i b j c)
    (keep : Kept b c) (old : UserMemory b.cpu.external) : UserMemory c.cpu.external :=
  memory_from path (fun step => step.present) (TrapSecure.tables path) keep old

theorem KernelSecure.priorBlock (path : Span e sig (KernelSecure D J w e sig) i b j c)
    (start : Prior sig i b) : Prior sig j c :=
  path.fold (Prior sig) start fun _ _ _ _ _ _ step => step.prior

theorem KernelSecure.memory (path : Span e sig (KernelSecure D J w e sig) i b j c)
    (keep : Kept b c) (old : UserMemory b.cpu.external) : UserMemory c.cpu.external :=
  memory_from path (fun step => step.present) (KernelSecure.tables path) keep old

end Kernel.Proofs.Direct.SlotModel.HighCert
