import Kernel.Proofs.SlotModelJournalFrame
import Kernel.Proofs.SlotModelNetwork
import Kernel.Proofs.LoaderBoundarySlotJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k u n : Nat}
  {a b c d : PlatformState} {o r : StepObs} {ip : Addr} {x : View}
  {t : BusCpu} {eff : Effect}

omit [Kernel.Proofs.NetworkConfig] in
theorem issueFrame {P : Addr → Prop} (h : Issued e (raiseSignal (sig k) a) t eff)
    (hw : valid w) (svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) t c o)
    (inputs : ∀ p, P p → Inputs p)
    (safe : ∀ p v, (p,v) ∈ eff.write.journal → ¬ P p) :
    Frame P a.cpu.external c.cpu.external := by
  have mem := h.ram
  rw [(raised_fields (sig k) a).2.2.2.2.1] at mem
  have tail := svc.frame
  rw [mem] at tail
  exact (journalFrame _ safe).trans (tail.mono fun p hp => (Inputs.stable hw (inputs p hp)).2)

def RequestStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => LoaderBoundary.Guarded w e sig k a c o ∧
    Frame (fun p => GuardBytes p ∨ BootPT.area p) a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedInput (p : Addr) (h : GuardBytes p ∨ BootPT.area p) : Inputs p :=
  h.elim GuardBytes.input (fun h => Direct.Inputs.tables h)

theorem RequestStep.kernel (h : RequestStep w e sig k a c o) : KernelChecked w e sig k a c o :=
  h.1.1

theorem RequestStep.guards (h : RequestStep w e sig k a c o) :
    Frame GuardBytes a.cpu.external c.cpu.external :=
  h.2.mono fun _ hp => .inl hp

theorem RequestStep.path (path : Span e sig (RequestStep w e sig) k a u c) :
    Span e sig (KernelChecked w e sig) k a u c :=
  path.map fun _ _ _ _ _ step => step.kernel

theorem RequestStep.tables (path : Span e sig (RequestStep w e sig) k a u c) :
    Frame BootPT.area a.cpu.external c.cpu.external :=
  path.fold (fun _ s => Frame BootPT.area a.cpu.external s.cpu.external) (.refl _)
    fun _ _ _ _ prev _ step => prev.trans (step.2.mono fun _ hp => .inr hp)

theorem RequestStep.advance (path : Span e sig (RequestStep w e sig) k a u c)
    (mem : CallMemory e sig b j k a)
    (req : Transport.request lm pin (traceWith e sig b) j k n) :
    Transport.request lm pin (traceWith e sig b) j u n := by
  let inv := fun l y => CoveredPrefix e sig b l ∧ traceWith e sig b l = y ∧
    Transport.request lm pin (traceWith e sig b) j l n
  suffices inv u c from this.2.2
  apply path.fold inv ⟨mem.covered,mem.state,req⟩
  rintro l y z obs ⟨cov,eq,old⟩ edge step
  obtain ⟨cov',eq',_⟩ := edge.actual eq cov
  refine ⟨cov',eq',request_next old ?_ ?_ ?_⟩
  · rw [eq,eq']; exact step.guards
  · rw [eq,eq']; exact step.kernel.root
  · rw [eq']; exact step.kernel.priv.2

end Kernel.Proofs.Direct.SlotModel.SysTransition
