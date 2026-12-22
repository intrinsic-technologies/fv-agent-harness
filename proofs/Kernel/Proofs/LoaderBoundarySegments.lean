import Kernel.Proofs.ConsoleRunScheduled
import Kernel.Proofs.HighCertWitness
import Kernel.Proofs.LoaderBoundaryReplay

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Nat} {o : StepObs} {t : BusCpu} {eff : Effect}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop}

theorem raiseES (s : Option AsyncSignal) (b : PlatformState) :
    (raiseSignal s b).cpu.ES = b.cpu.ES := by
  rcases s with _ | (_ | _) <;> rfl

theorem issuedFields (edge : Edge e sig i b c o) (bus : BusStep e (raiseSignal (sig i) b) t)
    (actual : Realizes (input e (raiseSignal (sig i) b)) t eff) :
    c.cpu.ES = b.cpu.ES ∧ c.cpu.RFLAGS = eff.flags := by
  obtain ⟨eq,_⟩ := PlatformStepResult.next.inj (bus.retire.symm.trans edge)
  rw [← eq]
  exact ⟨Eq.trans (congrArg (·.ES) actual.fixed) (raiseES _ _),actual.flags⟩

theorem Issued.es (iss : Issued e (raiseSignal (sig i) b) t eff) (edge : Edge e sig i b c o) :
    c.cpu.ES = b.cpu.ES :=
  (issuedFields edge iss.uniform.1 iss.raw).1

variable [Kernel.Proofs.NetworkConfig]

theorem pauseFields (pause : Console.Pause w e sig i b c o) :
    c.cpu.ES = b.cpu.ES ∧ c.cpu.RFLAGS = b.cpu.RFLAGS := by
  have es := raiseES (sig i) b
  have flags : (raiseSignal (sig i) b).cpu.RFLAGS = b.cpu.RFLAGS :=
    congrArg View.flags (view_raise (sig i) b)
  cases pause with
  | enter _ trip => rw [trip.enter.cpu]; exact ⟨es,flags⟩
  | leave _ trip => rw [trip.leave.cpu]; exact ⟨es,flags⟩

theorem highES (h : HighCert.Trace D J w e sig i b c o) : c.cpu.ES = b.cpu.ES := by
  cases h with
  | enter pre trip => exact (pauseFields (.enter pre.toReady trip)).1
  | leave pre trip => exact (pauseFields (.leave pre.toReady trip)).1
  | issue step =>
    obtain ⟨_,iss,svc⟩ := step.bus
    exact (congrArg (·.ES) (iss.fixed svc)).trans (raiseES _ _)

theorem lowES (edge : Edge e sig i b c o)
    (proof : (∃ t eff, Issued e (raiseSignal (sig i) b) t eff) ∨ Console.Pause w e sig i b c o) :
    c.cpu.ES = b.cpu.ES := by
  rcases proof with ⟨_,_,iss⟩ | pause
  · exact iss.es edge
  · exact (pauseFields pause).1

def KeepsDirection (x : View) (Q : View → Prop) (y : View) : Prop :=
  Q y ∧ dfBit y.flags = dfBit x.flags

end Kernel.Proofs.Direct.LoaderBoundary
