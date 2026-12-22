import Kernel.Proofs.HighCertPublic
import Kernel.Proofs.HighCertScheduled

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {D P : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Nat} {b c : PlatformState} {o : StepObs}

theorem Journal.frameOutside {d : Write} (log : Journal J d)
    (keep : ∀ p, P p → ¬ Workspace p ∧ ∀ v, ¬ J p v) (m : Ram) :
    Frame P m (d.ram m) := by
  cases d with
  | none => exact .refl _
  | @store n a v =>
    intro p hp
    apply memStore_getElem?_of_ne
    intro i hi eq
    exact (keep p hp).2 (storedByte v i) (log p _
      ((BusMemory.entry_iff a p v _).mpr ⟨i,hi,eq,rfl⟩) (keep p hp).1)

variable [Kernel.Proofs.NetworkConfig]

theorem Trace.frameOutside (edge : Trace D J w e sig i b c o)
    (keep : ∀ p, P p → ¬ Workspace p ∧ ∀ v, ¬ J p v)
    (stable : ∀ p, P p → Resume.StableByte w p) :
    Frame P b.cpu.external c.cpu.external := by
  cases edge with
  | issue step =>
    obtain ⟨_,issued,svc⟩ := step.bus
    have fr := svc.frame
    rw [issued.ram,(raised_fields (sig i) b).2.2.2.2.1] at fr
    exact (issued.recorded.frameOutside keep _).trans (fr.mono fun p hp => (stable p hp).2)
  | enter _ trip =>
    have fr := Nmi.enter_frame e (raiseSignal (sig i) b)
    rw [(raised_fields (sig i) b).2.2.2.2.1] at fr
    exact (fr.mono fun p hp => (stable p hp).1).trans
      (trip.enter.frame.mono fun p hp => (stable p hp).2)
  | @leave k a _ _ _ _ _ trip =>
    have fr := trip.leave.frame
    have eq : (Nmi.restoreCpu e sig k a b).external.ram = b.cpu.external :=
      (raised_fields (sig (k+1)) b).2.2.2.2.1
    rw [eq] at fr
    exact fr.mono fun p hp => (stable p hp).2

end Kernel.Proofs.Direct.HighCert
