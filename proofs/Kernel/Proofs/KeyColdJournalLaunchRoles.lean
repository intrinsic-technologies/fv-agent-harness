import Kernel.Proofs.HighCertWitness
import Kernel.Proofs.KeyColdJournal
import Kernel.Proofs.LoaderBoundaryReplay

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i n : Nat} {o : StepObs} {x : View}
  {J : Addr → UInt8 → Prop} {D : Addr → Prop} {Q : View → Prop}

theorem Clean.extraIssued {eff : Effect} {t : BusCpu}
    (issue : LoaderBoundary.Issued e (raiseSignal (sig i) a) t eff) :
    Clean e sig i a c o := by
  apply Clean.offStack
  intro _ p v hit
  rw [issue.log] at hit
  have hp := issue.allowed.dest hit
  unfold LoaderBoundary.Workspace LoaderBoundary.Extra Workspace at hp
  change ¬ (0x1208000 ≤ p.toNat ∧ p.toNat < 0x1209000)
  omega

private theorem highDest {m : Ram} {z : Write} {p : Addr} {v : UInt8}
    (ok : HighCert.Allowed m z) (hit : (p,v) ∈ z.journal) : HighCert.Target p := by
  cases z with
  | none => cases hit
  | @store n addr value =>
    obtain ⟨_,area⟩ := ok
    obtain ⟨l,hl,rfl,_⟩ := (BusMemory.entry_iff addr p value v).mp hit
    rcases area.mapping with hi | ⟨_,low⟩
    · exact .inr (hi.byte hl)
    · exact .inl (low.byte l hl)

variable [Kernel.Proofs.NetworkConfig]

theorem Clean.high (h : HighCert.Trace D J w e sig i a c o) : Clean e sig i a c o := by
  cases h with
  | enter ready trip => exact Clean.quiet (.enter ready.toReady trip)
  | leave _ trip => exact Clean.quiet (.leave trip)
  | issue step =>
    obtain ⟨_,issue,_⟩ := step.bus
    apply Clean.offStack
    intro _ p v hit
    rw [issue.log] at hit
    have hp := highDest issue.allowed hit
    unfold HighCert.Target HighCert.Writable HighCert.Dma Workspace at hp
    change ¬ (0x1208000 ≤ p.toNat ∧ p.toNat < 0x1209000)
    omega

end Kernel.Proofs.Direct.KeyHandoff
