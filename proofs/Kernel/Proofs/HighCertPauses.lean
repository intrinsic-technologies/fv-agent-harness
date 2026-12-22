import Kernel.Proofs.HighCertSlotScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c d : PlatformState} {o r : StepObs}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

inductive Interruption (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check
  | enter {k : Nat} {a d c : PlatformState} {o r : StepObs} : Ready w e a → Segments a → Pause w e sig k a d c o r →
      Interruption w e sig k a d o
  | leave {k : Nat} {a d c : PlatformState} {o r : StepObs} : Ready w e a → Segments a → Pause w e sig k a d c o r →
      Interruption w e sig (k+1) d c r

namespace Interruption
variable (h : Interruption w e sig i b c o)
include h

theorem trace : Trace D J w e sig i b c o := by
  cases h with
  | enter hb sg trip => exact .enter hb sg trip
  | leave hb sg trip => exact .leave hb sg trip

theorem slot : SlotModel.Interruption w e sig i b c o := by
  cases h with
  | enter _ _ trip => exact .enter trip.toPause
  | leave _ _ trip => exact .leave trip.toPause

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) :=
  (h.trace (D := fun _ => False) (J := fun _ _ => False)).replays

theorem present : Backing b.cpu.external c.cpu.external :=
  fun _ hp => (h.trace (D := fun _ => False) (J := fun _ _ => False)).present hp

theorem stores (p : Addr) (v : UInt8) (mem : (p,v) ∈ storesAt e (raiseSignal (sig i) b)) :
    NmiFrameBytes awsInterruptProfile p := by
  cases h with
  | enter _ _ trip => exact trip.saved p v mem
  | leave _ _ trip =>
    rw [trip.trip.restore.stores] at mem
    exact (List.not_mem_nil mem).elim

theorem retired : ∃ m, retiredMemory e (raiseSignal (sig i) b) = some m ∧
    Frame (Held D) b.cpu.external m :=
  pauseRetired h.replays h.stores

theorem aperture (back : FlowCert.DmaBacked b.cpu.external) :
    FlowCert.DmaBacked c.cpu.external := fun p hp => h.present p (back p hp)
end Interruption

theorem Pause.resume (trip : Pause w e sig i b d c o r) (h : Ready w e b) (seg : Segments b) :
    Ready w e c ∧ Kept b c ∧ Matches (fun _ => False) (view b) (view c) := by
  obtain ⟨kept,res⟩ := Kept.resume h.toReady trip.ready trip.trip trip.mx
  have en : Interruption w e sig i b d o := .enter h seg trip
  have lv : Interruption w e sig (i+1) d c r := .leave h seg trip
  refine ⟨⟨trip.ready,?_,lv.aperture (en.aperture h.aperture)⟩,kept,
    res.pc,res.regs,res.flags,trip.trip.restore.frame.mono ?_⟩
  · rw [kept.root]
    exact h.root.frame kept.tables
  · exact fun _ hp => hp.stable h.world (fun _ => id)

end Kernel.Proofs.Direct.SlotModel.HighCert
