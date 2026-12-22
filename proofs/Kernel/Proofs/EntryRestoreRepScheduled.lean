import Kernel.Proofs.EntryRestoreRepStaging
import Kernel.Proofs.RunNmiRep
import Kernel.Proofs.BootContinuationInterrupt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j : Wipe} {k : Nat} {a b c : PlatformState} {o : StepObs}

inductive Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (j : Wipe) : Check
  | ordinary {i k a c o} : Witness w e sig j i k a c o → Checked w e sig j k a c o
  | enter {i k a d c o r} : Cursor j i a → Live.Ready w e (normalized a) →
      RunNmi.RepRoundTrip w e sig k a d c o r → Checked w e sig j k a d o
  | leave {i k a d c o r} : Cursor j i a → Live.Ready w e (normalized a) →
      RunNmi.RepRoundTrip w e sig k a d c o r → Checked w e sig j (k+1) d c r

theorem plan (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b) (cur : Cursor j 0 b) :
    Resume.PlanCost e sig (Checked w e sig j) j.count k b (Post w e sig j k b) := by
  refine planWith pre cur (fun witness => .ordinary witness) ?_
  intro i l x h ready go
  obtain ⟨d,c,o,r,t⟩ := RunNmi.repRoundTrip he ready h.pt h.root h.text go
  exact ⟨d,c,o,r,t.trip,.enter h ready t,.leave h ready t,t.pending,t.ready,t.es,t.cr3⟩

namespace Checked
variable (h : Checked w e sig j k a c o)
include h

theorem tracked : Live.Tracked w e sig k a c o := by
  cases h with
  | ordinary hit => exact hit.tracked
  | enter _ _ t => exact t.trackedEnter
  | leave _ _ t => exact t.trackedLeave

theorem ring : a.cpu.CPL = 0 := by
  cases h with
  | ordinary hit => exact hit.ring
  | enter _ pre _ => exact pre.cpu.core.priv
  | leave _ _ t => exact t.landing.1

theorem replays : MacLog.Replays e (raiseSignal (sig k) a) := by
  cases h with
  | ordinary hit =>
    apply MacLog.Replays.ofGenerated hit.step
    rw [(hit.cur.raise _).store]
    exact .store _ _ _
  | enter _ _ t => exact t.enterReplays
  | leave _ _ t => exact t.leaveReplays

theorem modelReplay : BootPair.ModelReplay w e sig k a := by
  cases h with
  | ordinary hit => exact hit.modelReplay
  | enter _ _ t => exact RunNmi.Prepared.modelReplay t.prepared
  | @leave _ _ b _ _ _ _ _ _ t => exact RunNmi.Returning.modelReplay (prev := b.cpu) t.returning

theorem offStack (normal : ¬ Resume.Delivered a c) (p : Addr) (v : UInt8)
    (hit : (p,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    ¬ awsInterruptProfile.nmiStack.contains p := by
  cases h with
  | ordinary issue => exact issue.offStack p v hit
  | enter _ _ t => exact (normal t.trip.block).elim
  | leave _ _ t => rw [t.trip.restore.stores] at hit; cases hit

theorem barFrame : Console.BarFrame e sig k a := by
  cases h with
  | ordinary hit => exact hit.barFrame
  | enter _ pre t =>
    refine ⟨pre.precise.ready.events,_,t.uniformEnter.1.ram,?_⟩
    have fr := RunNmi.enter_frame e (raiseSignal (sig k) a)
    rw [(raised_fields (sig k) a).2.2.2.2.1] at fr
    refine fr.mono fun p hp hit => InterruptFrame.off_nic pre.cpu.world hit (.inr ?_)
    have bar : a.nic.cfg.mmioBase = w.nicMmioBase := pre.bar
    rw [← bar]
    exact hp
  | @leave _ i _ _ _ _ _ _ _ t =>
    refine ⟨t.enter.precise.ready.events,_,t.uniformLeave.1.ram,?_⟩
    change Frame _ a.cpu.external (raiseSignal (sig (i+1)) a).cpu.external
    rw [(raised_fields (sig (i+1)) a).2.2.2.2.1]
    exact .refl _

end Checked

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
