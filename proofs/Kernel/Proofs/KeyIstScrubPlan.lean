import Kernel.Proofs.KeyIstScrubService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j k n : Nat} {b c b₀ : PlatformState} {o : StepObs}

inductive ScrubCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check
  | store {i j : Nat} {b c : PlatformState} {o : StepObs} : ScrubStore w e sig j i b c o → ScrubCheck w e sig i b c o
  | enter {i : Nat} {b d c : PlatformState} {o r : StepObs} : Live.Ready w e b → Nmi.LiveRoundTrip w e sig i b d c o r →
      ScrubCheck w e sig i b d o
  | leave {i : Nat} {b d c : PlatformState} {o r : StepObs} : Nmi.LiveRoundTrip w e sig i b d c o r →
      ScrubCheck w e sig (i+1) d c r

namespace ScrubCheck

theorem tracked (h : ScrubCheck w e sig i b c o) : Live.Tracked w e sig i b c o := by
  cases h with
  | store s => exact s.tracked
  | enter _ t => exact Live.Tracked.enter t
  | leave t => exact Live.Tracked.leave t

theorem writes (h : ScrubCheck w e sig i b c o) (p : Addr) (v : UInt8)
    (hit : (p,v) ∈ storesAt e (raiseSignal (sig i) b)) :
    NmiFrameBytes awsInterruptProfile p := by
  cases h with
  | store s => exact (s.stored hit).2.1
  | enter _ t =>
    exact perm_nmiFrameAddresses_subset (prof := awsInterruptProfile) (by decide) (by decide)
      t.trip.delivery.stores p v hit
  | leave t =>
    rw [t.trip.restore.stores] at hit
    exact (List.not_mem_nil hit).elim

theorem scrub (h : ScrubCheck w e sig i b c o) (ordinary : ¬ Resume.Delivered b c)
    (p : Addr) (v : UInt8) (hit : (p,v) ∈ storesAt e (raiseSignal (sig i) b)) :
    KernelLinkMap.pinned.isPrivateIst2ScrubPc b.cpu.RIP ∧
    NmiFrameBytes awsInterruptProfile p ∧ v = 0 := by
  cases h with
  | store s => exact s.stored hit
  | enter _ t => exact (ordinary t.trip.block).elim
  | leave t =>
    rw [t.trip.restore.stores] at hit
    exact (List.not_mem_nil hit).elim

end ScrubCheck

inductive ScrubWait (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) : Nat → PlatformState → Prop
  | start : ScrubWait w e sig i b i b
  | pause {k a d c o r} : ScrubWait w e sig i b k a → Live.Ready w e a →
      Nmi.LiveRoundTrip w e sig k a d c o r → ScrubWait w e sig i b (k+2) c

namespace ScrubWait

theorem resumeView (h : ScrubWait w e sig i b k c) : Matches (view b) (view c) := by
  induction h with
  | start => exact .refl _
  | pause _ _ trip ih => exact ih.trans (Live.resumeMatches trip)

theorem frame (h : ScrubWait w e sig i b k c) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  induction h with
  | start => exact .refl _
  | pause _ _ trip ih => exact ih.trans trip.trip.restore.frame

end ScrubWait

theorem scrubOne (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (hj : j < 5) (pc : b.cpu.RIP = scrubPc j) :
    Resume.PlanCost e sig (ScrubCheck w e sig) 1 i b
      (fun l d => ∃ k a o, l = k+1 ∧ ScrubWait w e sig i b k a ∧
        ScrubStore w e sig j k a d o) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ ScrubWait w e sig i b k a) ⟨h,.start⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,wait⟩ blocked
    have ip : a.cpu.RIP = scrubPc j := wait.resumeView.pc.trans pc
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,edge,store,carry⟩ := scrubStore ha hj ip clear
    exact ⟨c,o,edge,.store store,⟨k,a,o,rfl,wait,store⟩,carry⟩
  · rintro k a _ _ ⟨ha,wait⟩ go
    have ip : a.cpu.RIP = scrubPc j := wait.resumeView.pc.trans pc
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (ip.symm ▸ (scrubEncoded hj).1) ha.precise ha.dma ha.bar go
    exact ⟨_,c,trip.trip.detour (.enter ha trip) (.leave trip),
      ⟨ha.resume trip,.pause wait ha trip⟩,trip.consumes⟩

inductive ScrubRun (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) : Nat → Nat → PlatformState → Prop
  | start : Live.Ready w e b → b.cpu.RIP = scrubPc 0 → ScrubRun w e sig i b 0 i b
  | snoc {n k a l d c o} : ScrubRun w e sig i b n k a → ScrubWait w e sig k a l d →
      ScrubStore w e sig n l d c o → ScrubRun w e sig i b (n+1) (l+1) c

namespace ScrubRun

theorem ready (h : ScrubRun w e sig i b n k c) : Live.Ready w e c := by
  cases h with
  | start pre _ => exact pre
  | snoc _ _ step => exact step.ready

theorem pc (h : ScrubRun w e sig i b n k c) : c.cpu.RIP = scrubPc n := by
  cases h with
  | start _ ip => exact ip
  | snoc _ _ step => exact step.next

theorem regs (h : ScrubRun w e sig i b n k c) : c.cpu.GPR = b.cpu.GPR := by
  induction h with
  | start => rfl
  | snoc _ wait step ih => exact step.regs.trans (wait.resumeView.regs.trans ih)

theorem flags (h : ScrubRun w e sig i b n k c) : c.cpu.RFLAGS = b.cpu.RFLAGS := by
  induction h with
  | start => rfl
  | snoc _ wait step ih => exact step.flags.trans (wait.resumeView.flags.trans ih)

theorem frame (h : ScrubRun w e sig i b n k c) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  induction h with
  | start => exact .refl _
  | snoc _ wait step ih => exact (ih.trans wait.frame).trans step.frame

theorem last (h : ScrubRun w e sig i b (n+1) k c) :
    WordAt c.cpu.external (scrubAddr n) 0 := by
  cases h with
  | snoc _ _ step => exact step.word

end ScrubRun

theorem scrubPrefix (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = scrubPc 0) (n : Nat) (hn : n ≤ 5) :
    Resume.PlanCost e sig (ScrubCheck w e sig) n i b (ScrubRun w e sig i b n) := by
  induction n with
  | zero => exact .here (.start h pc)
  | succ n ih =>
    refine (ih (by omega)).bind (m := 1) fun {k a} run => ?_
    refine (scrubOne (sig := sig) (i := k) he run.ready (by omega : n < 5) run.pc).weaken ?_
    rintro l c ⟨j,d,o,rfl,wait,store⟩
    exact .snoc run wait store

end Kernel.Proofs.Direct.KeyHandoff
