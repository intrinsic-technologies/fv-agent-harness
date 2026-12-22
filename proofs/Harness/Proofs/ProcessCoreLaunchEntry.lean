import Harness.Proofs.ProcessCoreState

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem start_checked {r : KernelRun} {k n j : Nat} {ed : Edition} (view : CoreView r k n)
    (elf : r.world.elfController = Built.image ed)
    (hi : j ≤ k+n) (visit : FirstVisit r.state 2 j) :
    ∃ s p q, Aligned (fun _ => true) (r.state j) s ∧ Compiled.Sequence s q ∧
      Sending (Built.image ed) ed (Controller.owner ed) p q (Harness.prior []) (Dispatch.initialLeft (Controller.owner ed))
        (Dispatch.transcript (Controller.owner ed) []) := by
  obtain ⟨win,load⟩ := launch_image view elf
  obtain ⟨init,regs,mem⟩ := launch_guest view elf hi visit
  let g := guest (r.state k).cpu.external
  let s := withVectors g (r.state j)
  have flags : status (r.state j).cpu.RFLAGS = 0 := by
    have keep := congrArg (fun w : BitVec 64 => w &&& 0xcd5) init.flags
    rw [BitVec.and_assoc] at keep
    exact keep
  have initial : status g.RFLAGS = 0 := by kernel_rfl
  have aligned : Aligned (fun _ => true) (r.state j) s :=
    vectors_aligned (s := g) init.rip regs (flags.trans initial.symm) mem
  have file := Built.file ed
  have entry := guest_ready file win load
  have same : Binary.Change g s seenAddr.toNat (2^64) := Binary.Change.still (by kernel_rfl)
  have ready : ReadyToStep s := entry.entry.ready.of_fixedPart vectors_fixed (by kernel_rfl)
  have start : Controller.Ready (Built.image ed) s ed (Controller.owner ed) :=
    ⟨entry.file,entry.entry.modified same (by decide) ready (by kernel_rfl),by kernel_rfl,
      entry.access.move same,entry.prompt.later same (Nat.le_refl _),entry.space.later same⟩
  obtain ⟨p,q,steps,send⟩ := sending_from_checked ((guest_change file win load).then same) start
  exact ⟨s,p,q,aligned,steps,send⟩

end JobChannel.HTTPS.Agent.ProcessCore
