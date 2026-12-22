import Kernel.Proofs.RunServiceReplayed
import Kernel.Proofs.RunServiceRefill
import Kernel.Proofs.RunServicePolicy
import Kernel.Proofs.HighCertSlotScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {m : Ram}
  {live : List RxCompletion} {c : RxCompletion}

theorem Replayed.dma (irq : Replayed w e sig k x y o) : CpuDma e sig k x := by
  apply cpu_frame irq.2
  intro p u mem rx
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at rx
  cases irq.1 with
  | enter pause =>
    have frame := pause.trip.delivery.stores.mem_iff.mp
      (List.mem_map_of_mem (f := Prod.fst) mem)
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp frame
    have bound := List.mem_range.mp hi
    change BitVec.ofNat 64 (0x1208fd8 + i) = p at eq
    rw [addr_eq,addr_nat (by omega)] at eq
    omega
  | leave pause =>
    rw [pause.trip.restore.stores] at mem
    contradiction

theorem Replayed.frame (irq : Replayed w e sig k x y o) :
    ∃ r, retiredMemory e (raiseSignal (sig k) x) = some r ∧
      Frame NicBar.RxRing x.cpu.external r := by
  obtain ⟨r,ret,fr⟩ := irq.dma
  exact ⟨r,ret,fr.mono fun _ hp => NicBar.RxRing.dma hp⟩

theorem Refill.interrupt (a : Refill e sig b h c live m k x)
    (edge : Edge e sig k x y o) (irq : Replayed w e sig k x y o) :
    Refill e sig b h c live m (k+1) y := by
  obtain ⟨r,ret,fr⟩ := irq.frame
  exact a.advance edge (.interrupt irq.1 irq.2) ret (a.sq.trans fr)

theorem Active.pauses (a : Active e sig b h live k x)
    (path : Span e sig (Replayed w e sig) k x j y) :
    Active e sig b h live j y ∧ Frame NicBar.RxRing x.cpu.external y.cpu.external ∧
      ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external := by
  obtain ⟨next,held⟩ := a.through (path.map fun _ _ _ _ _ irq => .interrupt irq.1 irq.2)
  refine ⟨next,?_,held⟩
  have both := path.fold (fun i z => Active e sig b h live i z ∧
    Frame NicBar.RxRing x.cpu.external z.cpu.external) ⟨a,.refl _⟩ (by
      intro i u z obs prev edge irq
      obtain ⟨r,ret,cpu⟩ := irq.frame
      have safe := Preserves.interrupt irq.1 irq.2
      have sq := prev.1.scheduled.sq edge ret (prev.1.stepTargets edge safe)
      exact ⟨(prev.1.edge edge safe).1,prev.2.trans (cpu.trans sq)⟩)
  exact both.2

end Kernel.Proofs.Direct.RunService
