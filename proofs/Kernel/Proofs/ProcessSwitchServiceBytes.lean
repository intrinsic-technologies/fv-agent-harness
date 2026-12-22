import Kernel.Proofs.ProcessSwitchServiceRequest
import Kernel.Proofs.ProcessSwitchServiceBlocked
import Kernel.Proofs.ProcessLaunch
import Kernel.Proofs.AssemblyMatchedTransport
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k i j : Nat} {x : Addr}

theorem serviceStep (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (j+1))
    (first : FirstUser (traceWith e sig b) k) (ki : k ≤ i) (ij : i < j)
    (start : ProcessView.User (traceWith e sig b) i 0)
    (away : ProcessView.Away (traceWith e sig b) 0 i (j+1))
    (call : ProcessView.Call pin (traceWith e sig b) 0 i)
    (region : (c6iMetalLayout.slotRange 0).contains x)
    (excluded : ¬ ProcessView.output (traceWith e sig b i) 0 x)
    (allowed : ProcessView.nr (traceWith e sig b) i ∈ [0,1,25,32,33,34,35])
    (mapped : ProcessView.nr (traceWith e sig b) i = 0 →
      ∀ d < min (regRdx (traceWith e sig b i).cpu).toNat 4096, ∃ p,
        userByteAddress (traceWith e sig b i).cpu.external 0
          ((regRsi (traceWith e sig b i).cpu).toNat+d) true p) :
    PhysicalMemory.read (traceWith e sig b (j+1)).cpu.external x =
      PhysicalMemory.read (traceWith e sig b j).cpu.external x := by
  obtain ⟨entry,n,ip,issued⟩ :=
    ProcessBoundary.issued boot (cov.mono (Nat.succ_le_succ (Nat.le_of_lt ij))) call
  have sim := ProcessBoundary.replay (sig := sig) boot
  have covered := sim.covered.mp cov
  have f := (ProcessLaunch.chosen boot first).1
  have atI := sim.state (cov.mono (by omega : i ≤ j+1))
  unfold ProcessView.nr at allowed mapped
  unfold ProcessView.User at start
  rw [atI] at start allowed mapped excluded
  have gap : ProcessView.Away (Checked.Execution.traceWith e sig b) 0 i (j+1) := by
    intro t lo hi user
    apply away t lo hi
    unfold ProcessView.User
    rw [sim.state (cov.mono (Nat.le_of_lt hi))]
    exact user
  rw [sim.state cov,sim.state (cov.mono (Nat.le_succ j))]
  apply Classical.byContradiction
  intro diff
  have change : ServiceChange e sig b i j x :=
    ⟨covered,region,excluded,diff,mapped,entry.src.user.cpu.ready.slot.image.slots 0⟩
  have family := ProcessBoundary.family.work.physical
  have kj := Nat.le_trans ki (Nat.le_of_lt ij)
  have boundary := (family.step boot f kj covered).boundary
  rcases boundary.accessPath with ⟨svc,user⟩ | ⟨q,num,req⟩ | retry | ⟨_,guard⟩
  · exact gap j ij (Nat.lt_succ_self _) ⟨user,svc.2.1⟩
  · exact change.request entry issued start gap ij allowed req
  · exact change.blocked start gap ij allowed retry
  obtain ⟨_,_,steps⟩ := (family.visits boot f).traceThrough (b₀ := b) (k := j+1)
    rfl f.covered (by omega) (fun _ _ lt _ gone => gone (covered.mono lt))
  have edge := (steps j kj (Nat.lt_succ_self _)).1
  exact change.diff (guardedSlot edge (guard covered) x region)

theorem serviceByte (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (j+1))
    (first : FirstUser (traceWith e sig b) k) (ki : k ≤ i) (ij : i < j)
    (start : ProcessView.User (traceWith e sig b) i 0)
    (away : ProcessView.Away (traceWith e sig b) 0 i (j+1))
    (_prior : ∀ l, k ≤ l → l < i → ProcessView.Call pin (traceWith e sig b) 0 l →
      ProcessView.nr (traceWith e sig b) l ∈ [0,1,32,33,34,35])
    (call : ProcessView.Call pin (traceWith e sig b) 0 i)
    (region : (c6iMetalLayout.slotRange 0).contains x)
    (excluded : ¬ ProcessView.output (traceWith e sig b i) 0 x)
    (active : (ProcessView.nr (traceWith e sig b) i ∈ [0,1,25,32,33,34,35] ∧
        Transport.request ProcessView.link pin (traceWith e sig b) i j
          (ProcessView.nr (traceWith e sig b) i)) ∨
      (ProcessView.nr (traceWith e sig b) i ∈ [0,1] ∧
        Transport.blockedRetry ProcessView.link pin (traceWith e sig b) j))
    (mapped : ProcessView.nr (traceWith e sig b) i = 0 →
      ∀ d < min (regRdx (traceWith e sig b i).cpu).toNat 4096, ∃ p,
        userByteAddress (traceWith e sig b i).cpu.external 0
          ((regRsi (traceWith e sig b i).cpu).toNat+d) true p) :
    PhysicalMemory.read (traceWith e sig b (j+1)).cpu.external x =
      PhysicalMemory.read (traceWith e sig b j).cpu.external x := by
  have allowed : ProcessView.nr (traceWith e sig b) i ∈ [0,1,25,32,33,34,35] := by
    rcases active with ⟨ok,_⟩ | ⟨io,_⟩
    · exact ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at io ⊢
    omega
  exact serviceStep boot cov first ki ij start away call region excluded allowed mapped

end Kernel.Proofs.Direct.ProcessSwitch
