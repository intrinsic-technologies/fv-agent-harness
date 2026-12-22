import Kernel.Proofs.ProcessFileBytesIntervals
import Kernel.Proofs.ScheduleRunParkAdvanceTrace
import Kernel.Proofs.ScheduleRunParkWakeFrame
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open RunGuardCold ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {s : TraceStates} {v : Fin 16} {dest : Option (Fin 16)}
    {a c : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.ofFrames
    (fr : Frame (fun q => 0x222ae0 ≤ q.toNat ∧ q.toNat < 0x629300)
      (s k).cpu.external (s (k+1)).cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains (s k).cpu.external (s (k+1)).cpu.external) :
    Preserves s k (k+1) := by
  have agree : X86Proofs.Refine.AgreeOn ramfsInvSupport (s k).cpu.external (s (k+1)).cpu.external := by
    have bounds : ∀ r ∈ ramfsInvSupport,
        0x222ae0 ≤ r.start ∧ r.start + r.size ≤ 0x629300 := by decide +kernel
    intro r hr j hj
    have := bounds r hr
    symm
    apply fr
    rw [addr_nat (by omega)]
    omega
  intro fs
  refine ⟨RamfsInv.of_agreeOn agree fs,?_⟩
  intro u pos present t lo hi
  rcases Nat.eq_or_lt_of_le hi with rfl | early
  · exact ⟨rfl,present,rfl⟩
  obtain rfl : k = t := by omega
  exact cellOfFrames (MetaAgree.of_agreeOn agree (by simp [ramfsInvSupport])) pool fs present

theorem trapPool (hw : valid w) (tick : SlotModel.Trap.Checked w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  apply tick.outside.mono
  intro p hp
  have out := poolOutside hw hp
  refine ⟨out.1,?_⟩
  rintro (ws | ist)
  · exact out.2 ws
  · have low : 0x100000000 ≤ p.toNat := hp.1
    unfold SlotModel.Trap.Ist at ist
    omega

theorem Preserves.scan (hw : valid w)
    (tick : ParkScanTick w e sig dest k (s k) (s (k+1)) o) : Preserves s k (k+1) := by
  apply Preserves.ofFrames
  · exact (tick.frame hw).mono fun _ h => .inr ⟨by omega,by omega⟩
  rcases tick with logged | switched
  · exact trapPool hw logged.control.1.1.1.1
  exact switched.stable.mono fun _ h => (poolOutside hw h).1

theorem Preserves.wake (hw : valid w)
    (tick : ParkWakeTick v w e sig k (s k) (s (k+1)) o) : Preserves s k (k+1) :=
  Preserves.step (ParkWake.tables tick.outside) (trapPool hw tick.step.1)

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.metadata
    (metadata : Frame FsRun.Metadata (s k).cpu.external (s (k+1)).cpu.external)
    (pool : Frame c6iMetalLayout.ramfsPool.contains (s k).cpu.external (s (k+1)).cpu.external) :
    Preserves s k (k+1) :=
  Preserves.ofFrames (metadata.mono fun _ h => .inr h) pool

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.interval {l : Nat} (le : k ≤ l)
    (steps : ∀ t, k ≤ t → t < l → Preserves s t (t+1)) : Preserves s k l := by
  induction le with
  | refl => exact Preserves.refl s k
  | @step t le ih =>
    exact (ih (fun r lo hi => steps r lo (Nat.lt_succ_of_lt hi))).trans
      (steps t le (Nat.lt_succ_self _)) (Nat.le_succ _)

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserves.callback {b : PlatformState} {l m : Nat} {P : Check} {Q : Resume.Post}
    (plan : Resume.PlanCost e sig P m k a Q)
    (actual : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (frame : ∀ {t x y obs}, P t x y obs →
      x.cpu.CPL = 0 ∧ Frame FsRun.Metadata x.cpu.external y.cpu.external ∧
        Frame c6iMetalLayout.ramfsPool.contains x.cpu.external y.cpu.external) :
    ∃ r y, k + m ≤ r ∧ r ≤ l ∧ Preserves (traceWith e sig b) k r ∧
      Span e sig P k a r y ∧ Q r y := by
  obtain ⟨r,y,path,hi,_,elapsed,out⟩ := KeyHandoff.before_user plan.history.toPrefix
    actual cov (fun hit => (frame hit).1) le user
  refine ⟨r,y,elapsed,hi,?_,path,out⟩
  apply Preserves.interval (by omega)
  intro t lo lt
  have tick := (path.traced actual cov).2.2 t lo lt
  exact Preserves.metadata (frame tick).2.1 (frame tick).2.2

end Kernel.Proofs.Direct.ProcessFileBytes
