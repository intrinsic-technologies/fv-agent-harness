import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.MacLogState
import Kernel.Proofs.RunServiceRuntime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Resident (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h k : Nat) (x : PlatformState) : Prop extends Scheduled e sig b k x where
  online : ¬ Tx.nicOffline KernelLinkMap.pinned x →
    Counters x.cpu.external h ∧ Active e sig b h [] k x
  receiver : ∃ r, Active e sig b r [] k x

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs} {K : Check}
  {t : BusCpu} {i : Fin 16} {live : List RxCompletion}

omit [Kernel.Proofs.NetworkConfig] in
theorem Scheduled.through (a : Scheduled e sig b k x) (path : Span e sig K k x j y) :
    Scheduled e sig b j y := by
  apply path.fold (Scheduled e sig b) a
  intro _ _ _ _ before step _
  obtain ⟨_,bus,rfl,_⟩ := retired_iff.mp step
  exact before.next bus

omit [Kernel.Proofs.NetworkConfig] in
theorem Scheduled.offline (a : Scheduled e sig b k x)
    (down : Tx.nicOffline KernelLinkMap.pinned x) (active : Active e sig b h [] k x) :
    Resident e sig b 0 k x :=
  ⟨a,fun up => (up down).elim,h,active⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Resident.ready (a : Resident e sig b h k x) :
    DmaRun.UserReady x.nic.cfg x.nic.dev x.cpu.external := by
  obtain ⟨_,active⟩ := a.receiver
  exact active.ready

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.resident (a : Active e sig b h live k x) (words : Counters x.cpu.external h) :
    Resident e sig b h k x := by
  obtain ⟨tail,run⟩ := a
  exact ⟨run.toScheduled,fun _ => ⟨words,live ++ tail,run⟩,h,live ++ tail,run⟩

theorem Resident.first (posted : NicBar.Posted w e sig b k x j y)
    (zero : memLoad x.cpu.external 0x62a9e8#64 16 = 0) : Resident e sig b 0 j y := by
  obtain ⟨words,a⟩ := Counters.first posted zero
  exact a.resident words

omit [Kernel.Proofs.NetworkConfig] in
theorem Resident.through (a : Resident e sig b h k x)
    (path : Span e sig (Preserves e sig) k x j y)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y) :
    Resident e sig b h j y := by
  obtain ⟨r,rx⟩ := a.receiver
  refine ⟨a.toScheduled.through path,?_,r,(rx.through path).1⟩
  intro up
  obtain ⟨words,active⟩ := a.online (fun off => up (down off))
  exact ⟨words.frame frame,(active.through path).1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.user (a : Active e sig b h live k x) (hw : valid w)
    (ret : UserRun.Retired w e sig k x i t) :
    let y := (complete e (raiseSignal (sig k) x) t).1
    Active e sig b h live (k+1) y ∧
      ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external :=
  a.edge ret.step.retire (a.scheduled.userStep hw ret.step ret.writes)

omit [Kernel.Proofs.NetworkConfig] in
theorem Resident.user (a : Resident e sig b h k x) (hw : valid w)
    (ret : UserRun.Retired w e sig k x i t) :
    Resident e sig b h (k+1) (complete e (raiseSignal (sig k) x) t).1 := by
  obtain ⟨r,rx⟩ := a.receiver
  refine ⟨a.toScheduled.next ret.step,?_,r,(rx.user hw ret).1⟩
  intro up
  have fr := UserRun.stable hw ret.writes ret.step a.dma
    ((Service.bar_base _).trans (nic_addr hw).symm)
  have code : ∀ j : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr j) := by decide
  have same := MacLog.flag_frame fun j => fr _ (.inl (code j))
  obtain ⟨words,active⟩ := a.online fun down => up (same.trans down)
  exact ⟨words.user hw a.toScheduled ret,(active.user hw ret).1⟩

end Kernel.Proofs.Direct.RunService
