import Kernel.Proofs.ProcessPipeCallArgs
import Kernel.Proofs.ProcessPipeCallReadFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Suspended
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i t j n : Nat} {v : Fin 16} {x : Addr} {o : StepObs}
  {P : Check} {Q : Resume.Post} {J : Addr → UInt8 → Prop} {D : Addr → Prop}
  {s : TraceStates}

omit [Kernel.Proofs.NetworkConfig] in
theorem beforeChange (path : Resume.PlanCost e sig P n t a Q)
    (actual : traceWith e sig b t = a) (tj : t ≤ j) (cov : CoveredPrefix e sig b (j+1))
    (diff : peek (traceWith e sig b (j+1)).cpu.external x ≠
      peek (traceWith e sig b j).cpu.external x)
    (same : P j (traceWith e sig b j) (traceWith e sig b (j+1)) (obsWith e sig b j) →
      peek (traceWith e sig b (j+1)).cpu.external x = peek (traceWith e sig b j).cpu.external x) :
    ∃ r y, t+n ≤ r ∧ r ≤ j ∧ Span e sig P t a r y ∧ traceWith e sig b r = y ∧ Q r y := by
  have cv := cov.mono (show t ≤ j+1 by omega)
  have early : ∀ {r y}, Span e sig P t a r y → r ≤ j := by
    intro r y span
    exact Nat.le_of_not_gt fun jr => diff (same ((span.traced actual cv).2.2 j tj jr))
  rcases path.until (show t ≤ j+1 by omega) with ⟨r,y,span,long,_,post⟩ | ⟨y,span⟩
  · exact ⟨r,y,long,early span,span,(span.traced actual cv).2.1,post⟩
  exact (Nat.not_succ_le_self _ (early span)).elim

theorem store (hw : valid w) (reg : (c6iMetalLayout.slotRange 0).contains x)
    (off : ∀ value, ¬ J x value)
    (step : SlotModel.HighCert.TrapSecure D J w e sig j a c o) :
    peek c.cpu.external x = peek a.cpu.external x := by
  have outside := SlotModel.NanoTime.slot_outside hw 0 x reg
  obtain ⟨r,retired,fr⟩ := RunService.cpu_frame (D := fun q => q = x) step.replays (by
    rintro q v mem rfl
    exact off v (step.journal mem outside.2 outside.1.1))
  refine (fr.trans (device_frame_on step.edge retired step.dma
    (SlotModel.SysTransition.trap_bar step) ?_)) x rfl
  rintro q rfl nic
  exact RunSecurity.nic_outside_slot hw nic 0 reg

omit [Kernel.Proofs.NetworkConfig] in
theorem pool (w : InitialWorld) (reg : (c6iMetalLayout.slotRange 0).contains x) :
    ∀ value, ¬ SlotModel.HighCopy.PoolLog w x value := by
  intro _ log
  exact Nat.not_lt_of_ge (Nat.le_trans (c6iMetalLayout_slotBounds 0).1 reg.1) log.2

omit [Kernel.Proofs.NetworkConfig] in
theorem buffer (tree : UserState.Tree a.cpu.external v) (eq : v = 0)
    (args : Arguments s i (view a)) (fr : Frame (UserState.Reads 0) (s i).cpu.external a.cpu.external)
    (num : ProcessView.nr s i = 0) (le : n ≤ SlotModel.SysRead.count (view a))
    (out : ¬ ProcessView.output (s i) 0 x) :
    ∀ value, ¬ target a.cpu.external v a.cpu.GPR[2] n x value := by
  subst v
  rintro _ ⟨d,hd,hit⟩
  apply out
  change (s i).cpu.GPR[0].toNat = 0 at num
  simp only [ProcessView.output,num]
  have ptr : a.cpu.GPR[2] = (s i).cpu.GPR[6] := args.ptr
  rw [ptr] at hit
  unfold SlotModel.SysRead.count at le
  rw [args.len] at le
  exact ⟨d,Nat.lt_of_lt_of_le hd le,(addressKeep tree (fun p hp =>
    (readsTables fr p hp).symm)).mp hit⟩

end Kernel.Proofs.Direct.ProcessSwitch.Suspended
