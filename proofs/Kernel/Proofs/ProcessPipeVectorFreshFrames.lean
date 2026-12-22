import Kernel.Proofs.ProcessPipeVectorFreshBody
import Kernel.Proofs.NanoTimeSlotFrame
import Kernel.Proofs.SysTransitionStoreTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open SlotModel.VectorIO
open RunGuardCold.Fresh (EndAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

def LoggedStep (s : TraceStates) (k j : Nat) (i : Slot) (dir : Bool) : Check :=
  fun t x y o => FreshStep s k j i dir t x y o ∧ x.cpu.CPL = 0

def ReadsKept (i : Slot) (dir : Bool) (a c : PlatformState) : Prop :=
  ∀ v, v ≠ i ∨ dir = true → Frame (UserState.Reads v) a.cpu.external c.cpu.external

def LoggedBodies : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {s : TraceStates} {k j u : Nat} {i : Slot} {dir : Bool} {a : PlatformState},
    FreshIssue s k j i dir a →
    EnvValid c6iMetalLayout e → restricted w a.cpu.external →
    a.cpu.CR3 = c6iMetalLayout.slotPml4 i →
    SlotModel.Ready w e a → SlotModel.KernelState a →
    SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    (if dir then Writev.Caller 0x123fda0 0x200cae (view a)
     else Caller 0x123fda0 0x200cae (view a)) →
    Env i 0x123fda0 (view a) → FsRun.RuntimeTables w a.cpu.external →
    HighCopy.PoolBacked a.cpu.external → SlotModel.DwordCompare.Write.Resources a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (LoggedStep s k j i dir) m u a
      (fun r c => EndAt w e sig b u a r c ∧ ReadsKept i dir a c)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {u r : Nat} {i : Slot} {dir : Bool} {J : Addr → UInt8 → Prop}

theorem keepReads (hw : valid w)
    (path : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) u a r c)
    (done : EndAt w e sig b u a r c)
    (away : ∀ v, v ≠ i ∨ dir = true → ∀ q byte, J q byte → ¬ (c6iMetalLayout.slotRange v).contains q) :
    ReadsKept i dir a c := by
  intro v needed
  have slots : Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
    refine path.fold (fun _ x => Frame (c6iMetalLayout.slotRange v).contains
      a.cpu.external x.cpu.external) (.refl _) ?_
    intro _ _ _ _ prev _ step
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame (D := (c6iMetalLayout.slotRange v).contains)
      step.replays (by
        intro q byte store slot
        have off := SlotModel.NanoTime.slot_outside hw v q slot
        exact away v needed q byte (step.journal store off.2 off.1.1) slot)
    exact prev.trans (fr.trans (device_frame_on step.edge ret step.dma
      (SlotModel.SysTransition.trap_bar step) fun _ slot nic =>
        RunSecurity.nic_outside_slot hw nic v slot))
  rintro q (slot | page | desc)
  · exact slots q slot
  · exact done.keep q ⟨Inputs.tables page.1,.inr (.inr (.inl page.1))⟩
  exact done.tables.fields q desc

omit [Kernel.Proofs.NetworkConfig] in
theorem readAway (v : Slot) (cond : v ≠ i ∨ false = true) (q : Addr) (byte : UInt8)
    (store : SlotModel.UserCopy.Bulk.slotStores true i q byte) :
    ¬ (c6iMetalLayout.slotRange v).contains q := by
  have disj := c6iMetalLayout_valid.slotsPairwiseDisjoint v i (cond.resolve_right (by decide))
  have hit := store.2
  intro slot
  unfold PhysRange.disjoint at disj
  unfold PhysRange.contains at hit slot
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem writeAway (v : Slot) (q : Addr) (byte : UInt8)
    (store : SlotModel.HighCopy.PoolLog w q byte) :
    ¬ (c6iMetalLayout.slotRange v).contains q :=
  fun slot => Nat.not_lt_of_ge (UserState.slot_high slot).1 store.2

end Kernel.Proofs.Direct.ProcessPipeVector
