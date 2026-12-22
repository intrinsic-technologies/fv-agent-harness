import Kernel.Proofs.UserFaultCleanupState
import Kernel.Proofs.UserFaultCleanupEvent
import Kernel.Proofs.UserFaultUnmapSelect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ownsFp)
open Kernel.Proofs.Direct.UserMap (countAddr count_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {s i : Fin 16} {a : Addr} {x y : View}

def afterOwner (m : Ram) (i : Fin 16) : BitVec 32 :=
  if ownsFp m i then 0xffffffff else memLoad m 0x20d1f8 32

structure Tested (w : InitialWorld) (e : PlatformEnv) (s i : Fin 16) (a : Addr)
    (b c : PlatformState) : Prop where
  selected : Trap.Selected w e s c
  effect : ExitEffect i a b c
  tables : Frame BootPT.area b.cpu.external c.cpu.external
  pc : c.cpu.RIP = if Direct.UserMap.current b.cpu.external i then 0x200fe1 else 0x200ff7
  sp : c.cpu.GPR[4] = a
  fp : memLoad c.cpu.external 0x20d1f8 32 = afterOwner b.cpu.external i
  slot : memLoad c.cpu.external 0x20d1f0 32 = memLoad b.cpu.external 0x20d1f0 32
  count : memLoad c.cpu.external (countAddr i) 64 = memLoad b.cpu.external (countAddr i) 64

omit [Kernel.Proofs.NetworkConfig] in
theorem ExitTested.count (h : ExitTested i x y) (mt : Matches y (view c)) :
    memLoad c.cpu.external (countAddr i) 64 = memLoad x.ram (countAddr i) 64 := by
  have rd : Inside Direct.Inputs (countAddr i) 8 :=
    (Direct.UserMap.count_workspace i).mono fun _ hp => .inl hp
  refine (mt.mem.load rd).trans ?_
  rw [h.ram]
  unfold dropOwner
  split
  · apply read_past
    have := count_nat i
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rfl

theorem testPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fc5) (sp : b.cpu.GPR[4] = a) (idx : b.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (CleanupStep w e sig) (ownerCost b.cpu.external i + 2) k b
      (fun _ c => Tested w e s i a b c) := by
  have cert := exit_test (x := view b) (i := i) pc idx
  have plan := sel.followSlot (k := k) (sig := sig) he cert (.refl _) fun _ h => h.tables
  apply (plan.map (Q := CleanupStep w e sig) fun _ _ _ _ _ h => CleanupStep.trap h).weaken
  rintro _ c ⟨sc,_,data,cache,y,h,mt⟩
  obtain ⟨ip,eq,fr,cur,fp⟩ := h.actual mt a
  have regs : c.cpu.GPR = b.cpu.GPR := eq
  refine ⟨sc,⟨?_,data,cache,fr⟩,?_,ip,by rw [regs,sp],fp,cur,h.count mt⟩
  · rw [regs]
    exact .refl _ _
  · exact h.tables.trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
