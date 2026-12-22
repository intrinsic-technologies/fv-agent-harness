import Kernel.Proofs.UserFaultSurvivorSegs
import Kernel.Proofs.UserFaultCheckedFx
import Kernel.Proofs.SlotModelTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (StartDetail StartCheck)
open Kernel.Proofs.Direct.SlotModel.Schedule (LoadSite)
open Registry.PC.Journal (kept kept_input)
open Kernel.Proofs.Direct.UserRun (TableFrame UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {a b c : PlatformState} {o : StepObs} {v : Fin 16}

theorem InstallTick.tables (h : InstallTick w e sig j a c o) : TableFrame a c := by
  rcases h.1.1 with ⟨d,_⟩ | ⟨step,_⟩
  · exact d.launch.tables
  · exact step.descriptors

theorem InstallTick.slot (hw : valid w) (h : InstallTick w e sig j a c o) (u : Fin 16) :
    Frame (c6iMetalLayout.slotRange u).contains a.cpu.external c.cpu.external := by
  rcases h.1.1 with ⟨d,_⟩ | ⟨step,_⟩
  · exact d.toStartCheck.outside.mono fun p hp => NanoTime.slot_outside hw u p hp
  · exact step.slot hw u

theorem InstallTick.tablesSpan (path : Span e sig (InstallTick w e sig) k a j c) : TableFrame a c :=
  path.fold (fun _ s => TableFrame a s) (Frame.refl _) fun _ _ _ _ prev _ h => prev.trans h.tables

theorem InstallTick.memory (path : Span e sig (InstallTick w e sig) k a j c)
    (ha : Ready w e a) (hc : Ready w e c) (keep : Kept a c)
    (old : UserMemory a.cpu.external) (back : UserRun.TrapBacked c.cpu.external) :
    UserMemory c.cpu.external := by
  refine ⟨old.holes.slot keep.tables,old.installed.frame (InstallTick.tablesSpan path).fields,
    back,hc.backed,fun u => ?_⟩
  exact path.fold (fun _ s => UserRun.SlotBacked s.cpu.external u) (old.slots u)
    fun _ _ _ _ prev _ step => prev.frame (InstallTick.slot ha.world step u)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
