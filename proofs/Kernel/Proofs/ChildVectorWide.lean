import Kernel.Proofs.ChildVectorDone
import Kernel.Proofs.ChildKeepWide
import Kernel.Proofs.ChildDataWide
import Kernel.Proofs.ChildDataStore
import Kernel.Proofs.ChildRowWrite
import Kernel.Proofs.ProcessPipeVectorPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open SlotModel.VectorIO
open SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

abbrev WideCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (u : Nat) (a : PlatformState) : Check := fun t b c o =>
  (SegCheck w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w) u a t b c o ∧
    ChildRow.LocalRowEdge w e sig u a t b c o) ∧
  Frame ChildKeep.Headers b.cpu.external c.cpu.external

def Recording.wide : Recording where
  region := ChildKeep.Wide.ParkKeep
  low := fun h => h.bounds.2
  stack := fun h => h.kstack
  extra := fun w e sig i u a t b c o =>
    SegCheck w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w) u a t b c o ∧
    Frame ChildKeep.Headers b.cpu.external c.cpu.external
  passive := by
    intro w e sig i u a t b c o hw hit
    have fr := ChildKeep.Wide.ParkKeep.trap hit.1.1.1 hw hit.1.2.1.1
    obtain ⟨⟨avoid,mx⟩,reads⟩ := hit.1.2
    refine ⟨ChildKeep.Wide.ParkKeep.frame fr,SlotModel.SysTransition.CodeCheck.readRowsR hw .parked ?_,
      ChildKeep.Wide.ParkKeep.headers fr⟩
    exact ⟨⟨hit.1.1,⟨fun p v mem hp => avoid p v mem (.inl hp),mx⟩,reads⟩,hit.2⟩
  prior := fun pre hit => ⟨SegCheck.prior (pre.map fun _ _ _ _ _ h => h.1) hit.1,hit.2⟩

def WideCombined : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {sp ret : Addr} {u : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Writev.Caller sp ret (view a) → Env i sp (view a) →
    0x1220070 ≤ sp.toNat → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → Write.Resources a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (fun t b c o => WideCheck w e sig i u a t b c o ∧
        ∀ j z, Original i z a → WriteSource i j z u a t b c o)
      n u a (Writev.Child.Complete w e i sp ret a)

theorem wide : WideCombined := by
  have lift : Writev.Child.Scalar Recording.wide := by
    intro w e sig a i sp ret j he hw src ready seg kc
    obtain ⟨n,pos,plan⟩ := ChildData.Wide.handlerRows (@ChildRow.LocalRowEdge.write _)
      (sig := sig) (j := j) he hw src ready seg kc
    exact ⟨n,pos,plan.map fun _ _ _ _ _ h => ⟨⟨h.2,h.1.1.2⟩,h.1.1.1,h.1.2⟩⟩
  intro w e sig i sp ret u a he h env deep ready seg fs io kc
  obtain ⟨n,pos,plan⟩ := Writev.Child.recorded Recording.wide lift (@ChildData.storeData)
    (sig := sig) (u := u) he h env deep ready seg fs io kc
  exact ⟨n,pos,plan.map fun _ _ _ _ _ hit => ⟨⟨⟨hit.2.1,hit.1.1⟩,hit.2.2⟩,hit.1.2⟩⟩

theorem widePark {w e sig b u ret idle first n flag d x j a}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x j a)
    (number : SlotModel.SysTransition.procWord (SlotModel.Schedule.roundSlot first n)
      x.cpu.external 14 = 3) :
    let i := SlotModel.Schedule.roundSlot first n
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (fun t y c o => WideCheck w e sig i j a t y c o ∧
        ∀ k z, Original i z a → WriteSource i k z j a t y c o) m j a
      (fun l c => RunGuardCold.ParkReturn w e sig b u ret idle flag 3 j a m l c ∧
        Writev.Child.Complete w e i (SlotModel.Schedule.retrySp idle - 376) 0x20858a a l c) := by
  obtain ⟨ready,arg,env,deep,fs,io⟩ := Writev.ParkHandler.writevEntry h number
  obtain ⟨m,pos,plan⟩ := wide (sig := sig) (u := j) h.facts.boot.2.1 arg env deep
    ready h.facts.segments fs io (SlotModel.SysTransition.parkCode h.facts)
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l c ⟨path,elapsed,res,kc,quiet⟩
  have base := path.map (Q := SegCheck w e sig (SlotModel.Schedule.roundSlot first n ≠ 0)
    (SlotModel.HighCopy.PoolLog w) j a) fun _ _ _ _ _ hit => hit.1.1.1
  exact ⟨Attributed.writeReturn h ready.world base elapsed res kc,res,kc,quiet⟩

end Kernel.Proofs.Direct.ChildVector
