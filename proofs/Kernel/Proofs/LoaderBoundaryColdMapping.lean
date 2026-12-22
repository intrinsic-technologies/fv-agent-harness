import Kernel.Proofs.LoaderBoundaryColdPrepare
import Kernel.Proofs.LoaderBoundaryColdConsole
import Kernel.Proofs.ProcRecoveryColdKept
import Kernel.Proofs.ProcRecoveryColdLoad
import Kernel.Proofs.RoleLoaderJournalFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RoleLoader ProcRecovery Registry
open EntryRestore.Handoff (StringReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b model : PlatformState} {r : Role} {x y t : View}

def MappedImage (w : InitialWorld) (r : Role) (x t : View) : Prop :=
  ∃ l, RetainedElf w r x l ∧ Load.Entry l.ram 0x123ff50 ∧ Load.KeptRole w r x l t

theorem MappedImage.mapped (h : MappedImage w r x t) : MappedRole w r x t := by
  obtain ⟨_,ret,entry,kept⟩ := h
  exact (kept.entry ret entry).1

namespace ColdEvidence

theorem loadRole (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w r x y)
    (mt : Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (controlled w e sig) i b (fun _ c => Arrival w e b (MappedImage w r x) c) := by
  have proof := ProcRecovery.Cold.validateEntry (D := fun _ => False) (J := RoleWrites)
    linked.cpu.world called.1 called.2
  refine append (high he linked strings proof mt fr).plan ?_
  rintro k u l next ready ⟨ret,entry⟩ same frame
  have stack := ProcRecovery.Cold.Load.roleStackKept (D := fun _ => False) (J := RoleWrites)
    next.cpu.world ret (fun _ _ hp => ⟨r,hp⟩)
  exact (high (Q := MappedImage w r x) he next ready (stack.weaken fun _ kept => ⟨l,ret,entry,kept⟩) same frame).plan

theorem mapRole (r : Role) (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (d : RoleData w r.slot.val x.ram)
    (mt : Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.Plan e sig (controlled w e sig) i b (fun _ c => Arrival w e b (MappedImage w r x) c) := by
  refine append (low he linked strings (Direction.prepare_role r pc sp d) mt fr).plan ?_
  exact fun next ready called same frame => loadRole (r := r) (x := x) he next ready called same frame

theorem publishService (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (mapped : MappedImage w .service x t)
    (proof : PC.High.Guard w (fun _ => False) (StackJournal 0 RoleWrites) n t
      (fun y => RoleInstalled w .service x y ∧ Frame (SlotInit.pages 0) t.ram y.ram))
    (mt : Matches t (view b)) (fr : Frame (Resume.StableByte w) t.ram b.cpu.external) :
    Resume.PlanCost e sig (controlled w e sig) n i b
      (fun _ c => Arrival w e b (ServiceInstalled w x) c) := by
  have run := RoleLoader.Journal.follow_commit (k := i) (sig := sig) (Q := RoleInstalled w .service x)
    he linked proof mt fr (RoleWrites.safe linked.cpu.world)
  apply (finish strings mt run).weaken
  intro j c arrived
  apply arrived.weaken
  rintro y ⟨role,keep⟩
  obtain ⟨l,ret,entry,kept⟩ := mapped
  exact ⟨role,l,t,ret,entry,kept,keep⟩

end ColdEvidence
end Kernel.Proofs.Direct.LoaderBoundary
