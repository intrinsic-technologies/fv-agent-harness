import Kernel.Proofs.FlowCertTransportEarlyHighBuffers
import Kernel.Proofs.FlowCertTransportEarlyHighContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Image
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RoleLoader Registry NetRun.Loader
open LoaderBoundary (RoleValidation Linked RoleWrites ColdEvidence Arrival MappedImage ServiceImage)
open EntryRestore.Handoff (StringReady)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b model : PlatformState} {i : Nat} {r : Role} {x y t start : View}

theorem commit (hw : valid w) (h : MappedRole w r x t) :
    ∃ steps, StackGuard w r steps t (fun u =>
      (RoleInstalled w r x u ∧ Frame BudgetBytes t.ram u.ram) ∧
        Frame (SlotInit.pages r.slot) t.ram u.ram) := by
  obtain ⟨n,first⟩ := copyName hw h
  obtain ⟨k,next⟩ := copyVector (r := r) hw h.pages
  refine ⟨n+(k+finishCost),first.bind (k := k+finishCost) ?_⟩
  rintro y ⟨placed,frame⟩
  refine (next placed frame).bind (k := finishCost) ?_
  rintro v ⟨vector,f⟩
  apply High.Guard.ofGuard
  apply (Local.Kernel.Proofs.Direct.RoleLoader.Journal.finish_role_kept vector).weaken
  rintro u ⟨out,edits⟩
  exact ⟨⟨out,f.1.trans (edits.mono fun _ => BudgetBytes.finish r.slot)⟩,
    f.2.trans (edits.mono fun _ => FinishKeep.pages r.slot)⟩

theorem commitCost (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (mapped : MappedImage w r x t)
    (mt : LoaderBoundary.Matches t (view b)) (fr : Frame (Resume.StableByte w) t.ram b.cpu.external) :
    ∃ n, Resume.PlanCost e sig (SafeKept (ColdEvidence.controlled w e sig)) n i b
      (fun _ c => Arrival w e b (fun z =>
        (RoleInstalled w r x z ∧ Frame BudgetBytes t.ram z.ram) ∧
        Frame (ProgramKeep r.slot) t.ram z.ram) c) := by
  obtain ⟨n,proof⟩ := commit linked.cpu.world mapped.mapped
  have run := High.followCommit (k := i) (sig := sig) (i := r.slot)
    (Q := fun z => RoleInstalled w r x z ∧ Frame BudgetBytes t.ram z.ram)
    he linked proof mt fr (RoleWrites.safe linked.cpu.world)
  exact ⟨n,Cold.finishSafe strings mt run⟩

theorem install (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (called : RoleValidation w r x y)
    (mt : LoaderBoundary.Matches y (view b)) (fr : Frame (Resume.StableByte w) y.ram b.cpu.external) :
    Resume.Plan e sig (SafeKept (ColdEvidence.controlled w e sig)) i b
      (fun _ c => Arrival w e b (Installed w r x) c) := by
  refine Cold.appendSafe (load he linked strings called mt fr) ?_
  rintro k u t next ready ⟨mapped,pre⟩ same frame
  obtain ⟨n,run⟩ := commitCost (i := k) (sig := sig) he next ready mapped same frame
  apply run.plan.weaken
  intro j c arrived
  apply arrived.weaken
  rintro z ⟨⟨role,f⟩,program⟩
  exact ⟨role,pre.trans f,t,mapped,program⟩

theorem beginRole (r : Role) (he : EnvValid c6iMetalLayout e) (linked : Linked w e b)
    (strings : StringReady b) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (d : RoleData w r.slot.val x.ram)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.Plan e sig (SafeKept (ColdEvidence.controlled w e sig)) i b
      (fun _ c => Arrival w e b (Installed w r x) c) := by
  have proof := Cold.prepare_role r pc sp d
  refine Cold.appendSafe (Cold.lowSafe he linked strings proof mt fr).plan ?_
  exact fun next ready called same frame =>
    install (r := r) (x := x) he next ready called same frame

end Kernel.Proofs.Direct.NetRun.Early.Image
