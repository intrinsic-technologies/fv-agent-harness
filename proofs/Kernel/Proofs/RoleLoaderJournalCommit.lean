import Kernel.Proofs.RoleLoaderJournalPlace
import Kernel.Proofs.RoleLoaderJournalFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Registry.PC.High
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {r : Role} {x t : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem setup_stack (hw : valid w) (h : MappedRole w r x t) (safe : HighCert.Protects w J)
    (log : ∀ p v, (c6iMetalLayout.slotRange r.slot).contains p → J p v) :
    ∃ steps, Guard w D (StackJournal r.slot J) steps t (fun z =>
      VectorPlaced w r x z ∧ Frame (SlotInit.pages r.slot) t.ram z.ram) := by
  obtain ⟨n,first⟩ := name_stage (D := D) hw h safe log
  obtain ⟨k,next⟩ := vector_stage hw h.pages safe log
  exact ⟨n+k,first.bind fun _ out => next out.1 out.2⟩

theorem commit_role_kept (hw : valid w) (h : MappedRole w r x t) (safe : HighCert.Protects w J)
    (log : ∀ p v, (c6iMetalLayout.slotRange r.slot).contains p → J p v) :
    ∃ steps, Guard w D (StackJournal r.slot J) steps t (fun z =>
      RoleInstalled w r x z ∧ Frame (SlotInit.pages r.slot) t.ram z.ram) := by
  obtain ⟨n,run⟩ := setup_stack (D := D) hw h safe log
  refine ⟨n+finishCost,run.bind (k := finishCost) ?_⟩
  rintro u ⟨vector,frame⟩
  apply Guard.ofGuard
  apply (finish_role_kept vector).weaken
  exact fun _ post => ⟨post.1,frame.trans (post.2.mono fun _ => FinishKeep.pages r.slot)⟩

theorem commit_role (hw : valid w) (h : MappedRole w r x t) (safe : HighCert.Protects w J)
    (log : ∀ p v, (c6iMetalLayout.slotRange r.slot).contains p → J p v) :
    ∃ steps, Guard w D J steps t (RoleInstalled w r x) := by
  obtain ⟨steps,run⟩ := commit_role_kept (D := D) hw h safe log
  refine ⟨steps,?_⟩
  exact (run.weaken fun _ post => post.1).logMono fun _ _ hp => hp.1

end Kernel.Proofs.Direct.RoleLoader.Journal
