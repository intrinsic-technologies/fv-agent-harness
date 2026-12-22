import Kernel.Proofs.FlowCertTransportEarlyHighBuffer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Image
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open RoleLoader NetRun.Loader
open LoaderBoundary (RoleWrites)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {r : Role} {x t y z : View} {m : Ram}

early_guard_full Kernel.Proofs.Direct.NetRun.Loader.nameCall
early_guard_full Kernel.Proofs.Direct.NetRun.Loader.nameReturn
early_guard_full Kernel.Proofs.Direct.RoleLoader.Journal.vector_request

abbrev StackGuard (w : InitialWorld) (r : Role) :=
  High.Guard w (fun _ => False) (StackJournal r.slot RoleWrites)

theorem copyName (hw : valid w) (h : MappedRole w r x t) :
    ∃ steps, StackGuard w r steps t (fun z => NamePlaced w r x z ∧ Keep r t.ram z.ram) := by
  have fit : OnStack 0x103fefff0 (bump (r.nameSize+1)) := by unfold OnStack; cases r <;> decide
  have src : ArgBuffer 0x210b20 (bump (r.nameSize+1)) := by unfold ArgBuffer; cases r <;> decide
  obtain ⟨n,run⟩ := Local.Kernel.Proofs.Direct.RoleLoader.Journal.place_buffer (ret := 0x201797) hw h.pages fit src (by decide)
    (RoleWrites.safe hw) (fun _ _ hp => ⟨r,hp⟩)
  refine ⟨9+(n+2),?_⟩
  refine (High.Guard.ofGuard (Local.Kernel.Proofs.Direct.NetRun.Loader.nameCall h)).bind (k := n+2) ?_
  rintro y ⟨a,call,ptr,frame⟩
  exact (run a call frame.2).bind fun _ out => High.Guard.ofGuard (Local.Kernel.Proofs.Direct.NetRun.Loader.nameReturn a ptr frame out)

theorem copyVector (hw : valid w) (pages : StackPages r.slot 256 m) :
    ∃ steps, ∀ {x y : View}, NamePlaced w r x y → Keep r m y.ram →
      StackGuard w r steps y (fun z => VectorPlaced w r x z ∧ Keep r m z.ram) := by
  have fit : OnStack 0x103feffc0 48 := by unfold OnStack; decide
  have src : ArgBuffer 0x211c20 48 := by unfold ArgBuffer; decide
  obtain ⟨n,run⟩ := Local.Kernel.Proofs.Direct.RoleLoader.Journal.place_buffer (ret := 0x20195e) hw pages fit src (by decide)
    (RoleWrites.safe hw) (fun _ _ hp => ⟨r,hp⟩)
  refine ⟨37+n,?_⟩
  intro x y a frame
  refine (High.Guard.ofGuard (Local.Kernel.Proofs.Direct.RoleLoader.Journal.vector_request a frame.2)).bind (k := n) ?_
  rintro t ⟨state,call,tables,mem⟩
  have kept : Frame BudgetBytes y.ram t.ram := by
    rw [mem]
    exact (vec_frame _).mono fun _ hp => (BudgetBytes.stack r.slot hp).1
  apply (run state call tables).weaken
  intro z out
  have last := copy_kept out.copy
  exact ⟨vector_placed out mem,(frame.1.trans kept).trans
    (last.mono fun _ => BudgetBytes.stack r.slot),tables.trans (last.mono fun _ => StackKeep.pages r.slot)⟩

end Kernel.Proofs.Direct.NetRun.Early.Image
