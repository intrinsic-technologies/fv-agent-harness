import Kernel.Proofs.RunGuardClockFrames
import Kernel.Proofs.LoaderBoundaryRoleWrites
import Kernel.Proofs.RoleLoaderJournalFinish
import Kernel.Proofs.RoleLoaderJournalPlace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Calibration
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open RoleLoader Registry.PC.High
open LoaderBoundary (RoleWrites)
open ColdGuard (SessionByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {r : Role} {x t y z : View} {m : Ram}

abbrev Keep (r : Role) (m n : Ram) :=
  Frame SessionByte m n ∧ Frame (SlotInit.pages r.slot) m n

theorem nameCall (h : MappedRole w r x t) :
    LoaderBoundary.Direction.Guard 9 t (fun y =>
      StackState w r x y.ram ∧
      StackCopy r.slot 0x103fefff0 0x210b20 (bump (r.nameSize+1)) 0x201797 y ∧
      y.regs[14] = 0x103fefff0 ∧ Keep r t.ram y.ram) := by
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.string_call h.pc h.regs h.args).weaken ?_
  rintro y ⟨call,ptr,mem⟩
  refine ⟨by rw [mem]; exact h.state.push _,call,ptr,?_⟩
  have edits : Frame (StackKeep r.slot) t.ram y.ram := by
    rw [mem]
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
    intro p hp lo hi
    exact hp.1 (.inl (by
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window
      omega))
  exact ⟨edits.mono fun _ => stackBytes r.slot,edits.mono fun _ => StackKeep.pages r.slot⟩

theorem nameReturn (a : StackState w r x y.ram) (ptr : y.regs[14] = 0x103fefff0)
    (frame : Keep r m y.ram)
    (out : CopiedBuffer w r x 0x103fefff0 0x210b20 (bump (r.nameSize+1)) 0x201797 y z) :
    LoaderBoundary.Direction.Guard 2 z (fun u => NamePlaced w r x u ∧ Keep r m u.ram) := by
  have tables := (copy_kept out.copy).mono (fun _ => StackKeep.pages r.slot)
  have bytes := (copy_kept out.copy).mono (fun _ => stackBytes r.slot)
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.string_back out.copy.pc
    out.copy.result).weaken ?_
  rintro u ⟨pc,regs,ram⟩
  refine ⟨⟨pc,⟨?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · rw [regs]; exact out.regs.sp
  · rw [regs]; exact out.regs.bp
  · rw [regs]; exact out.regs.bx
  · rw [regs,out.copy.r14,ptr]
  · rw [ram]; exact out.state
  · rw [ram]; exact ⟨y.ram,tables,placed_name a out.copy⟩
  · rw [ram]; exact ⟨frame.1.trans bytes,frame.2.trans tables⟩

abbrev StackGuard (w : InitialWorld) (r : Role) :=
  Guard w (fun _ => False) (StackJournal r.slot RoleWrites)

theorem copyName (hw : valid w) (h : MappedRole w r x t) :
    ∃ steps, StackGuard w r steps t (fun z => NamePlaced w r x z ∧ Keep r t.ram z.ram) := by
  have fit : OnStack 0x103fefff0 (bump (r.nameSize+1)) := by unfold OnStack; cases r <;> decide
  have src : ArgBuffer 0x210b20 (bump (r.nameSize+1)) := by unfold ArgBuffer; cases r <;> decide
  obtain ⟨n,run⟩ := Journal.place_buffer (ret := 0x201797) hw h.pages fit src (by decide)
    (RoleWrites.safe hw) (fun _ _ hp => ⟨r,hp⟩)
  refine ⟨9+(n+2),?_⟩
  refine (Guard.ofGuard (nameCall h)).bind (k := n+2) ?_
  rintro y ⟨a,call,ptr,frame⟩
  exact (run a call frame.2).bind fun _ out => Guard.ofGuard (nameReturn a ptr frame out)

theorem copyVector (hw : valid w) (pages : StackPages r.slot 256 m) :
    ∃ steps, ∀ {x y : View}, NamePlaced w r x y → Keep r m y.ram →
      StackGuard w r steps y (fun z => VectorPlaced w r x z ∧ Keep r m z.ram) := by
  have fit : OnStack 0x103feffc0 48 := by unfold OnStack; decide
  have src : ArgBuffer 0x211c20 48 := by unfold ArgBuffer; decide
  obtain ⟨n,run⟩ := Journal.place_buffer (ret := 0x20195e) hw pages fit src (by decide)
    (RoleWrites.safe hw) (fun _ _ hp => ⟨r,hp⟩)
  refine ⟨37+n,?_⟩
  intro x y a frame
  refine (Guard.ofGuard (Journal.vector_request a frame.2)).bind (k := n) ?_
  rintro t ⟨state,call,tables,mem⟩
  have kept : Frame SessionByte y.ram t.ram := by
    rw [mem]
    exact (vec_frame _).mono fun _ hp => (stackBytes r.slot hp).1
  apply (run state call tables).weaken
  intro z out
  have last := copy_kept out.copy
  exact ⟨vector_placed out mem,(frame.1.trans kept).trans
    (last.mono fun _ => stackBytes r.slot),tables.trans (last.mono fun _ => StackKeep.pages r.slot)⟩

theorem commit (hw : valid w) (h : MappedRole w r x t) :
    ∃ steps, StackGuard w r steps t (fun u =>
      (RoleInstalled w r x u ∧ Frame SessionByte t.ram u.ram) ∧
        Frame (SlotInit.pages r.slot) t.ram u.ram) := by
  obtain ⟨n,first⟩ := copyName hw h
  obtain ⟨k,next⟩ := copyVector (r := r) hw h.pages
  refine ⟨n+(k+finishCost),first.bind (k := k+finishCost) ?_⟩
  rintro y ⟨placed,frame⟩
  refine (next placed frame).bind (k := finishCost) ?_
  rintro v ⟨vector,f⟩
  apply Guard.ofGuard
  apply (Journal.finish_role_kept vector).weaken
  rintro u ⟨out,edits⟩
  exact ⟨⟨out,f.1.trans (edits.mono fun _ => finishBytes r.slot)⟩,
    f.2.trans (edits.mono fun _ => FinishKeep.pages r.slot)⟩

end Kernel.Proofs.Direct.NetRun.Calibration
