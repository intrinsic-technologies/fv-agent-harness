import Kernel.Proofs.RoleLoaderJournalFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {r : Role} {x t y z : View} {m : Ram}

theorem name_request (h : MappedRole w r x t) :
    Guard 9 t (fun y =>
      StackState w r x y.ram ∧
      StackCopy r.slot 0x103fefff0 0x210b20 (bump (r.nameSize+1)) 0x201797 y ∧
      y.regs[14] = 0x103fefff0 ∧ Frame (SlotInit.pages r.slot) t.ram y.ram) := by
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.string_call h.pc h.regs h.args).weaken ?_
  rintro y ⟨call,ptr,mem⟩
  refine ⟨by rw [mem]; exact h.state.push _,call,ptr,?_⟩
  rw [mem]
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  have := UserState.pages_area _ _ hp
  unfold BootPT.area at this
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem name_copied (a : StackState w r x y.ram) (ptr : y.regs[14] = 0x103fefff0)
    (frame : Frame (SlotInit.pages r.slot) m y.ram)
    (out : CopiedBuffer w r x 0x103fefff0 0x210b20 (bump (r.nameSize+1)) 0x201797 y z) :
    Guard 2 z (fun u => NamePlaced w r x u ∧ Frame (SlotInit.pages r.slot) m u.ram) := by
  have f := (copy_kept out.copy).mono (fun _ => StackKeep.pages r.slot)
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.string_back out.copy.pc
    out.copy.result).weaken ?_
  rintro u ⟨pc,regs,ram⟩
  refine ⟨⟨pc,⟨?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · rw [regs]; exact out.regs.sp
  · rw [regs]; exact out.regs.bp
  · rw [regs]; exact out.regs.bx
  · rw [regs,out.copy.r14,ptr]
  · rw [ram]; exact out.state
  · rw [ram]; exact ⟨y.ram,f,placed_name a out.copy⟩
  · rw [ram]; exact frame.trans f

theorem vector_request (a : NamePlaced w r x y) (frame : Frame (SlotInit.pages r.slot) m y.ram) :
    Guard 37 y (fun t =>
      StackState w r x t.ram ∧ StackCopy r.slot 0x103feffc0 0x211c20 48 0x20195e t ∧
      Frame (SlotInit.pages r.slot) m t.ram ∧ t.ram = vecRam y.ram) := by
  have call := LoaderBoundary.Direction.Checked.RoleLoader.Journal.vector_call a.pc
    ⟨a.regs,a.ptr⟩ a.state.args
  refine (guard_present call a.state.data.present).weaken ?_
  rintro t ⟨⟨out,mem⟩,pres⟩
  have edits : Frame (fun p => ¬ StackScratch p) y.ram t.ram := by
    rw [mem]
    exact vec_frame _
  have tables := frame.trans (edits.mono fun _ hp => (StackKeep.pages _ hp).1)
  exact ⟨a.state.cpu edits pres,out,tables,mem⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
