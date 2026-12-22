import Kernel.Proofs.RoleLoaderMapFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def SavedImageBytes (i : Fin 16) (p : Addr) :=
  Window 0x123ff18 184 p ∨ Window ((proc i).toNat+728) 8 p

structure ImageSaved (w : InitialWorld) (r : Role) (x : View) (m : Ram) : Prop where
  entry : (memLoad m 0x123ff50 64).toNat = elfEntry (r.bytes w)
  lo : 0x100000000 ≤ (memLoad m 0x123ff58 64).toNat
  hi : (memLoad m 0x123ff58 64).toNat ≤ 0x102000000
  root : memLoad m (proc r.slot + 728) 64 = c6iMetalLayout.slotPml4 r.slot
  commit : ∃ t : View, UserCopy.Words 0x123ff18 0x2016c0 t m
  ret : memLoad m 0x123ff98 64 = 0x2081d4
  words : SpillWords x r.next m

structure MappedRole (w : InitialWorld) (r : Role) (x t : View) : Prop where
  pc : t.pc = 0x201768
  regs : StackRegs r.slot 0x123fef0 t
  data : RoleData w (r.slot.val+1) t.ram
  args : BootArgs r t.ram
  info : memLoad t.ram 0x123ff08 64 = 0x123ff50
  saved : ImageSaved w r x t.ram
  pages : StackPages r.slot 256 t.ram
  frame : Frame (AcrossRole r.slot) x.ram t.ram

variable {w : InitialWorld} {r : Role} {i : Fin 16} {x y z t : View} {m n : Ram}
  {p : Addr} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageKeep.saved (hp : SavedImageBytes i p) : ImageKeep i p := by
  rcases hp with stack | root
  · exact ImageKeep.caller i stack
  · have := proc_nat i
    unfold Window at root
    exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

theorem LoadingElf.saved (h : LoadingElf w r x y) : ImageSaved w r x y.ram := by
  obtain ⟨_,ready⟩ := h.ready
  obtain ⟨_,_,call⟩ := ready.calls
  have valid := Kernel.Proofs.KernelObjects.ElfLoader.validatedElf_entry_brk_bounds ready.caller.valid
  exact ⟨h.entry,Nat.le_of_lt valid.2.2.2.1,valid.2.2.2.2,h.root,
    ⟨_,call.words⟩,h.ret,h.words⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ImageSaved.frame (s : ImageSaved w r x m) (f : Frame (SavedImageBytes r.slot) m n) :
    ImageSaved w r x n := by
  have stack : Frame (Window 0x123ff18 184) m n := f.mono fun _ => Or.inl
  have entry := stack.load (a := 0x123ff50) (n := 64) (by simp [Inside,Window]; intros; omega)
  have last := stack.load (a := 0x123ff58) (n := 64) (by simp [Inside,Window]; intros; omega)
  have ret := stack.load (a := 0x123ff98) (n := 64) (by simp [Inside,Window]; intros; omega)
  obtain ⟨t,words⟩ := s.commit
  refine ⟨by rw [entry,s.entry],by rw [last]; exact s.lo,by rw [last]; exact s.hi,
    (f.load ?_).trans s.root,⟨t,words.frame boot_stack.saved (stack.mono ?_)⟩,
    ret.trans s.ret,s.words.frame (stack.mono ?_)⟩
  · have := proc_nat r.slot
    have pos : (proc r.slot+728).toNat = (proc r.slot).toNat + 728 := addr_sum _ 728 (by omega)
    refine ⟨by omega,by omega,?_⟩
    intro q lo hi
    right
    unfold Window
    omega
  · intro q h
    simp only [Window,BitVec.reduceToNat] at h
    unfold Window
    omega
  · intro q h; unfold Window at h ⊢; omega

theorem LoadingElf.restore (h : LoadingElf w r x y)
    (sp : z.regs[4] = 0x123ff00) (bp : z.regs[5] = y.regs[5])
    (bx : z.regs[3] = y.regs[3]) (r14 : z.regs[14] = y.regs[14]) :
    StackRegs r.slot 0x123fef0 z ∧ z.regs[14] = 0x123ff50 := by
  obtain ⟨_,ready⟩ := h.ready
  obtain ⟨_,setup,call⟩ := ready.calls
  exact ⟨⟨sp,bp.trans call.bp,bx.trans call.bx⟩,r14.trans (call.r14.trans setup.info)⟩

theorem RetainedElf.mapped (h : RetainedElf w r x y)
    (f : Frame (ProcRecovery.Load.outside r.slot 0x123fef0) y.ram z.ram)
    (d : RoleData w (r.slot.val+1) z.ram)
    (out : StackMapped r.slot 0x123fef0 0x123ff50 z t) : MappedRole w r x t := by
  have keep : Frame (ImageKeep r.slot) y.ram t.ram :=
    (f.mono fun _ => ImageKeep.load).trans out.state.boot_frame
  obtain ⟨_,ready⟩ := h.ready
  exact ⟨out.pc,out.regs,out.state.boot_data d,
    ready.args.frame (keep.mono fun _ => ImageKeep.args r.slot),out.state.saved,
    h.toLoadingElf.saved.frame (keep.mono fun _ => ImageKeep.saved),out.state.pages,
    h.mapped_frame f out.state⟩

end Kernel.Proofs.Direct.RoleLoader
