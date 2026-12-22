import Kernel.Proofs.RoleLoaderStack
import Kernel.Proofs.UserMapRunSwitch

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {i : Fin 16} {s ret : Addr} {x y z u : View}

theorem no_slot (i : Fin 16) : ¬ (0xffffffff#32 == (bump i.val).setWidth 32) = true :=
  (by decide +kernel : ∀ j : Fin 16, ¬ (0xffffffff#32 == (bump j.val).setWidth 32) = true) i

theorem UnmapCall.current (h : UnmapCall s x y) (stack : CommitStack s) (i : Fin 16) :
    UserMap.current y.ram i = UserMap.current x.ram i := by
  have lo := stack.lo
  have safe : Inside (fun p => ¬ Window s.toNat 96 p) 0x20d1f0 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro p a b
    simp only [BitVec.reduceToNat] at a b
    unfold Window
    omega
  unfold UserMap.current
  rw [(h.frame stack).load (n := 32) safe]

theorem UnmapCall.caller (h : UnmapCall s x y) (stack : CommitStack s)
    (arg : x.regs[7] = proc i) (layout : UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i)
    (root : UserMap.current x.ram i →
      memLoad x.ram (UserMap.cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    UserMap.UnmapCaller i s 0x2016ef y := by
  have hi := stack.hi
  have lo := stack.lo
  have f := h.frame stack
  refine ⟨h.entry stack arg layout,?_,by decide,?_,?_⟩
  · apply UserMap.head_of_tree
    refine tree.frame (f.mono ?_)
    intro p hp
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hp
    unfold Window
    omega
  · rw [h.mem,word64_at]
    rfl
  · intro active
    rw [h.current stack i] at active
    refine (f.load ?_).trans (root active)
    have := UserMap.cr3_nat i
    refine ⟨by omega,by omega,?_⟩
    intro p a b
    unfold Window
    omega

def OutsideUnmap (i : Fin 16) (s p : Addr) : Prop :=
  ¬ Window s.toNat 96 p ∧ ¬ UserMap.leaves i p ∧ ¬ Window (UserMap.countAddr i).toNat 8 p

structure ElfCall (i : Fin 16) (s ret : Addr) (x u : View) : Prop where
  pc : u.pc = 0x2062b0
  rsp : u.regs[4] = s+8
  bp : u.regs[5] = s+80
  procArg : u.regs[7] = proc i
  source : u.regs[6] = x.regs[6]
  info : u.regs[2] = x.regs[2]
  bx : u.regs[3] = proc i
  r14 : u.regs[14] = x.regs[2]
  r15 : u.regs[15] = x.regs[6]
  fetch : memLoad u.ram (s+8) 64 = 0x2016fd
  words : UserCopy.Words (s+40) ret x u.ram
  installed : SlotInit.Installed i u.ram
  count : WordAt u.ram (UserMap.countAddr i) 0
  frame : Frame (OutsideUnmap i s) x.ram u.ram

theorem LoadCall.frame (h : LoadCall s z u) (stack : CommitStack s) :
    Frame (fun p => ¬ Window s.toNat 16 p) z.ram u.ram := by
  have hi := stack.hi
  have pos : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  rw [h.mem]
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp low high
  unfold Window at hp
  omega

theorem elf_call (stack : CommitStack s) (arg : x.regs[7] = proc i)
    (fetch : memLoad x.ram (s+88) 64 = ret)
    (call : UnmapCall s x y) (done : UserMap.Unmapped i s 0x2016ef y z)
    (load : LoadCall s z u) : ElfCall i s ret x u := by
  have hi := stack.hi
  have lo := stack.lo
  have cnt := UserMap.count_nat i
  have f := load.frame stack
  have bx := (done.regs 3 (by decide) (by decide)).trans (call.bx.trans arg)
  have bp := (done.regs 5 (by decide) (by decide)).trans call.bp
  have info := (done.regs 14 (by decide) (by decide)).trans call.info
  have src := (done.regs 15 (by decide) (by decide)).trans call.source
  refine ⟨load.pc,load.rsp,(load.regs 5 (by decide) (by decide)).trans bp,
    load.procArg.trans bx,load.source.trans src,load.info.trans info,
    (load.regs 3 (by decide) (by decide)).trans bx,
    (load.regs 14 (by decide) (by decide)).trans info,
    (load.regs 15 (by decide) (by decide)).trans src,?_,?_,?_,?_,?_⟩
  · rw [load.mem,word64_at]
    rfl
  · have leaf := (SlotInit.bounds i 3 (by decide)).1
    have pos : (s+40).toNat = s.toNat + 40 := addr_sum _ 40 (by omega)
    refine (call.words stack fetch).frame stack.saved ((done.frame.mono ?_).trans (f.mono ?_))
    · intro p hp
      unfold Window at hp
      unfold UserMap.outsideReset UserMap.leaves Window
      omega
    · intro p hp
      unfold Window at hp ⊢
      omega
  · refine done.installed.frame (f.mono ?_)
    intro p hp
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at hp
    unfold Window
    omega
  · have pos : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
    rw [load.mem]
    exact done.count.past _ _ (by unfold Separate; omega)
  · refine ((call.frame stack).mono (fun _ hp => hp.1)).trans
      ((done.frame.mono ?_).trans (f.mono ?_))
    · intro p hp
      refine ⟨?_,hp.2⟩
      have out := hp.1
      unfold Window at out ⊢
      omega
    · intro p hp
      have out := hp.1
      unfold Window at out ⊢
      omega

theorem boot_unmap (pc : x.pc = 0x2016d0) (sp : x.regs[4] = s+88)
    (stack : CommitStack s) (fetch : memLoad x.ram (s+88) 64 = ret)
    (arg : x.regs[7] = proc i) (layout : UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (cur : memLoad x.ram 0x20d1f0 32 = 0xffffffff) :
    Cert 131112 x (ElfCall i s ret x) := by
  have idle : ¬ UserMap.current x.ram i = true := by
    unfold UserMap.current
    rw [cur]
    exact no_slot i
  refine (commit_entry pc sp stack).bind (m := 131100) fun y call => ?_
  have other : ¬ UserMap.current y.ram i = true := by rw [call.current stack i]; exact idle
  have caller := call.caller stack arg layout tree (fun h => (idle h).elim)
  have reset := UserMap.user_unmap_all caller
  rw [ite_eq_right other] at reset
  refine reset.bind (m := 4) fun z done => ?_
  have next := done.pc.trans (ite_eq_right other)
  have rsp := done.sp.trans (ite_eq_right other)
  exact (load_setup next rsp stack).weaken fun _ load => elf_call stack arg fetch call done load

theorem boot_elf (pc : x.pc = 0x2016d0) (sp : x.regs[4] = 0x123ff48)
    (fetch : memLoad x.ram 0x123ff48 64 = 0x2016c0)
    (arg : x.regs[7] = proc i) (layout : UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (cur : memLoad x.ram 0x20d1f0 32 = 0xffffffff) :
    Cert 131112 x (ElfCall i 0x123fef0 0x2016c0 x) :=
  boot_unmap pc sp boot_stack fetch arg layout tree cur

end Kernel.Proofs.Direct.RoleLoader
