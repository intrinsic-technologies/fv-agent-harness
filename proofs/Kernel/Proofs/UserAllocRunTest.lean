import Kernel.Proofs.UserAllocRunLeafSteps
import Kernel.Proofs.UserAllocRunCursor
import Kernel.Proofs.FsRecoverySlotForms

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Guarantees SlotMap UserImage
open Kernel.Proofs.Direct.FsRecovery.Form16 (test8 test8_local)
open Kernel.Proofs.Direct.UserAlloc (store4K store2M)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem ip2055d3 : Site 0x2055d3 (test8 [0x43] (.sib 10 (some 11) 0 .none) 1) :=
  ⟨FsRecovery.Form16.test8X_ok _ _ _ (by unfold RexPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl, test8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip2055d8 : Site 0x2055d8 (Form.jcc 4 0xb6) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip207b56 : Site 0x207b56 (test8 [0x42] (.sib 2 (some 10) 0 .none) 1) :=
  ⟨FsRecovery.Form16.test8X_ok _ _ _ (by unfold RexPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl, test8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207b5b : Site 0x207b5b (Form.jcc 4 0xe3) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

def emptyAt (m : Ram) (s : Fin 16) (p i : Nat) : Bool :=
  memLoad m (flat s p i) 8 &&& 1#8 == 0#8

def visitCost (m : Ram) (s : Fin 16) (p i : Nat) : Nat :=
  if emptyAt m s p i then 2 else 6

def visitRam (m : Ram) (s : Fin 16) (p i : Nat) (f : Addr → Addr) : Ram :=
  if emptyAt m s p i then m else changeLeaf s (p+i/512) (col i) 0 f m

structure Visited (s : Fin 16) (p i : Nat) (f : Addr → Addr) (pc : Addr) (x y : View) : Prop where
  pc_eq : y.pc = pc
  regs : KeepsRegs [9] x.regs y.regs
  mem : y.ram = visitRam x.ram s p i f
  frame : Frame (outside s) x.ram y.ram
  image : UserState.Image x.ram → UserState.Image y.ram

variable {s : Fin 16} {i p : Nat} {x y z : View} {pc : Addr} {f : Addr → Addr}

theorem empty_visit (h : emptyAt x.ram s p i = true) (atPC : y.pc = pc)
    (regs : y.regs = x.regs) (mem : y.ram = x.ram) : Visited s p i f pc x y := by
  refine ⟨atPC,?_,?_,?_,?_⟩
  · rw [regs]; exact KeepsRegs.refl _ _
  · rw [visitRam,ite_eq_left h,mem]
  · rw [mem]; exact Frame.refl _
  · rw [mem]; exact id

theorem clear_visit (h : ¬ emptyAt x.ram s p i = true) (regs : y.regs = x.regs)
    (mem : y.ram = x.ram)
    (post : WritePost s (p+i/512) (col i) 0 f 9 pc y z) : Visited s p i f pc x z := by
  refine ⟨post.pc_eq,?_,?_,?_,?_⟩
  · rw [← regs]; exact post.regs
  · rw [visitRam,ite_eq_right h,← mem]; exact post.update.exact_mem
  · rw [← mem]; exact post.update.frame
  · rw [← mem]; exact post.update.image

theorem byte_input (s : Fin 16) (hp : p = 3 ∨ p = 35) (hi : i < 16384) :
    Inside Inputs (flat s p i) 1 := by
  have safe := flat_valid s hp hi
  exact ⟨by have := safe.1; omega,safe.2.1,fun q a b => .inl (safe.2.2 q a (by omega))⟩

theorem test4K (hi : i < 16384) (ip : x.pc = 0x2055d3) (base : x.regs[10] = table s 3)
    (idx : x.regs[11] = BitVec.ofNat 64 (8*i)) :
    Cert 2 x (fun y => y.pc = (if emptyAt x.ram s 3 i then 0x205590 else 0x2055da) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc ip
  slot_step ip2055d3 with [test8,base,idx]
  · exact byte_input s (.inl rfl) hi
  refine Cert.jcc ip2055d8 0x205590 0x2055da (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  exact .done ⟨rfl,rfl,rfl⟩

theorem test2M (hi : i < 16384) (ip : x.pc = 0x207b56) (base : x.regs[2] = table s 35)
    (idx : x.regs[10] = BitVec.ofNat 64 (8*i)) :
    Cert 2 x (fun y => y.pc = (if emptyAt x.ram s 35 i then 0x207b40 else 0x207b5d) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc ip
  slot_step ip207b56 with [test8,base,idx]
  · exact byte_input s (.inr rfl) hi
  refine Cert.jcc ip207b5b 0x207b40 0x207b5d (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  exact .done ⟨rfl,rfl,rfl⟩

theorem visit4K (hi : i < 16384) (ip : x.pc = 0x2055d3)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (base : x.regs[10] = table s 3) (offset : x.regs[9] = bump (i*4096))
    (idx : x.regs[11] = BitVec.ofNat 64 (8*i)) :
    Cert (visitCost x.ram s 3 i) x (Visited s 3 i remove4K 0x205590 x) := by
  have test := test4K hi ip base idx
  unfold visitCost
  by_cases miss : emptyAt x.ram s 3 i = true
  · rw [ite_eq_left miss] at test ⊢
    exact test.weaken fun _ h => empty_visit miss h.1 h.2.1 h.2.2
  rw [ite_eq_right miss] at test ⊢
  refine test.bind (m := 4) ?_
  rintro y ⟨atPC,regs,mem⟩
  have proc := show y.regs[7] = Transport.proc KernelLinkMap.pinned s by rw [regs,arg]
  refine (clear4K atPC proc (d := i/512) (j := col i) (by omega) ?_).weaken
    (fun _ post => clear_visit miss regs mem post)
  rw [regs,base,offset]
  exact store4K s hi

theorem visit2M (hi : i < 16384) (ip : x.pc = 0x207b56)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (base : x.regs[2] = table s 35) (offset : x.regs[9] = bump (i*0x200000))
    (idx : x.regs[10] = BitVec.ofNat 64 (8*i)) :
    Cert (visitCost x.ram s 35 i) x (Visited s 35 i remove2M 0x207b40 x) := by
  have test := test2M hi ip base idx
  unfold visitCost
  by_cases miss : emptyAt x.ram s 35 i = true
  · rw [ite_eq_left miss] at test ⊢
    exact test.weaken fun _ h => empty_visit miss h.1 h.2.1 h.2.2
  rw [ite_eq_right miss] at test ⊢
  refine test.bind (m := 4) ?_
  rintro y ⟨atPC,regs,mem⟩
  have proc := show y.regs[7] = Transport.proc KernelLinkMap.pinned s by rw [regs,arg]
  refine (clear2M atPC proc (d := i/512) (j := col i) (by omega) ?_).weaken
    (fun _ post => clear_visit miss regs mem post)
  rw [regs,base,offset]
  exact store2M s hi

end Kernel.Proofs.Direct.SlotModel.UserAlloc
