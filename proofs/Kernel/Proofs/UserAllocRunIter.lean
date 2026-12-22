import Kernel.Proofs.UserAllocRunIterSites
import Kernel.Proofs.UserAllocRunTest
import Kernel.Proofs.UserMapRunLayout

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees SlotMap
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor2M cursor_small off4K off2M byte4K byte2M)
open Kernel.Proofs.Direct.UserMap (LayoutWords count_nat leaves)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {s : Fin 16} {i : Nat} {x y : View} {m n : Ram}

structure Indexed (x : View) (pc : Addr) (ds : List Nat) (b t : Nat)
    (base off idx : Addr) (y : View) : Prop where
  rip : y.pc = pc
  regs : KeepsRegs ds x.regs y.regs
  ram : y.ram = x.ram
  ptr : ∀ hb : b < 32, y.regs[b] = base
  pos : y.regs[9] = off
  index : ∀ ht : t < 32, y.regs[t] = idx

theorem index2M (hi : i < 16384) (ip : x.pc = 0x207b4b) (va : x.regs[0] = cursor2M i)
    (sub : x.regs[8] = 0xfffffffe00000000) (base : x.regs[2] = table s 35) :
    Cert 3 x (Indexed x 0x207b56 [9,10] 2 10 (table s 35)
      (bump (i*0x200000)) (BitVec.ofNat 64 (8*i))) := by
  apply Cert.atPc ip
  slot_step ip207b4b with [va,sub,off2M]
  slot_step ip207b4f with [va]
  slot_step ip207b52 with [byte2M hi]
  apply Cert.done
  refine ⟨rfl,?_,rfl,?_,?_,?_⟩
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · intro _; simpa using base
  · simp
  · intro _; simp

theorem index4K (hi : i < 16384) (ip : x.pc = 0x20559b) (va : x.regs[0] = cursor4K i)
    (sub : x.regs[6] = 0xffffffff00000000) (slot : x.regs[2] = bump s.val)
    (words : LayoutWords x.ram) :
    Cert 14 x (Indexed x 0x2055d3 [3,9,10,11] 10 11 (table s 3)
      (bump (i*4096)) (BitVec.ofNat 64 (8*i))) := by
  have root : memLoad x.ram (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      c6iMetalLayout.slotPml4 s := (words.slot s).read
  have low := SlotInit.high s (p := 3) (by decide)
  simp [table] at low
  apply Cert.atPc ip
  slot_step ip20559b with [va]
  slot_step ip20559e with [cursor_small hi]
  slot_step ip2055a2 with [va]
  refine Cert.jcc ip2055a6 0x205590 0x2055a8 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  have keep : condHolds 5#4 (cmpSpec 0x40#64 0x40#64) = false := by
    decide
  simp only [keep, Bool.false_eq_true, ↓reduceIte]
  slot_step ip2055a8 with [va,sub,off4K]
  slot_step ip2055ac with [slot,SlotInit.slot_add,root]
  · exact SlotInit.slot_input s
  slot_step ip2055b4 with [root]
  slot_step ip2055bb with [root]
  slot_step ip2055be with [low]
  slot_step ip2055c2 with [low]
  slot_step ip2055c5 with [low]
  slot_step ip2055c8 with [SlotInit.test_z]
  slot_step ip2055cc with [low]
  slot_step ip2055cf with [byte4K hi]
  apply Cert.done
  refine ⟨rfl,?_,rfl,?_,?_,?_⟩
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · intro _; simp [table]
  · simp
  · intro _; simp

structure Body (x : View) (pc : Addr) (ds : List Nat) (s : Fin 16)
    (p i : Nat) (f : Addr → Addr) (y : View) : Prop where
  rip : y.pc = pc
  regs : KeepsRegs ds x.regs y.regs
  ram : y.ram = visitRam x.ram s p i f
  frame : Frame (outside s) x.ram y.ram
  image : UserState.Image x.ram → UserState.Image y.ram

theorem body2M (hi : i < 16384) (ip : x.pc = 0x207b4b) (va : x.regs[0] = cursor2M i)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (sub : x.regs[8] = 0xfffffffe00000000) (base : x.regs[2] = table s 35) :
    Cert (3 + visitCost x.ram s 35 i) x (Body x 0x207b40 [9,10] s 35 i remove2M) := by
  refine (index2M hi ip va sub base).bind fun y ix => ?_
  have proc := (ix.regs 7 (by decide) (by decide)).trans arg
  have run := visit2M hi ix.rip proc (ix.ptr (by decide)) ix.pos (ix.index (by decide))
  rw [ix.ram] at run
  apply run.weaken
  intro z h
  refine ⟨h.pc_eq,ix.regs.trans (h.regs.mono (by simp)),?_,?_,?_⟩
  · rw [h.mem,ix.ram]
  · rw [← ix.ram]; exact h.frame
  · rw [← ix.ram]; exact h.image

theorem body4K (hi : i < 16384) (ip : x.pc = 0x20559b) (va : x.regs[0] = cursor4K i)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (sub : x.regs[6] = 0xffffffff00000000) (slot : x.regs[2] = bump s.val)
    (words : LayoutWords x.ram) :
    Cert (14 + visitCost x.ram s 3 i) x (Body x 0x205590 [3,9,10,11] s 3 i remove4K) := by
  refine (index4K hi ip va sub slot words).bind fun y ix => ?_
  have proc := (ix.regs 7 (by decide) (by decide)).trans arg
  have run := visit4K hi ix.rip proc (ix.ptr (by decide)) ix.pos (ix.index (by decide))
  rw [ix.ram] at run
  apply run.weaken
  intro z h
  refine ⟨h.pc_eq,ix.regs.trans (h.regs.mono (by simp)),?_,?_,?_⟩
  · rw [h.mem,ix.ram]
  · rw [← ix.ram]; exact h.frame
  · rw [← ix.ram]; exact h.image

theorem layout_kept (h : LayoutWords m) (frame : Frame (outside s) m n) : LayoutWords n := by
  apply h.frame
  apply frame.mono
  intro q area
  have base := (table_geometry s (p := 3) (by decide)).1
  have root := (BootPT.slot_bounds s).1
  have cnt := count_nat s
  unfold Direct.UserMap.layoutArea Window at area
  unfold outside leaves Window
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc
