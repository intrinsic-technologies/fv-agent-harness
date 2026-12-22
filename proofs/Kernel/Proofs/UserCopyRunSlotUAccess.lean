import Kernel.Proofs.UserCopyRunSlotLeaf
import Kernel.Proofs.UserCopyRunChecked
import Kernel.Proofs.FsRecoverySlotInodeForms

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

slot_rule UserCopy.Leaf.test_mode
slot_rule UserCopy.Leaf.prepare

namespace UserCopy.Leaf
structure Request (m : Ram) (wr : Bool) (i : Fin 16) (va stop s ret : Addr) (x : View) : Prop
    extends Caller s ret x where
  index : x.regs[7] = bump i.val
  start : x.regs[6] = va
  last : x.regs[2] = stop
  write : Direct.UserCopy.Leaf.mode x = wr
  data : Direct.UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat+16 ≤ 0x123fff8
end UserCopy.Leaf

slot_rule UserCopy.Leaf.Request.saved
slot_rule UserCopy.Leaf.Request.layout
slot_rule UserCopy.Leaf.Request.bounds
slot_rule UserCopy.Leaf.check_table
slot_rule UserCopy.Leaf.reject
slot_rule UserCopy.Leaf.check_upper
slot_rule UserCopy.Leaf.check_large
slot_rule UserCopy.Leaf.check_high
slot_rule UserCopy.Leaf.check_leaves

namespace UserCopy.Access
open Kernel.Proofs.Direct.UserCopy.Access (Tail carry)
theorem tail {i : Fin 16} {s ret : Addr} {x : View} (h : Caller s ret x)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (ne : x.regs[2] ≠ 0)
    (fit : x.regs[6].toNat+x.regs[2].toNat < 2^64) : Cert 13 x (Tail i s ret x) := by
  have area := h.area
  have first : Inside Inputs s 8 := area.mono fun _ => Workspace.input
  have off : x.regs[4] - 8#64 = s := h.saved
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Direct.Form.test_equal _ _
  have nz : x.regs[2] ≠ 0#64 := ne
  have good : x.regs[2].toNat + x.regs[6].toNat < 2^64 := by omega
  apply Cert.atPc h.pc
  slot_access_entry [off]
  simp [test,nz]
  slot_access_wrap [off]
  simp only [carry,decide_eq_true good,ite_true]
  slot_step ip2058ab with [proc]
  slot_step ip2058b0 with [proc,Direct.UserMap.sub64,Direct.Form.sub_value]
  slot_step ip2058b3 with [proc]
  slot_step ip2058b7 with [Direct.UserMap.imul32Imm32,Direct.Form.mul_value,
    Direct.UserMap.proc_slot32]
  slot_step ip2058bd with [off]
  · exact first
  refine Cert.jump ip2058be 0x207d00 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,h.read,?_,?_,?_,?_,?_,h.frame⟩
  · simp
  · simp
  · simp
  · simp
    exact BitVec.add_comm _ _
  · simp
  intro j hj keep
  simp at keep
  by_cases bp : j = 5
  · subst j; simp
  by_cases sp : j = 4
  · subst j; simp [h.sp]
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2,Ne.symm bp,Ne.symm sp]

end UserCopy.Access

namespace UserCopy.Access
structure Request (m : Ram) (wr : Bool) (i : Fin 16) (va len s ret : Addr) (x : View) : Prop
    extends Caller s ret x where
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  start : x.regs[6] = va
  size : x.regs[2] = len
  write : Direct.UserCopy.Leaf.mode x = wr
  data : Direct.UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat+16 ≤ 0x123fff8
end UserCopy.Access

slot_rule UserCopy.Access.Request.leaf
slot_rule UserCopy.Access.uaccess_frame

namespace UserCopy.Bulk
structure Request (m : Ram) (wr : Bool) (i : Fin 16) (va len s ret : Addr) (x : View) : Prop
    extends Caller wr s ret x where
  procArg : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  start : Direct.UserCopy.Bulk.user wr x = va
  size : x.regs[1] = len
  data : Direct.UserMap.LayoutWords x.ram
  frame : Frame (SlotInit.pages i) m x.ram
  lo : 0x1220010 ≤ s.toNat
  hi : s.toNat+80 ≤ 0x123fff8
end UserCopy.Bulk

slot_rule UserCopy.Bulk.Request.lower

namespace UserCopy.Bulk
variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret : Addr} {x : View}

theorem Request.area (h : Request m wr i va len s ret x) :
    Inside Workspace (s-16) 16 := by
  have := h.lower.1
  have := h.lo
  have := h.hi
  exact ⟨by omega,by omega,fun p a b => by unfold Workspace; omega⟩

end UserCopy.Bulk

slot_rule UserCopy.Bulk.Request.callArea
slot_rule UserCopy.Bulk.Called.frame
slot_rule UserCopy.Bulk.Called.scratchFrame
slot_rule UserCopy.Bulk.Request.leaf
slot_rule UserCopy.Bulk.Checked.returned
slot_rule UserCopy.Bulk.preflight
slot_rule UserCopy.Bulk.Request.extend
slot_rule UserCopy.Bulk.Preflight.reject
namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk (Preflight scratch)
variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret : Addr} {x y : View}

theorem Preflight.start (h : Request m wr i va len s ret x) (p : Preflight wr s ret 0 x y) :
    Cert 8 y (Direct.UserCopy.Bulk.Ready wr i s ret x) := by
  have sub := h.lower.1
  have hi := h.hi
  have off : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have endpt : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  refine (setup h.stack (p.pc.trans (ite_eq_left rfl)) p.toCoreRegs).weaken ?_
  intro z q
  refine ⟨q.toCursors,q.pc,?_,?_,?_,?_⟩
  · rw [q.mem,h.procArg]
    exact init_slot h.stack
  · rw [q.mem,Direct.UserCopy.Bulk.init,word64_at]; rfl
  · rw [q.mem]
    apply SlotModel.UserCopy.Words.frame p.words h.toCaller.upper
    refine init_frame h.stack (Frame.refl _) ?_
    intro a ha
    unfold Window at *
    omega
  · rw [q.mem]
    refine init_frame h.stack p.frame ?_
    intro a ha
    unfold scratch Window at ha
    unfold Window
    omega

end UserCopy.Bulk
slot_rule UserCopy.Bulk.rejected
slot_rule UserCopy.Bulk.empty
slot_rule UserCopy.Bulk.accepted

end Kernel.Proofs.Direct.SlotModel
