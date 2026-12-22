import Kernel.Proofs.ColdGuardPagingTables
import Kernel.Proofs.PagingExit

namespace Kernel.Proofs.Direct.ColdGuard.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.Paging NicExec
open Kernel.Proofs.Direct.SlotInit (test_z)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {x y : View}

theorem base (c : Caller x) : GuardCert 16 x (Base x) := by
  have root : memLoad x.ram 0x20d010#64 64 = 0x1a00000#64 := c.layout.root.read
  apply GuardCert.atPc c.pc
  refine GuardCert.call ip208020 0x2088d0 0x208025 (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [c.sp]
  · simp [c.sp]
  guard_step ip2088d0 with [c.sp]
  · direct_guard [c.sp]
  guard_step ip2088d1 with [c.sp]
  guard_step ip2088d4 with [c.sp]
  · direct_guard [c.sp]
  guard_step ip2088d5 with [c.sp]
  · direct_guard [c.sp]
  guard_step ip2088d6 with [Form.load64,root]
  · direct_guard []
  guard_step ip2088dd with [root]
  guard_step ip2088e4 with []
  guard_step ip2088e7 with []
  guard_step ip2088eb with []
  guard_step ip2088f5 with []
  guard_step ip2088f9 with []
  guard_step ip2088fc with [test_z]
  guard_step ip208900 with []
  guard_step ip208907 with []
  guard_step ip20890e with []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals first | (paging_keeps; done) | (exact ⟨_,rfl⟩) | simp

theorem prepare (c : Caller x) : GuardCert (16+(15+18)) x (Started x) :=
  (base c).bind fun _ b => (leaves b).bind fun _ h => pointers h

theorem restore (h : Loop x 16 y) (c : Caller x) : GuardCert 4 y (Post x) := by
  have area : Inside (Window 0x123ffc0 32) 0x123ffc0 32 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have ret : memLoad y.ram 0x123ffd8#64 64 = 0x208025#64 := by
    rw [h.stack.load (a := 0x123ffd8#64) (n := 64) (area.sub 24 8 (by decide))]
    direct_readback [saved]
  have bx : memLoad y.ram 0x123ffc8#64 64 = x.regs[3] := by
    rw [h.stack.load (a := 0x123ffc8#64) (n := 64) (area.sub 8 8 (by decide))]
    direct_readback [saved]
  have bp : memLoad y.ram 0x123ffd0#64 64 = x.regs[5] := by
    rw [h.stack.load (a := 0x123ffd0#64) (n := 64) (area.sub 16 8 (by decide))]
    direct_readback [saved]
  have pc : y.pc = 0x2089ce := h.pc
  apply GuardCert.atPc pc
  guard_step ip2089ce with [h.sp]
  guard_step ip2089d2 with []
  · direct_guard []
  guard_step ip2089d3 with []
  · direct_guard []
  guard_step ip2089d4 with [ret]
  · direct_guard [ret]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,h.keep.trans ?_,?_,h.tables c,h.frame_all⟩
  · simp
  · simp [bx]
  · simp [bp]
  · paging_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]

end Kernel.Proofs.Direct.ColdGuard.Paging
