import Kernel.Proofs.UserCopyRunSlotStack
import Kernel.Proofs.UserCopyRunSetup
import Kernel.Proofs.UserCopyRunCheckCall
import Kernel.Proofs.UserCopyRunTables
import Kernel.Proofs.UserMapRunSlotRegs

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

slot_rule UserCopy.Leaf.addRax_ok
slot_rule UserCopy.Bulk.ip20597d
slot_rule UserCopy.Bulk.ip205981
slot_rule UserCopy.Bulk.ip205984
slot_rule UserCopy.Bulk.ip205987
slot_rule UserCopy.Bulk.ip20598a
slot_rule UserCopy.Bulk.ip20598d
slot_rule UserCopy.Bulk.ip205b9d
slot_rule UserCopy.Bulk.ip205ba1
slot_rule UserCopy.Bulk.ip205ba4
slot_rule UserCopy.Bulk.ip205ba7
slot_rule UserCopy.Bulk.ip205baa
slot_rule UserCopy.Bulk.ip205bad
slot_rule UserCopy.Bulk.ip20598f
slot_rule UserCopy.Bulk.ip205992
slot_rule UserCopy.Bulk.ip20599a
slot_rule UserCopy.Bulk.ip20599d
slot_rule UserCopy.Bulk.ip205baf
slot_rule UserCopy.Bulk.ip205bb2
slot_rule UserCopy.Bulk.ip205bba
slot_rule UserCopy.Bulk.ip205bbd
slot_rule UserCopy.Bulk.ip205a5f
slot_rule UserCopy.Bulk.ip205a63
slot_rule UserCopy.Bulk.ip205c8f
slot_rule UserCopy.Bulk.ip205c93
slot_rule UserCopy.ip2058ab
slot_rule UserCopy.ip2058b0
slot_rule UserCopy.ip2058b3
slot_rule UserCopy.ip2058b7
slot_rule UserCopy.ip2058bd
slot_rule UserCopy.ip2058be
slot_rule UserCopy.ip2059d3
slot_rule UserCopy.ip2059d8
slot_rule UserCopy.ip2059db
slot_rule UserCopy.ip2059df
slot_rule UserCopy.ip2059e5
slot_rule UserCopy.ip2059e8
slot_rule UserCopy.ip2059ea
slot_rule UserCopy.ip2059ee
slot_rule UserCopy.ip205bf6
slot_rule UserCopy.ip205bfb
slot_rule UserCopy.ip205bfe
slot_rule UserCopy.ip205c02
slot_rule UserCopy.ip205c08
slot_rule UserCopy.ip205c0b
slot_rule UserCopy.ip205c0d
slot_rule UserCopy.ip205c11
slot_rule UserCopy.ip2059f5
slot_rule UserCopy.ip2059f8
slot_rule UserCopy.ip205c25
slot_rule UserCopy.ip205c28
slot_rule UserCopy.ip2059a3
slot_rule UserCopy.ip2059a8
slot_rule UserCopy.ip2059ab
slot_rule UserCopy.ip2059ae
slot_rule UserCopy.ip2059b2
slot_rule UserCopy.ip2059b8
slot_rule UserCopy.ip2059bb
slot_rule UserCopy.ip2059bd
slot_rule UserCopy.ip2059c0
slot_rule UserCopy.ip2059c2
slot_rule UserCopy.ip205bc3
slot_rule UserCopy.ip205bc8
slot_rule UserCopy.ip205bcb
slot_rule UserCopy.ip205bce
slot_rule UserCopy.ip205bd2
slot_rule UserCopy.ip205bd8
slot_rule UserCopy.ip205bdb
slot_rule UserCopy.ip205bdd
slot_rule UserCopy.ip205be0
slot_rule UserCopy.ip205be5
slot_rule UserCopy.ip2059c7
slot_rule UserCopy.ip2059ca
slot_rule UserCopy.ip2059cd
slot_rule UserCopy.ip205bea
slot_rule UserCopy.ip205bed
slot_rule UserCopy.ip205bf0

namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk (kind)
structure Caller (wr : Bool) (s ret : Addr) (x : View) : Prop where
  pc : x.pc = (kind wr).entry
  sp : x.regs[4] = s+72
  stack : Inside Workspace s 80
  fetch : memLoad x.ram (s+72) 64 = ret
  target : ret.toNat < 2^30
end UserCopy.Bulk

slot_rule UserCopy.Bulk.Caller.upper
slot_rule UserCopy.Bulk.Caller.words
slot_rule UserCopy.Bulk.header
slot_rule UserCopy.Bulk.enter
slot_rule UserCopy.Bulk.add

namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy (Words)
open Kernel.Proofs.Direct.UserCopy.Bulk (exitPC Back)
variable {s ret : Addr} {x y : View} {wr : Bool}

theorem finish {v : Addr} (h : Caller wr s ret x) (pc : y.pc = exitPC wr)
    (sp : y.regs[4] = s) (bp : y.regs[5] = s+64) (get : memLoad y.ram (s+16) 64 = v)
    (w : Words (s+24) ret x y.ram) : Cert 9 y (Back s ret v x y) := by
  have area : Inside Inputs (s+16) 8 := (h.stack.sub 16 8 (by decide)).mono fun _ => Workspace.input
  have dest : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [bp]; simp [BitVec.add_assoc]
  apply Cert.atPc pc
  cases wr
  case' false =>
    slot_step ip205a5f with [sp,dest,get]
    · exact area
    slot_step ip205a63 with [sp]
    refine Cert.weaken (restore .fromUser rfl ?_ h.upper h.target w) ?_
    · simp
  case' true =>
    slot_step ip205c8f with [sp,dest,get]
    · exact area
    slot_step ip205c93 with [sp]
    refine Cert.weaken (restore .toUser rfl ?_ h.upper h.target w) ?_
    · simp
  all_goals
    intro t r
    refine ⟨r.pc,?_,?_,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.mem⟩
    · simpa [BitVec.add_assoc] using r.sp
    · rw [r.regs 0 (by decide) (by decide)]
      simpa using get

end UserCopy.Bulk

slot_rule UserCopy.Bulk.fault_words
slot_rule UserCopy.Bulk.fault_frame
slot_rule UserCopy.Bulk.overflow
slot_rule UserCopy.Bulk.setup
slot_rule UserCopy.Bulk.test
slot_rule UserCopy.Bulk.init_frame
slot_rule UserCopy.Bulk.init_slot
slot_rule UserCopy.Bulk.zero
slot_rule UserCopy.Bulk.checkCall
slot_rule UserCopy.Bulk.checkResult

end Kernel.Proofs.Direct.SlotModel
