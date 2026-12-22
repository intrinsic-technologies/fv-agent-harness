import Kernel.Proofs.RoleLoaderPlaceVector
import Kernel.Proofs.RoleLoaderFinishFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ReadyRole (w : InitialWorld) (r : Role) (m : Ram) : Prop where
  context : Context m r.slot (bump (elfEntry (r.bytes w))) 0x103feffc0
  brk : UserAlloc.BrkBounds m r.slot
  pages : StackPages r.slot 256 m

structure RoleInstalled (w : InitialWorld) (r : Role) (x u : View) : Prop
    extends ReadyRole w r u.ram where
  pc : u.pc = r.next
  sp : u.regs[4] = 0x123ffd0
  bp : u.regs[5] = x.regs[5]
  data : RoleData w (r.slot.val+1) u.ram
  frame : Frame (AcrossRole r.slot) x.ram u.ram

variable {w : InitialWorld} {r : Role} {x t y z a u : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem VectorPlaced.installed (h : VectorPlaced w r x t)
    (f : Frame (FinishKeep r.slot) t.ram z.ram) (pres : Present z.ram)
    (out : BootTail r.slot (memLoad t.ram 0x123ff50 64) 0x103feffc0 a y z)
    (rest : Restored x z r.next u) : RoleInstalled w r x u := by
  have entry : bump (elfEntry (r.bytes w)) = memLoad t.ram 0x123ff50 64 := by
    rw [← h.state.saved.entry,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨⟨?_,?_,?_⟩,rest.pc,rest.sp,rest.bp,?_,?_⟩
  · rw [rest.mem,entry]
    exact out.context
  · rw [rest.mem]
    exact out.brk
  · rw [rest.mem]
    exact h.state.pages.frame (f.mono fun _ => FinishKeep.pages r.slot)
  · rw [rest.mem]
    exact h.state.data.finish f pres
  · rw [rest.mem]
    exact h.state.frame.trans (f.mono fun _ => FinishKeep.shared)

def finishCost := clearTfCost + ((11 + (PrepCopy.Bus.cost 512 + 23)) + 13)

end Kernel.Proofs.Direct.RoleLoader
