import Kernel.Proofs.RoleLoaderString
import Kernel.Proofs.RoleLoaderStackState
import Kernel.Proofs.RoleLoaderStackAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open UserCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure CopiedBuffer (w : InitialWorld) (r : Role) (x : View) (va q len ret : Addr) (y z : View) : Prop where
  state : StackState w r x z.ram
  regs : StackRegs r.slot 0x123fef0 z
  copy : Bulk.Success true r.slot va q len 0x123feb0 ret y z

def UserName (r : Role) (m n : Ram) :=
  ∀ j, j < r.nameSize+1 → ∃ a,
    userByteAddress m r.slot (0x103fefff0+j) true a ∧ peek n a = some (r.nameByte j)

structure NamePlaced (w : InitialWorld) (r : Role) (x y : View) : Prop where
  pc : y.pc = 0x201881
  regs : StackRegs r.slot 0x123fef0 y
  ptr : y.regs[14] = 0x103fefff0
  state : StackState w r x y.ram
  name : ∃ m, Frame (SlotInit.pages r.slot) m y.ram ∧ UserName r m y.ram

variable {w : InitialWorld} {r : Role} {x y z t : View} {m : Ram} {va q len ret : Addr}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem copy_kept (post : Bulk.Success true r.slot va q len 0x123feb0 ret y z) :
    Frame (StackKeep r.slot) y.ram z.ram := by
  refine post.frame.mono fun p hp => ⟨?_,hp.2⟩
  intro hit
  apply hp.1
  change Window 0x123fea0 88 p at hit
  left
  unfold Window at hit ⊢
  omega

theorem placed (a : StackState w r x y.ram) (call : StackCopy r.slot va q len ret y)
    (ok : Bulk.Success true r.slot va q len 0x123feb0 ret y z) (pres : Present z.ram) :
    CopiedBuffer w r x va q len ret y z :=
  ⟨a.transfer (copy_kept ok) pres ok.backed,
   ⟨ok.sp,ok.bp.trans call.bp,ok.bx.trans call.bx⟩,ok⟩

theorem placed_name (a : StackState w r x y.ram)
    (ok : Bulk.Success true r.slot 0x103fefff0 0x210b20 (bump (r.nameSize+1)) 0x123feb0 0x201797 y z) :
    UserName r y.ram z.ram := by
  intro j hj
  have size : (bump (r.nameSize+1)).toNat = r.nameSize+1 := addr_nat (by have := r.short; omega)
  obtain ⟨p,mapped,read⟩ := ok.bytes j (by rw [size]; exact hj)
  have loc : 0x210b20#64 + bump j = BitVec.ofNat 64 (0x210b20+j) := bump_add 0x210b20 j
  refine ⟨p,mapped,?_⟩
  change peek z.ram p = peek y.ram (0x210b20 + bump j) at read
  exact read.trans ((congrArg (peek y.ram) loc).trans (a.args.name j hj))

end Kernel.Proofs.Direct.RoleLoader
