import Kernel.Proofs.RoleLoaderRoot
import Kernel.Proofs.RoleLoaderFxSites
import Kernel.Proofs.RoleLoaderReset

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure FxJump (w : InitialWorld) (r : Role) (y z : View) : Prop where
  pc : z.pc = 0x206e60
  sp : z.regs[4] = 0x123ff98
  dst : z.regs[7] = proc r.slot
  src : z.regs[6] = 0x20c040
  len : z.regs[2] = bump 512
  regs : ImageRegs w r z
  mem : z.ram = y.ram

structure FxReturn (w : InitialWorld) (r : Role) (y z : View) : Prop where
  pc : z.pc = 0x2081b5
  sp : z.regs[4] = 0x123ffa0
  regs : ImageRegs w r z
  fx : Fx z.ram (proc r.slot)
  frame : Frame (PrepCopy.outside 0x123ff90 (proc r.slot) 512) y.ram z.ram

variable {w : InitialWorld} {r : Role} {x y z t : View}

theorem init_pop (args : FxArgs r x y) (orig : ImageRegs w r t)
    (words : UserCopy.Words 0x123ff68 0x2081b5 t y.ram) :
    Cert 7 y (FxJump w r y) := by
  have bp : memLoad y.ram 0x123ff90#64 64 = 0x123ffc0 := words.bp.trans orig.bp
  have bx : memLoad y.ram 0x123ff68#64 64 = r.argv0 := words.bx.trans orig.namePtr
  have slot : memLoad y.ram 0x123ff80#64 64 = bump r.slot.val := words.r14.trans orig.slot
  have src : memLoad y.ram 0x123ff88#64 64 = r.source := words.r15.trans orig.src
  have len : memLoad y.ram 0x123ff70#64 64 = bump (r.bytes w).size := words.r12.trans orig.len
  apply Cert.atPc args.pc
  loader_init_pops [args.sp]
  loader_init_copy []
  apply Cert.done
  refine ⟨rfl,by simp,?_,?_,?_,⟨?_,?_,?_,?_,?_⟩,rfl⟩
  · simpa using args.dst
  · simpa using args.src
  · simpa using args.len
  · simpa using bp
  · simpa using bx
  · simpa using slot
  · simpa using src
  · simpa using len

theorem ImageRegs.afterCopy (h : ImageRegs w r y)
    (regs : KeepsRegs [0,1,2,4,7] y.regs z.regs) : ImageRegs w r z :=
  ⟨(regs 5 (by decide) (by decide)).trans h.bp,(regs 3 (by decide) (by decide)).trans h.namePtr,
   (regs 14 (by decide) (by decide)).trans h.slot,(regs 15 (by decide) (by decide)).trans h.src,
   (regs 12 (by decide) (by decide)).trans h.len⟩

theorem init_copy [Kernel.Proofs.NetworkConfig] (args : FxArgs r x y) (orig : ImageRegs w r t)
    (words : UserCopy.Words 0x123ff68 0x2081b5 t y.ram) (code : Immutable y.ram) :
    Cert 2576 y (FxReturn w r y) := by
  refine (init_pop args orig words).bind (m := PrepCopy.Bus.cost 512) fun z jump => ?_
  have stack : Scratch 0x123ff90 := ⟨by decide,by decide⟩
  have rom : Immutable z.ram := by rw [jump.mem]; exact code
  have ret : memLoad z.ram (0x123ff90+8) 64 = 0x2081b5 := by rw [jump.mem]; exact words.target
  have call := fx_caller stack jump.pc jump.sp jump.dst jump.src jump.len (by decide) ret
  apply (PrepCopy.Bus.memcpy call).weaken
  intro u copy
  refine ⟨copy.pc,copy.sp,jump.regs.afterCopy copy.regs,fx_copied rom copy,?_⟩
  rw [← jump.mem]; exact copy.frame

theorem FxReturn.root (out : FxReturn w r y z) (args : FxArgs r x y)
    (root : memLoad x.ram (proc r.slot + 728) 64 = c6iMetalLayout.slotPml4 r.slot) :
    memLoad z.ram (proc r.slot + 728) 64 = c6iMetalLayout.slotPml4 r.slot := by
  have := proc_nat r.slot
  have addr : (proc r.slot + 728).toNat = (proc r.slot).toNat + 728 := addr_sum _ 728 (by omega)
  refine (out.frame.load ?_).trans ((args.frame.load ?_).trans root)
  all_goals
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    try unfold PrepCopy.outside
    unfold Window
    try simp only [BitVec.reduceToNat]
    omega

end Kernel.Proofs.Direct.RoleLoader
