import Kernel.Proofs.RoleLoaderArgStore

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ExecArgBytes (p : Addr) := Window 0x210b10 24 p ∨ Window 0x211b20 8 p

structure CommitCall (r : Role) (x z : View) : Prop where
  pc : z.pc = 0x2016d0
  sp : z.regs[4] = 0x123ff48
  bp : z.regs[5] = 0x123ff90
  arg : z.regs[7] = proc r.slot
  source : z.regs[6] = 0x123ff68
  info : z.regs[2] = 0x123ff50
  ret : memLoad z.ram 0x123ff48 64 = 0x2016c0
  args : BootArgs r z.ram
  frame : Frame ExecKeep x.ram z.ram

variable {r : Role} {x y z : View} {m n : Ram}

theorem BootArgs.frame (a : BootArgs r m) (f : Frame ExecArgBytes m n) : BootArgs r n := by
  have := r.short
  refine ⟨(f.load ?_).trans a.argc,(f.load ?_).trans a.envc,
    (f.load ?_).trans a.len,(f.load ?_).trans a.offset,a.name.frame f (by omega) ?_⟩
  · simp [Inside,ExecArgBytes,Window]; intros; omega
  · simp [Inside,ExecArgBytes,Window]; intros; omega
  · simp [Inside,ExecArgBytes,Window]; intros; omega
  · simp [Inside,ExecArgBytes,Window]; intros; omega
  · intro p hp; unfold Window at hp; unfold ExecArgBytes Window; omega

theorem BootArgs.returnWord (a : BootArgs r m) :
    BootArgs r (memStore m 0x123ff48 0x2016c0#64) := by
  refine a.frame (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_)
  intro p hp lo hi
  unfold ExecArgBytes Window at hp
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem invoke_commit (a : ArgStored r x y) (bp : x.regs[5] = 0x123ff90)
    (bx : x.regs[3] = proc r.slot) : Cert 4 y (CommitCall r x) := by
  have push : y.regs[4]-8#64 = 0x123ff48#64 := by rw [a.sp]; decide
  have fp := a.bp.trans bp
  apply Cert.atPc a.pc
  loader_commit_call [push,fp]
  rw [push]
  apply Cert.done
  refine ⟨rfl,by simp,by simp [fp],by simp [a.bx,bx],by simp,by simp,
    word64_at _ _ _,a.args.returnWord,?_⟩
  refine Frame.afterWrite _ _ _ a.frame (by decide) ?_
  intro p hp lo hi
  have out := hp.1.2
  unfold Window at out
  simp only [BitVec.reduceToNat] at lo hi
  omega

def argCost (r : Role) := (8+nameCost r)+((12+PrepCopy.Bus.cost r.nameSize)+(9+4))

theorem commit_call [Kernel.Proofs.NetworkConfig] (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0)
    (sp : x.regs[4] = 0x123ff50) (bp : x.regs[5] = 0x123ff90)
    (bx : x.regs[3] = proc r.slot) (namePtr : x.regs[14] = r.argv0)
    (code : Immutable x.ram) : Cert (argCost r) x (CommitCall r x) := by
  unfold argCost
  refine (measure_args pc ok sp namePtr).bind fun y a => ?_
  refine (copy_arg a code).bind fun z copied => ?_
  refine (store_arg copied).bind fun t stored => ?_
  exact invoke_commit stored bp bx

end Kernel.Proofs.Direct.RoleLoader
