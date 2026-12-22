import Kernel.Proofs.RoleLoaderWrapperSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Wrapper where
  | role
  | pipe

def Wrapper.entry : Wrapper → Addr
  | .role => 0x208170
  | .pipe => 0x2081f0

def Wrapper.body : Wrapper → Addr
  | .role => 0x20817b
  | .pipe => 0x2081fb

def Wrapper.pops : Wrapper → Addr
  | .role => 0x2081d9
  | .pipe => 0x208263

def spill (x : View) : Ram :=
  let m := memStore x.ram 0x123ffc0 x.regs[5]
  let m := memStore m 0x123ffb8 x.regs[15]
  let m := memStore m 0x123ffb0 x.regs[14]
  let m := memStore m 0x123ffa8 x.regs[12]
  memStore m 0x123ffa0 x.regs[3]

structure Spilled (f : Wrapper) (x y : View) : Prop where
  pc : y.pc = f.body
  sp : y.regs[4] = 0x123ffa0
  bp : y.regs[5] = 0x123ffc0
  regs : KeepsRegs [4,5] x.regs y.regs
  mem : y.ram = spill x

structure SpillWords (x : View) (ret : Addr) (m : Ram) : Prop where
  bx : memLoad m 0x123ffa0 64 = x.regs[3]
  r12 : memLoad m 0x123ffa8 64 = x.regs[12]
  r14 : memLoad m 0x123ffb0 64 = x.regs[14]
  r15 : memLoad m 0x123ffb8 64 = x.regs[15]
  bp : memLoad m 0x123ffc0 64 = x.regs[5]
  target : memLoad m 0x123ffc8 64 = ret

variable {x y : View} {m t : Ram} {ret : Addr}

theorem spill_words (h : memLoad x.ram 0x123ffc8 64 = ret) : SpillWords x ret (spill x) := by
  constructor <;> unfold spill
  all_goals simp (disch := decide +kernel) only [word64_at,read_past,h]

theorem spill_frame (x : View) :
    Frame (fun p => ¬ Window 0x123ffa0 40 p) x.ram (spill x) := by
  unfold spill
  direct_frame []

theorem SpillWords.frame (h : SpillWords x ret m) (f : Frame (Window 0x123ffa0 48) m t) :
    SpillWords x ret t := by
  refine ⟨(f.load ?_).trans h.bx,(f.load ?_).trans h.r12,(f.load ?_).trans h.r14,
    (f.load ?_).trans h.r15,(f.load ?_).trans h.bp,(f.load ?_).trans h.target⟩
  all_goals simp [Inside,Window]; intros; omega

theorem Wrapper.save (f : Wrapper) (pc : x.pc = f.entry) (sp : x.regs[4] = 0x123ffc8) :
    Cert 6 x (Spilled f x) := by
  cases f
  case' role =>
    change x.pc = 0x208170 at pc
    apply Cert.atPc pc
    role_pushes [sp]
  case' pipe =>
    change x.pc = 0x2081f0 at pc
    apply Cert.atPc pc
    pipe_pushes [sp]
  all_goals
    apply Cert.done
    refine ⟨rfl,by simp,by simp,?_,rfl⟩
    intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

structure Restored (x y : View) (ret : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = 0x123ffd0
  bp : z.regs[5] = x.regs[5]
  bx : z.regs[3] = x.regs[3]
  r12 : z.regs[12] = x.regs[12]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  mem : z.ram = y.ram

theorem Wrapper.restore (f : Wrapper) (pc : y.pc = f.pops) (sp : y.regs[4] = 0x123ffa0)
    (low : ret.toNat < 2^30) (w : SpillWords x ret y.ram) :
    Cert 6 y (Restored x y ret) := by
  have top : Inside Inputs 0x123ffc8 8 := by direct_bounds
  cases f
  case' role =>
    change y.pc = 0x2081d9 at pc
    apply Cert.atPc pc
    role_pops [sp]
    refine Cert.retTo ip2081e1 ret low rfl ?_ ?_ ?_
    · simpa [View.sp,View.reg] using top
    · simpa [View.sp,View.reg] using w.target
  case' pipe =>
    change y.pc = 0x208263 at pc
    apply Cert.atPc pc
    pipe_pops [sp]
    refine Cert.retTo ip20826b ret low rfl ?_ ?_ ?_
    · simpa [View.sp,View.reg] using top
    · simpa [View.sp,View.reg] using w.target
  all_goals
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
    · simp [View.put,View.sp,View.reg]
    · simpa [View.put] using w.bp
    · simpa [View.put] using w.bx
    · simpa [View.put] using w.r12
    · simpa [View.put] using w.r14
    · simpa [View.put] using w.r15

end Kernel.Proofs.Direct.RoleLoader
