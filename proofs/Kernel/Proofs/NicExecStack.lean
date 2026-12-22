import Kernel.Proofs.NicExecStackSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

variable {x y z : View} {r : Regs} {m n : Ram}

structure Called (dest ret stack : Addr) (x y : View) : Prop where
  pc : y.pc = dest
  sp : y.regs[4] = stack
  keep : KeepsRegs [4] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = memStore x.ram stack ret
  read : memLoad y.ram stack 64 = ret

private theorem invoke {pc dest ret stack : Addr} {disp : BitVec 32}
    (site : Site pc (Form.call disp)) (ip : x.pc = pc)
    (target : pc+5+disp.signExtend 64 = dest) (next : pc+5 = ret) (low : dest.toNat < 2^30)
    (sp : x.regs[4] - 8 = stack) (ok : Inside Workspace stack 8) :
    Cert 1 x (Called dest ret stack x) := by
  refine Cert.call site dest ret target next low ip ?_ (.done ?_)
  · change Inside Workspace (x.regs[4] - 8) 8
    rw [sp]
    exact ok
  · change x.sp - 8 = stack at sp
    rw [sp]
    refine ⟨rfl,?_,?_,rfl,rfl,word64_at _ _ _⟩
    · simp [View.put]
    · intro j hj ne
      simp at ne
      simp [View.put,Ne.symm ne]

theorem callRoles (pc : x.pc = 0x208032) (sp : x.regs[4] = 0x123ffe0) :
    Cert 1 x (Called 0x208040 0x208037 0x123ffd8 x) :=
  invoke ip208032 pc (by decide +kernel) (by decide) (by decide)
    (by rw [sp]; decide) (by direct_guard [])

structure Saved (r : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123ffa8 64 = r[3]
  r12 : memLoad m 0x123ffb0 64 = r[12]
  r13 : memLoad m 0x123ffb8 64 = r[13]
  r14 : memLoad m 0x123ffc0 64 = r[14]
  r15 : memLoad m 0x123ffc8 64 = r[15]
  bp : memLoad m 0x123ffd0 64 = r[5]
  ret : memLoad m 0x123ffd8 64 = 0x208032

theorem Saved.frame (a : Saved r m) (h : Frame (Window 0x123ffa8 56) m n) : Saved r n := by
  have area : Inside (Window 0x123ffa8 56) 0x123ffa8 56 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(h.load (a := 0x123ffa8) (n := 64) (area.sub 0 8 (by decide))).trans a.bx,
    (h.load (a := 0x123ffb0) (n := 64) (area.sub 8 8 (by decide))).trans a.r12,
    (h.load (a := 0x123ffb8) (n := 64) (area.sub 16 8 (by decide))).trans a.r13,
    (h.load (a := 0x123ffc0) (n := 64) (area.sub 24 8 (by decide))).trans a.r14,
    (h.load (a := 0x123ffc8) (n := 64) (area.sub 32 8 (by decide))).trans a.r15,
    (h.load (a := 0x123ffd0) (n := 64) (area.sub 40 8 (by decide))).trans a.bp,
    (h.load (a := 0x123ffd8) (n := 64) (area.sub 48 8 (by decide))).trans a.ret⟩

theorem Saved.matchView (a : Saved r x.ram) (h : Matches x y) : Saved r y.ram := by
  apply a.frame
  apply h.mem.mono
  intro p hp
  unfold Window at hp
  unfold Inputs Workspace
  omega

def pushed (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore x.ram
    0x123ffd0 x.regs[5]) 0x123ffc8 x.regs[15]) 0x123ffc0 x.regs[14])
    0x123ffb8 x.regs[13]) 0x123ffb0 x.regs[12]) 0x123ffa8 x.regs[3]

theorem pushed_frame (x : View) :
    Frame (fun p => ¬ Window 0x123ffa8 48 p) x.ram (pushed x) := by
  direct_frame [pushed]

theorem pushed_saved (ret : memLoad x.ram 0x123ffd8 64 = 0x208032) :
    Saved x.regs (pushed x) := by
  constructor <;> direct_readback [pushed]
  exact ret

structure Pushed (x y : View) : Prop where
  pc : y.pc = 0x208ca7
  sp : y.regs[4] = 0x123ffa8
  bp : y.regs[5] = 0x123ffd0
  keep : KeepsRegs [4,5] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = pushed x
  saved : Saved x.regs y.ram

theorem save (pc : x.pc = 0x208c9a) (sp : x.regs[4] = 0x123ffd8)
    (ret : memLoad x.ram 0x123ffd8 64 = 0x208032) : Cert 7 x (Pushed x) := by
  apply Cert.atPc pc
  direct_step ip208c9a
  · direct_guard [sp]
  direct_step ip208c9b
  reg_step ip208c9e with [sp]
  · direct_guard [sp]
  reg_step ip208ca0 with [sp]
  · direct_guard [sp]
  reg_step ip208ca2 with [sp]
  · direct_guard [sp]
  reg_step ip208ca4 with [sp]
  · direct_guard [sp]
  direct_step ip208ca6
  · direct_guard [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,rfl,pushed_saved ret⟩
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

structure Restored (r : Regs) (x y : View) : Prop where
  pc : y.pc = 0x208032
  sp : y.regs[4] = 0x123ffe0
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  r12 : y.regs[12] = r[12]
  r13 : y.regs[13] = r[13]
  r14 : y.regs[14] = r[14]
  r15 : y.regs[15] = r[15]
  ram : y.ram = x.ram

theorem restore (pc : x.pc = 0x208f12) (sp : x.regs[4] = 0x123fe90)
    (h : Saved r x.ram) : Cert 8 x (Restored r x) := by
  apply Cert.atPc pc
  reg_step ip208f12 with [sp]
  direct_step ip208f19
  · direct_guard []
  reg_step ip208f1a with [sp]
  · direct_guard []
  reg_step ip208f1c with [sp]
  · direct_guard []
  reg_step ip208f1e with [sp]
  · direct_guard []
  reg_step ip208f20 with [sp]
  · direct_guard []
  direct_step ip208f22
  · direct_guard []
  refine Cert.retTo ip208f23 0x208032 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard []
  · exact h.ret
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals try simp
  · exact h.bx
  · exact h.bp
  · exact h.r12
  · exact h.r13
  · exact h.r14
  · exact h.r15

theorem resumeRoles (pc : x.pc = 0x208f12) (sp : x.regs[4] = 0x123fe90)
    (h : Saved r x.ram) :
    Cert 9 x (fun z => ∃ y, Restored r x y ∧ Called 0x208040 0x208037 0x123ffd8 y z) :=
  (restore pc sp h).bind (m := 1) fun y done =>
    (callRoles done.pc done.sp).weaken fun _ entry => ⟨y,done,entry⟩

end Kernel.Proofs.Direct.NicExec
