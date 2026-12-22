import Kernel.Proofs.NicExecMacCompare
import Kernel.Proofs.NicBarLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Attributes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Nat} {b c : PlatformState}

def destination (x : View) : Addr := if next x = 0x208ed0 then 0x208ed0 else 0x208f24

structure Result (x y : View) : Prop where
  pc : y.pc = destination x
  sp : y.regs[4] = 0x123fe90
  bp : y.regs[5] = 0x123ffd0
  keep : KeepsRegs [0,1,2,4,5,6,7,8] x.regs y.regs
  frame : Frame (fun p => ¬ Window 0x123fe80 16 p) x.ram y.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem run (pc : x.pc = 0x208e96) (sp : x.regs[4] = 0x123fe90) (bp : x.regs[5] = 0x123ffd0)
    (mac : x.regs[0].setWidth 32 ≠ 0 → MacCompare.Equal x.ram) :
    ∃ n, n ≤ 66 ∧ GuardCert n x (Result x) := by
  obtain ⟨n,le,cert⟩ := validate pc bp
  by_cases down : next x = 0x208ed0
  · refine ⟨n,by omega,cert.weaken ?_⟩
    intro y out
    refine ⟨out.pc.trans ?_,(out.regs 4 (by decide) (by decide)).trans sp,
      (out.regs 5 (by decide) (by decide)).trans bp,?_,?_⟩
    · rw [destination,ite_eq_left down,down]
    · exact out.regs.mono (by simp)
    · rw [out.ram]
      exact .refl _
  have seen : x.regs[0].setWidth 32 ≠ 0 := by
    intro zero
    exact down (by rw [next,ite_eq_left zero])
  have passed : next x = 0x208eb6 := by
    have options : next x = 0x208ed0 ∨ next x = 0x208eb6 := by
      unfold next
      repeat' split
      all_goals first | exact .inl rfl | exact .inr rfl
    exact options.resolve_left down
  refine ⟨n+57,by omega,cert.bind ?_⟩
  intro y out
  apply (MacCompare.run (out.pc.trans passed)
    ((out.regs 4 (by decide) (by decide)).trans sp)
    ((out.regs 5 (by decide) (by decide)).trans bp) (by rw [out.ram]; exact mac seen)).weaken
  intro z post
  refine ⟨post.ip.trans ?_,post.sp,post.bp,?_,?_⟩
  · rw [destination,ite_eq_right down]
  · exact (out.regs.mono (by simp)).trans post.keep
  · rw [post.mem,out.ram]
    exact MacCompare.stackFrame _

structure Exit (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = destination (view b)
  sp : c.cpu.GPR[4] = 0x123fe90
  bp : c.cpu.GPR[5] = 0x123ffd0
  regs : KeepsRegs [0,1,2,4,5,6,7,8] b.cpu.GPR c.cpu.GPR
  frame : Frame (fun p => Resume.StableByte w p ∧ ¬ Window 0x123fe80 16 p)
    b.cpu.external c.cpu.external

theorem Exit.route (h : Exit w e b c) :
    c.cpu.RIP = 0x208ed0 ∨ (c.cpu.RIP = 0x208f24 ∧ b.cpu.GPR[0].setWidth 32 ≠ 0) := by
  rw [h.pc,destination]
  split
  · exact Or.inl rfl
  next up =>
    refine .inr ⟨rfl,fun zero => up ?_⟩
    have zero' : (view b).regs[0].setWidth 32 = 0 := zero
    rw [next,ite_eq_left zero']

end Kernel.Proofs.Direct.NicExec.Attributes
