import Kernel.Proofs.ConsoleRunHypervisor
import Kernel.Proofs.ConsoleRunLeafPlan
import Kernel.Proofs.ConsoleRunWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i j k n : Nat} {b₀ b a c : PlatformState} {hv : Bool} {Q : View → Prop}

theorem Position.build (h : Position w e sig b₀ i b) (he : EnvValid c6iMetalLayout e)
    (cert : NicExec.GuardCert n (view b) Q)
    (keep : ∀ y, Q y → Frame BusArea b.cpu.external y.ram) :
    Resume.PlanCost e sig (Report.Check dest w e sig b₀) n i b (Followed w e sig b₀ i b Q) :=
  (h.follow (dest := dest) he cert keep).map fun _ _ _ _ _ step => .inl step

namespace Leaf

structure Prepared (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (b : PlatformState) (j : Nat) (a : PlatformState) : Prop where
  pos : Position w e sig b₀ j a
  le : i ≤ j
  silent : Silent (obsWith e sig b₀) i j
  frame : Frame (Wait.Outside w) b.cpu.external a.cpu.external
  saved : Wait.Saved 0x20a162 (view b).regs[3] a.cpu.external
  pc : a.cpu.RIP = 0x208aec
  sp : (view a).regs[4] = 0x123fd30
  ax : a.cpu.GPR[0].setWidth 32 = 1
  keep : KeepsRegs [0,4] (view b).regs (view a).regs

theorem prepare (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (ip : (view b).pc = 0x20a15d) (sp : (view b).regs[4] = 0x123fd40) :
    Resume.PlanCost e sig (Report.Check dest w e sig b₀) 3 i b (Prepared w e sig b₀ i b) := by
  have p := pos.build (dest := dest) he (enter ip sp) (by
    intro y hy
    rw [hy.ram]
    exact (Wait.save_frame _ _ _).mono Wait.bus_outside)
  apply p.weaken
  intro j a h
  obtain ⟨y,hy,mt,fr⟩ := h.final
  rw [hy.ram] at fr
  have stack := (Wait.save_read _ _ _).frame (fr.mono (Wait.stack_stable pos.ready.cpu.world))
  refine ⟨h.pos,h.le,h.silent,?_,stack,mt.pc.trans hy.pc,?_,?_,?_⟩
  · exact ((Wait.save_frame _ _ _).mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  · rw [mt.regs,hy.sp]
  · change (view a).regs[0].setWidth 32 = 1
    rw [mt.regs,hy.ax]
  · rw [mt.regs]; exact hy.keep

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (hv : Bool) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  pos : Position w e sig b₀ j c
  le : i ≤ j
  silent : Silent (obsWith e sig b₀) i j
  frame : Frame (Wait.Outside w) b.cpu.external c.cpu.external
  pc : (view c).pc = 0x20a162
  sp : (view c).regs[4] = 0x123fd40
  bx : (view c).regs[3] = (view b).regs[3]
  ax : (view c).regs[0] = if hv then 1 else 0
  keep : KeepsRegs [0,1,2,3,4] (view b).regs (view c).regs

theorem Result.keeps (h : Result w e sig b₀ hv j a k c) :
    KeepsRegs [0,1,2,3] (view a).regs (view c).regs := by
  obtain ⟨r,_,regs⟩ := h.regs
  change KeepsRegs [0,1,2,3] a.cpu.GPR c.cpu.GPR
  rw [regs]
  intro u hu ne
  simp at ne
  simp (disch := omega) [answer]

theorem finish (he : EnvValid c6iMetalLayout e) (before : Prepared w e sig b₀ i b j a)
    (read : Result w e sig b₀ hv j a k c) :
    Resume.PlanCost e sig (Report.Check dest w e sig b₀) 4 k c (Returned w e sig b₀ hv i b) := by
  have keep := read.keeps
  have sp := (keep 4 (by decide) (by decide)).trans before.sp
  obtain ⟨r,bit,eq⟩ := read.regs
  have cx : (view c).regs[1] = r.2.2.1.setWidth 64 := by
    change c.cpu.GPR[1] = _
    rw [eq]
    simp [answer]
  have saved := before.saved.frame (read.frame.mono (Wait.stack_stable before.pos.ready.cpu.world))
  have p := read.pos.build (dest := dest) he (leave read.pc sp saved cx) (by
    intro y hy
    rw [hy.ram]
    exact Frame.refl _)
  apply p.weaken
  intro l d h
  have fr := h.unchanged (fun _ hy => hy.ram)
  obtain ⟨y,hy,mt,_⟩ := h.final
  refine ⟨h.pos,Nat.le_trans before.le (Nat.le_trans read.le h.le),
    before.silent.trans (read.silent.trans h.silent),
    before.frame.trans ((read.frame.trans fr).mono fun _ hp => hp.1),mt.pc.trans hy.pc,?_,?_,?_,?_⟩
  · rw [mt.regs,hy.sp]
  · rw [mt.regs,hy.saved]
  · rw [mt.regs,hy.ax,bit]
  · rw [mt.regs]
    exact (before.keep.mono (by simp)).trans
      ((keep.mono (by simp)).trans (hy.keep.mono (by simp)))

theorem invoke (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (ip : (view b).pc = 0x20a15d) (sp : (view b).regs[4] = 0x123fd40)
    (hyper : Hypervisor e hv) :
    Resume.PlanCost e sig (Report.Check dest w e sig b₀) 8 i b (Returned w e sig b₀ hv i b) :=
  (prepare (dest := dest) he pos ip sp).bind (m := 5) fun start =>
    (plan (dest := dest) he start.pos start.pc start.ax hyper).bind (m := 4) fun read =>
      finish he start read

end Leaf
end Kernel.Proofs.Direct.Console
