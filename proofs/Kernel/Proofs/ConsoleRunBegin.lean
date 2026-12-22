import Kernel.Proofs.ConsoleRunBanner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b a c : PlatformState} {i j k : Nat} {hv : Bool}

def Preserved (w : InitialWorld) (p : Addr) : Prop := Resume.StableByte w p ∧ Protected p

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserved.outside (p : Addr) (h : Preserved w p) : Wait.Outside w p :=
  ⟨h.1,(Protected.kept (i := 0) (n := 0) (by decide) p h.2).1⟩

structure Queried (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (hv : Bool) (i : Nat) (b : PlatformState)
    (k : Nat) (c : PlatformState) : Prop where
  pos : Position w e sig b₀ k c
  le : i ≤ k
  silent : Silent (obsWith e sig b₀) i k
  pc : (view c).pc = 0x20a162
  sp : (view c).regs[4] = 0x123fd40
  bp : (view c).regs[5] = 0x123fe80
  bx : (view c).regs[3] = 0x123fd40
  ax : (view c).regs[0] = if hv then 1 else 0
  buf : Tx.Buffer 0 banner c.cpu.external
  saved : Saved (view b).regs c.cpu.external
  frame : Frame (Preserved w) b.cpu.external c.cpu.external

theorem queried (h : Followed w e sig b₀ i b (Beginning (view b)) j a)
    (out : Leaf.Returned w e sig b₀ hv j a k c) :
    Queried w e sig b₀ hv i b k c := by
  obtain ⟨y,hy,mt,fr⟩ := h.final
  have hw := h.pos.ready.cpu.world
  have data : Frame (Tx.Retained w) y.ram c.cpu.external :=
    (fr.mono fun _ hp => hp.1.1).trans (out.frame.mono fun _ hp => hp.1)
  refine ⟨out.pos,Nat.le_trans h.le out.le,h.silent.trans out.silent,out.pc,out.sp,?_,?_,
    out.ax,hy.buf.frame hw data,hy.saved.retained hw data,?_⟩
  · rw [out.keep 5 (by decide) (by decide),mt.regs,hy.bp]
  · rw [out.bx,mt.regs,hy.bx]
  · exact (hy.frame.mono fun _ hp => hp.2).trans
      ((fr.mono fun _ hp => hp.1).trans (out.frame.mono Preserved.outside))

theorem beginPlan (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (pc : (view b).pc = 0x20a130) (sp : (view b).regs[4] = 0x123fe88)
    (ret : memLoad b.cpu.external 0x123fe88 64 = 0x208f12) (hyper : Hypervisor e hv) :
    Resume.PlanCost e sig (Check dest w e sig b₀) (12 + (PrepCopy.Bus.cost banner.length+1) + 8)
      i b (Queried w e sig b₀ hv i b) := by
  have start := beginReport pc sp ret pos.ready.cpu.code
  apply (pos.build (dest := dest) he start (fun _ h => h.frame.mono Protected.bus)).bind (m := 8)
  intro j a h
  obtain ⟨y,hy,mt,_⟩ := h.final
  have rsp : (view a).regs[4] = 0x123fd40 := by rw [mt.regs,hy.sp]
  exact (Leaf.invoke he h.pos (mt.pc.trans hy.pc) rsp hyper).weaken (fun out => queried h out)

end Kernel.Proofs.Direct.Console.Report
