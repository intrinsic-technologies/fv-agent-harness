import Kernel.Proofs.ConsoleRunLastXor
import Kernel.Proofs.EntryRestoreHandoffPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep NicExec
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b a c : PlatformState} {i j k : Nat}

structure Cleaned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  clear : ¬ Resume.Pending c
  timing : Wipe.Timing sig i (Resume.Pending b) 9 j
  pc : c.cpu.RIP = 0x208c49
  regs : c.cpu.GPR = Borrow.wiped b.cpu.GPR
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  last : ∃ k a o, j = k+1 ∧ Span e sig (Guarded w e sig) i b k a ∧
    Live.Witness w e sig 0x208c47 (Form.xor32 0xc0) k a c o ∧
    c.cpu.RFLAGS = (Borrow.wipeFlags (lastAF e sig k a)).store (clearStatusFlags b.cpu.RFLAGS)

theorem cleaned (first : Handoff.Timed w e sig 8 i b (BeforeLast (view b)) k a)
    (last : Last w e sig k a j c) : Cleaned w e sig i b j c := by
  have fr := first.frame (fun _ out => out.ram)
  obtain ⟨y,out,mt,_⟩ := first.final
  obtain ⟨l,d,o,_,stop,path,matched,wit⟩ := last.retired
  have control : clearStatusFlags a.cpu.RFLAGS = clearStatusFlags b.cpu.RFLAGS :=
    (congrArg clearStatusFlags mt.flags).trans out.control
  obtain ⟨pc,regs,flags⟩ := lastEffect wit matched
  have eq : a.cpu.GPR = y.regs := mt.regs
  refine ⟨last.ready,last.clear,first.timing.append last.timing (by decide) (first.clear (by decide)),
    pc,?_,fr.trans last.frame,l,d,o,stop,first.path.trans (path.map fun _ _ _ _ _ g => g.1),
    wit,?_⟩
  · rw [regs,eq]; exact out.regs
  · rw [flags,control]

theorem Cleaned.flags (h : Cleaned w e sig i b j c)
    (start : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i) :
    c.cpu.RFLAGS = (Borrow.wipeFlags
      (lastAF e sig (j-1) (traceWith e sig b₀ (j-1)))).store (clearStatusFlags b.cpu.RFLAGS) := by
  obtain ⟨k,a,_,stop,path,_,eq⟩ := h.last
  rw [show j-1 = k by omega,(path.traced start cov).2.1]
  exact eq

theorem Cleaned.quiet (h : Cleaned w e sig i b j c) : Span e sig (Quiet w e sig) i b j c := by
  obtain ⟨k,a,o,rfl,path,wit,_⟩ := h.last
  exact (path.map (Q := Quiet w e sig) (fun _ _ _ _ _ q => q.1)).snoc wit.edge
    (.issue Borrow.ip208c47 wit)

theorem clearPlan (he : EnvValid c6iMetalLayout e) (pre : Live.Ready w e b)
    (ip : b.cpu.RIP = 0x208c33) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 9 i b (Cleaned w e sig i b) := by
  have cert := PC.Checked.Console.Payload.clearEight (x := view b) ip
  apply (Handoff.followPC (sig := sig) (i := i) he pre cert).bind (m := 1)
  intro k a first
  obtain ⟨y,out,mt,_⟩ := first.final
  have last := lastPlan (sig := sig) (i := k) he first.ready (mt.pc.trans out.pc)
  exact last.weaken fun post => cleaned first post

end Kernel.Proofs.Direct.Console.Payload
