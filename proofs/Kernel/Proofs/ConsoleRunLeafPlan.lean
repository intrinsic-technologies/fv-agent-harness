import Kernel.Proofs.ConsoleRunLeafIssue
import Kernel.Proofs.ConsoleRunController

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
  {i j k : Nat} {b₀ b a c : PlatformState} {o : StepObs} {hv : Bool} {r : Cpuid.Registers}

def Report.Check (dest : Destination) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) : Direct.Check :=
  fun k a c o => ReportStep dest w e sig b₀ k a c o ∨ ∃ r, Leaf.Retired w e sig k a c o r

namespace Leaf

theorem Retired.kept (h : Retired w e sig k a c o r) :
    Frame (Resume.StableByte w) a.cpu.external c.cpu.external ∧ c.cpu.CR3 = a.cpu.CR3 := by
  obtain ⟨t,issued,svc⟩ := h.witness.service
  have same : t.external.ram = (raiseSignal (sig k) a).cpu.external := issued.ram
  have root : t.CR3 = (raiseSignal (sig k) a).cpu.CR3 := congrArg (·.CR3) issued.raw.fixed
  have frame := svc.frame
  rw [same,(raised_fields (sig k) a).2.2.2.2.1] at frame
  refine ⟨frame.mono (fun _ hp => hp.2),?_⟩
  rw [svc.cpu]
  exact root.trans (raised_fields (sig k) a).2.2.2.2.2.2.2.1

structure Result (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (hv : Bool) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  pos : Position w e sig b₀ j c
  le : i ≤ j
  silent : Silent (obsWith e sig b₀) i j
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  pc : c.cpu.RIP = 0x208aee
  regs : ∃ r : Cpuid.Registers, r.2.2.1.getLsbD 31 = hv ∧ c.cpu.GPR = answer b.cpu.GPR r

theorem Retired.result (h : Retired w e sig k a c o r) (post : Live.Ready w e c)
    (bit : r.2.2.1.getLsbD 31 = hv) (d : Delayed w e sig i b k a)
    (start : Position w e sig b₀ i b) : Result w e sig b₀ hv i b (k+1) c := by
  have tr := Live.AtTrace.ofSpan d.path h.witness.edge start.atIndex start.covered start.index start.clock
  obtain ⟨lo,silent⟩ := Silent.ofSpan d.path start.atIndex start.covered
    (fun _ pause => pause.tracked.uart)
  have prior := start.prior.through (n := k) (by
    intro j hj lt
    rw [((d.path.traced start.atIndex start.covered).2.2 j hj lt).ring]
    decide)
  have ring : a.cpu.CPL = 0 := d.ready.cpu.core.priv
  have mapped : Mapped (input e c) := d.map.keep d.ready.cpu.world h.kept.2 h.kept.1
  have out : (obsWith e sig b₀ k).uartWrites = [] := tr.observed ▸ h.witness.tracked.uart
  refine ⟨⟨post,mapped,tr.coveredNext,tr.stateNext.symm,tr.indexNext,tr.clockNext,
    prior.succ (tr.state ▸ ring)⟩,Nat.le.step lo,silent.trans (.single out),
    d.stable.trans h.kept.1,?_,r,bit,?_⟩
  · have pc : c.cpu.RIP = a.cpu.RIP + 2 := h.witness.result.pc
    rw [pc,h.witness.ip]
    rfl
  · have regs : a.cpu.GPR = b.cpu.GPR := d.matchView.regs
    rw [← regs]
    exact h.witness.result.regs

theorem plan (he : EnvValid c6iMetalLayout e) (start : Position w e sig b₀ i b)
    (ip : b.cpu.RIP = 0x208aec) (leaf : b.cpu.GPR[0].setWidth 32 = 1)
    (hyper : Hypervisor e hv) :
    Resume.PlanCost e sig (Report.Check dest w e sig b₀) 1 i b
      (Result w e sig b₀ hv i b) := by
  refine Live.single (G := Resume.Eligible sig) (I := Delayed w e sig i b)
    ⟨.zero _ _,start.ready,start.map,.refl _,.refl _⟩ ?_ ?_
  · intro k a _ _ d blocked
    have raised := d.ready.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have ax : (view a).regs[0].setWidth 32 = 1 := by rw [d.matchView.regs]; exact leaf
    obtain ⟨c,o,r,h,bit,post,carry⟩ := measure d.ready (d.matchView.pc.trans ip) ax hyper clear
    exact ⟨c,o,h.witness.edge,.inr ⟨r,h⟩,h.result post bit d start,carry⟩
  · intro k a _ _ d go
    have ha := d.ready
    have pc : a.cpu.RIP = 0x208aec := d.matchView.pc.trans ip
    have text : inText a.cpu.RIP := pc.symm ▸ bytes.1
    obtain ⟨x,c,o,v,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context text
      ha.precise ha.dma ha.bar go
    have left : Report.Check dest w e sig b₀ k a x o := .inl (.inr (.inl (.enter ha trip)))
    have right : Report.Check dest w e sig b₀ (k+1) x c v := .inl (.inr (.inl (.leave ha trip)))
    exact ⟨_,c,trip.trip.detour left right,d.resume trip,trip.consumes⟩

end Leaf
end Kernel.Proofs.Direct.Console
