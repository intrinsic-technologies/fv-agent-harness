import Harness.Proofs.PipeReadCommit

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

theorem readCountPtrCode : Slice 0x2025fe [0x4d,0x8d,0xa5,0x70,0x29,0x21,0x00] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem readCountPtr (o : Ordinary r) (h : Reached r k root 0x2025fe) :
    Changed r k root 0x202605 12 (reg (stage r k) 13 + 0x212970) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202605
    (lea_r64_effect_step 0x2025fe 0x4d (by decide) 4 (.base 13 (.d32 0x212970)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x2025fe 0x4d (by decide) 4 (.base 13 (.d32 0x212970)) (by decide) rfl rfl)
    h.pc readCountPtrCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

end JobChannel.HTTPS.Agent.Low

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}
variable {len : Nat}

structure ReadEntry (r : KernelRun) (k n : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop
    extends Window r k n d where
  ready : len ≤ (slot r k n d).buffer.used
  pos : 0 < len
  dest : Reached r (k+n) root 0x2025fe
  count : reg (stage r (k+n)) 3 = num len
  ring : reg (stage r (k+n)) 13 = stride d

structure Staged (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop
    extends Window r k t d where
  prior : Waits r k n t
  dest : Reached r (k+t) root 0x202630
  addr : reg (stage r (k+t)) 12 = base d + 16
  count : reg (stage r (k+t)) 3 = num len
  fixed : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 12 → reg (stage r (k+t)) j = reg (stage r (k+n)) j
  used : (slot r k t d).buffer.used = (slot r k n d).buffer.used
  cells : ∀ i < chunkMax, (slot r k t d).buffer.atIndex i =
    (slot r k n d).buffer.atIndex i
  frame : Shelter r (k+n) (k+t)
  bytes : block r (k+t) len = (current r k n d).peek len

theorem ReadEntry.staged (s : ReadEntry r k n root d len) (o : Ordinary r) :
    Staged r k n (n+4+7*len) root d len := by
  have ptr := Low.readCountPtr o s.dest
  have a := s.toWindow.move (t := n+1) ptr.still
  have ready : ReadReady r k (n+1) root d len :=
    ⟨a,Nat.le_trans s.ready (Nat.le_of_eq (ptr.below.used d).symm),s.pos,ptr.dest,
      (ptr.other 3 (by decide)).trans s.count,(ptr.other 13 (by decide)).trans s.ring⟩
  obtain ⟨load,start⟩ := ready.load o
  have step : Low.Still r (k+n) (k+(n+4)) := ptr.still.trans load
  have gap := Waits.plain (l := n+4) s.frames step
  obtain ⟨done,dest,eq⟩ := start.complete o
  have wait := gap.trans done.wait
  have head := s.sync.move wait (done.head.trans (step.frame.head d))
  have fixed (j : BitVec 5) (e0 : j ≠ 0) (e1 : j ≠ 1) (e2 : j ≠ 2) :
      reg (stage r (k+(n+4+7*len))) j = reg (stage r (k+n+1)) j := by
    have get := Low.readHeadIn o ready.dest
      (by rw [ready.ring,Low.headerAt]) ready.area.stage.head.toBacked
    have zero := Low.zeroReceive o get.dest
    have pad := Low.padRead o zero.dest
    exact (done.other j e1 e2).trans ((pad.regs j).trans
      ((zero.other j e1).trans (get.other j e0)))
  refine ⟨⟨wait.frames,wait.live s.live,head,done.area⟩,wait,dest,?_,done.count,?_,
    done.used.trans (step.frame.used d),fun i hi =>
      (done.cells i hi).trans (step.frame.cell d hi),(Shelter.plain step).trans done.frame,?_⟩
  · exact (fixed 12 (by decide) (by decide) (by decide)).trans
      (ptr.val.trans ((congrArg (· + (0x212970 : Word)) s.ring).trans (Low.countAt d)))
  · exact fun j e0 e1 e2 e12 => (fixed j e0 e1 e2).trans (ptr.other j e12)
  · exact eq.trans (gap.peek (d := d) (fun _ lt => step.frame.cell d lt) _)

end JobChannel.HTTPS.Agent.Pipes
