import Harness.Proofs.PipeDescriptorLookup
import Harness.Proofs.PipePrologue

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

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}
variable {addr asked : Word}

def sysPC (wr : Bool) := site wr 0x202520 0x202720
def pushes (wr : Bool) : Nat := if wr then 3 else 7

structure Syscall (r : KernelRun) (k : Nat) (root ret : Word) (d : Harness.Pipe)
    (wr : Bool) (addr asked : Word) : Prop extends Entering r k root (sysPC wr) ret (12+pushes wr) where
  wire : Mapped (r.state k).cpu.external d wr
  proc : reg (stage r k) 7 = process d wr
  handle : reg (stage r k) 6 = num (fd d wr).val
  address : reg (stage r k) 2 = addr
  count : reg (stage r k) 1 = asked

structure Path (r : KernelRun) (k l : Nat) (root q ret : Word) (d : Harness.Pipe)
    (wr : Bool) : Prop where
  dest : Reached r l root q
  over : Over r k l
  high : Held r k l
  stack : Returning r k l wr ret
  space : Space (r.state l).cpu.external (reg (stage r l) 4) 12
  wire : Mapped (r.state l).cpu.external d wr

theorem Path.step (a : Path r k l root p ret d wr) (go : Still r l u)
    (dest : Reached r u root q) (sp : reg (stage r u) 4 = reg (stage r l) 4)
    (keep : wr = true → Upper r l u) : Path r k u root q ret d wr := by
  refine ⟨dest,a.over.trans (.plain go),go.high.trans a.high,
    a.stack.keep ⟨.plain go.frame,sp⟩ keep,?_,a.wire.plain go.frame⟩
  rw [sp]
  exact a.space.move fun _ c => c.transport go.frame

theorem Path.room (a : Path r k l root p ret d wr) :
    Cell (r.state l).cpu.external (reg (stage r l) 4 - 8) := a.space.fst

structure Selected (r : KernelRun) (k l : Nat) (root ret : Word) (d : Harness.Pipe)
    (wr : Bool) (addr asked : Word) : Prop
    extends Path r k l root (site wr 0x202589 0x202782) ret d wr where
  proc : reg (stage r l) 7 = process d wr
  address : reg (stage r l) 2 = addr
  count : reg (stage r l) 1 = asked
  cap : reg (stage r l) 3 = num (amount asked)
  file : reg (stage r l) (fileReg wr) = openAt d wr

theorem Syscall.select (s : Syscall r k root ret d wr addr asked) (o : Ordinary r) :
    Selected r k (k+pushes wr+18) root ret d wr addr asked := by
  have a : Prepared r k (k+pushes wr+2) root (site wr 0x202535 0x20272e) ret wr 12 := by
    cases wr
    · exact readStart (depth := 12) o s.toEntering
    · exact writeStart (depth := 12) o s.toEntering
  have view := s.wire.over a.over.frame
  have first := find o a.dest view
    ((a.regs 7 (by decide) (by decide) (by decide)).trans s.proc)
    ((a.regs 6 (by decide) (by decide) (by decide)).trans s.handle)
  have link := locate o first
  obtain ⟨dest,cap,count,keep⟩ := sizeBound o link.dest
  have go := link.still.trans cap
  have path : Path r k (k+pushes wr+2) root (site wr 0x202535 0x20272e) ret d wr :=
    ⟨a.dest,a.over,a.high,a.stack,a.space,view⟩
  have pre (j : BitVec 5) (n0 : j ≠ 0) (n6 : j ≠ 6) (n8 : j ≠ 8) (nf : j ≠ fileReg wr) :
      reg (stage r (k+pushes wr+15)) j = reg (stage r (k+pushes wr+2)) j :=
    link.saved j n0 n6 n8 nf
  have fixed (j : BitVec 5) (n0 : j ≠ 0) (n3 : j ≠ 3) (n6 : j ≠ 6)
      (n8 : j ≠ 8) (nf : j ≠ fileReg wr) :
      reg (stage r (k+pushes wr+18)) j = reg (stage r (k+pushes wr+2)) j :=
    (keep j n3).trans (pre j n0 n6 n8 nf)
  have hold : wr = true → Upper r (k+pushes wr+2) (k+pushes wr+18) := by
    intro eq j hj
    obtain ⟨a0,a3,a6,a8,af⟩ :=
      (by decide +kernel : ∀ j : BitVec 5, upper j →
        j ≠ 0 ∧ j ≠ 3 ∧ j ≠ 6 ∧ j ≠ 8 ∧ j ≠ fileReg true) j hj
    exact fixed j a0 a3 a6 a8 (by rw [eq]; exact af)
  have one := (pre 1 (by decide) (by decide) (by decide) (by cases wr <;> decide)).trans
    ((a.regs 1 (by decide) (by decide) (by decide)).trans s.count)
  refine ⟨path.step go dest (fixed 4 (by decide) (by decide) (by decide) (by decide)
      (by cases wr <;> decide)) hold,?_,?_,(keep 1 (by decide)).trans one,?_,
    (keep _ (by cases wr <;> decide)).trans link.addr⟩
  · exact (fixed 7 (by decide) (by decide) (by decide) (by decide)
      (by cases wr <;> decide)).trans
        ((a.regs 7 (by decide) (by decide) (by decide)).trans s.proc)
  · exact (fixed 2 (by decide) (by decide) (by decide) (by decide)
      (by cases wr <;> decide)).trans
        ((a.regs 2 (by decide) (by decide) (by decide)).trans s.address)
  · exact count.trans (congrArg (fun u => num (amount u)) one)

end JobChannel.HTTPS.Agent.Low
