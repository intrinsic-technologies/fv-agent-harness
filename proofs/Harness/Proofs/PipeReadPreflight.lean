import Harness.Proofs.ProbeSite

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

structure Probe (r : KernelRun) (k l : Nat) (root : Word) (d : Harness.Pipe)
    (addr asked : Word) : Prop where
  input : AtCall r (l+6) root 0x205890 0x2025eb (reg (stage r l) 4 - 8)
    (process d false) addr (num (takeCount r k d asked)) 1
  caller : Above (r.state (l+6)).cpu.external (r.state l).cpu.external (reg (stage r l) 4)
  space : Space (r.state (l+6)).cpu.external (reg (stage r l) 4) 12
  proc : reg (stage r (l+6)) 15 = process d false
  address : reg (stage r (l+6)) 14 = addr
  count : reg (stage r (l+6)) 3 = num (takeCount r k d asked)
  ring : reg (stage r (l+6)) 13 = stride d
  over : Over r l (l+6)
  high : Held r l (l+6)

theorem MinRead.probe (s : MinRead r k l root ret d addr asked) (o : Ordinary r) :
    Probe r k l root d addr asked := by
  have a := checkProc o s.dest
  have b := checkBuffer o a.dest
  have c := checkVA o b.dest
  have f := checkLen o c.dest
  have g := checkMode o f.dest
  have prior : Still r l (l+5) :=
    ((a.still.trans b.still).trans c.still).trans (f.still.trans g.still)
  have ptr : reg (stage r (l+5)) 4 = reg (stage r l) 4 := by
    rw [g.other 4 (by decide),f.other 4 (by decide),c.other 4 (by decide),b.other 4 (by decide),
      a.other 4 (by decide)]
  have step : Pushed r (l+5) root 0x205890 (reg (stage r l) 4 - 8) 0x2025eb :=
    call o g.dest (by rw [ptr]) (s.room.transport prior.frame)
      0x32a5 (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨⟨step.dest,step.ptr,step.keep (s.room.transport prior.frame),step.top,?_,?_,?_,?_⟩,
    spillAway step prior,s.space.move (fun _ h => step.keep (h.transport prior.frame)),
    ?_,?_,?_,?_,(Over.plain prior).trans step.over,step.high.trans prior.high⟩
  · rw [step.regs 7 (by decide),g.other 7 (by decide),f.other 7 (by decide),
      c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide),s.proc]
  · rw [step.regs 6 (by decide),g.other 6 (by decide),f.other 6 (by decide),c.val,
      b.other 2 (by decide),a.other 2 (by decide),s.address]
  · rw [step.regs 2 (by decide),g.other 2 (by decide),f.val,c.other 3 (by decide),
      b.other 3 (by decide),a.other 3 (by decide),s.count]
  · rw [step.regs 1 (by decide),g.val]
  · rw [step.regs 15 (by decide),g.other 15 (by decide),f.other 15 (by decide),
      c.other 15 (by decide),b.other 15 (by decide),a.val,s.proc]
  · rw [step.regs 14 (by decide),g.other 14 (by decide),f.other 14 (by decide),
      c.other 14 (by decide),b.val,a.other 2 (by decide),s.address]
  · rw [step.regs 3 (by decide),g.other 3 (by decide),f.other 3 (by decide),
      c.other 3 (by decide),b.other 3 (by decide),a.other 3 (by decide),s.count]
  · rw [step.regs 13 (by decide),g.other 13 (by decide),f.other 13 (by decide),
      c.other 13 (by decide),b.other 13 (by decide),a.other 13 (by decide),s.ring]

structure ProbeReturn (r : KernelRun) (l u : Nat) (root sp : Word) : Prop
    extends Back r l u root 0x2025eb sp where
  over : Over r l u
  high : Held r l u
  cells : ∀ a, Cell (r.state l).cpu.external a → Cell (r.state u).cpu.external a

structure Checked (r : KernelRun) (k l : Nat) (root q ret : Word) (d : Harness.Pipe)
    (addr asked : Word) : Prop extends Path r k l root q ret d false where
  proc : reg (stage r l) 15 = process d false
  address : reg (stage r l) 14 = addr
  count : reg (stage r l) 3 = num (takeCount r k d asked)
  ring : reg (stage r l) 13 = stride d
  fault : reg (stage r l) 0 = 0xfffffffffffffff2

theorem MinRead.checked (s : MinRead r k l root ret d addr asked) (o : Ordinary r)
    (back : ProbeReturn r (l+6) u root (reg (stage r l) 4 - 8)) :
    Checked r k (u+4) root (checkTarget (reg (stage r u) 0)) ret d addr asked := by
  have a := s.probe o
  have b := checkResume o back.dest
  have prior := back.stack
  have ptr := back.ptr
  rw [BitVec.sub_add_cancel] at prior ptr
  have keep : Kept r l (u+4) := ⟨(a.caller.trans prior).trans (.plain b.still.frame),
    (b.regs 4 (by decide)).trans ptr⟩
  have saved : ∀ j, callee j → j ≠ 4 → reg (stage r (u+4)) j = reg (stage r (l+6)) j :=
    fun j hj ne => (b.regs j hj).trans (back.keep j hj ne)
  have through := (a.over.trans back.over).trans (.plain b.still)
  refine ⟨⟨b.dest,s.over.trans through,b.still.high.trans (back.high.trans (a.high.trans s.high)),
    s.stack.keep keep (by intro e; cases e),?_,s.wire.over through.frame⟩,
    (saved 15 (by decide) (by decide)).trans a.proc,
    (saved 14 (by decide) (by decide)).trans a.address,
    (saved 3 (by decide) (by decide)).trans a.count,
    (saved 13 (by decide) (by decide)).trans a.ring,b.fault⟩
  rw [keep.ptr]
  exact a.space.move fun _ c => (back.cells _ c).transport b.still.frame

theorem Checked.rejected (s : Checked r k l root 0x202686 ret d addr asked)
    (o : Ordinary r) : Quiet r k (l+8) root ret 0xfffffffffffffff2 := by
  have done := s.toPath.readExit o
  rw [s.fault] at done
  exact done

end JobChannel.HTTPS.Agent.Low
