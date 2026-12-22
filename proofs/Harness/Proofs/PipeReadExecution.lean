import Harness.Proofs.PipeWriteExecution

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
variable {high : Word} {len : Nat} {response : Word}

theorem Checked.asRead
    (s : Checked r (k+n) (k+l) root 0x2025fe ret d addr asked)
    (w : Window r k n d) (pos : asked ≠ 0) (live : used r (k+n) d ≠ 0) :
    ReadCall r k l root d (takeCount r (k+n) d asked) := by
  have eq : (slot r k l d).buffer.used = used r (k+n) d := s.over.frame.used d
  refine ⟨⟨w.over s.over,?_,?_,s.dest,s.count,s.ring⟩,s.room⟩
  · rw [eq]; exact Nat.min_le_left _ _
  · have := amount_positive pos
    unfold takeCount
    omega

structure Received (r : KernelRun) (k n u : Nat) (root ret high : Word)
    (d : Harness.Pipe) (len : Nat) : Prop where
  bytes : HoldsBytes (r.state (k+(u+19))).cpu.external high ((Pipes.current r k n d).peek len)
  result : Receipt r k n (u+7) (u+19) root ret (num len) d (.take d ((Pipes.current r k n d).peek len))

def toAt (l len : Nat) := l+4+7*len

theorem Checked.receive
    (s : Checked r (k+n) (k+l) root 0x2025fe ret d addr asked)
    (o : Ordinary r) (w : Window r k n d) (pos : asked ≠ 0)
    (live : used r (k+n) d ≠ 0)
    (copy : let size := takeCount r (k+n) d asked
      Staged r k l (toAt l size) root d size →
        AtCall r (k+toAt l size+5) root 0x205b90 0x202643 (reg (stage r (k+l)) 4 - 8)
          (process d false) addr 0x629980 (num size) →
        ToReturn r (k+toAt l size+5) (k+u) root (reg (stage r (k+l)) 4 - 8) high size) :
    (reg (stage r (k+u)) 0 = 0 → Received r k n u root ret high d (takeCount r (k+n) d asked)) ∧
    (reg (stage r (k+u)) 0 ≠ 0 →
      Receipt r k n (u+2) (u+11) root ret 0xfffffffffffffff2 d .idle) := by
  have a := s.asRead w pos live
  rw [←s.proc,←s.address] at copy
  obtain ⟨ok,bad⟩ := a.execute (u := u) (high := high) o copy
  have seg := UserSegment.read (u := u) (high := high) (fun _ => a) copy
  have begin := s.over.order
  constructor
  · intro success
    have op := ok success
    obtain ⟨done,bytes⟩ := op.finish s.stack o
    rw [ite_eq_left success,ite_eq_left success] at seg
    have prior := s.over.wait w.frames
    have peek := prior.peek (d := d) (fun _ hi => s.over.frame.cell d hi) (takeCount r (k+n) d asked)
    rw [peek] at bytes seg
    exact ⟨bytes,done.unwind.restored,done.next,
      ⟨l,by omega,op.occurred.order,s.over,.buffer seg⟩,.plain done.unwind.steps⟩
  · intro fault
    have op := bad fault
    have done := (op.readExit s.stack o).1
    rw [ite_eq_right fault,ite_eq_right fault] at seg
    have strict := op.strict
    exact ⟨done.unwind.restored,done.next,⟨l,by omega,by omega,s.over,.buffer seg⟩,
      .plain done.unwind.steps⟩

end JobChannel.HTTPS.Agent.Low
