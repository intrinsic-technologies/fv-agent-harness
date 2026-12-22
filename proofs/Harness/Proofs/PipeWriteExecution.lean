import Harness.Proofs.PipeCallReceipt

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

theorem Body.asWrite (s : Body r (k+n) (k+l) root 0x202856 ret d true addr asked 14 (stride d))
    (w : Window r k n d) (pos : asked ≠ 0) (fit : used r (k+n) d + amount asked ≤ 4096) :
    WriteCall r k l root d (amount asked) := by
  have eq : (slot r k l d).buffer.used = used r (k+n) d := s.over.frame.used d
  exact ⟨w.over s.over,by rw [eq]; exact fit,amount_positive pos,s.dest,s.cap,s.ref,s.room⟩

def logSend (u len : Nat) := u+4+6+7*len+1

structure Sent (r : KernelRun) (k n u : Nat) (root ret high : Word)
    (d : Harness.Pipe) (len : Nat) : Prop where
  bytes : HoldsBytes (r.state (k+n)).cpu.external high (written r k (logSend u len) d)
  size : (written r k (logSend u len) d).length = len
  result : Receipt r k n (logSend u len) (logSend u len+6) root ret (num len) d
    (.send d (written r k (logSend u len) d))

theorem Sent.exactBytes {data : Bytes} (h : Sent r k n u root ret high d len)
    (src : HoldsBytes (r.state (k+n)).cpu.external high data) (size : data.length = len) :
    Receipt r k n (logSend u len) (logSend u len+6) root ret (num len) d (.send d data) :=
  h.bytes.unique src (h.size.trans size.symm) ▸ h.result

theorem Body.send (s : Body r (k+n) (k+l) root 0x202856 ret d true addr asked 14 (stride d))
    (o : Ordinary r) (w : Window r k n d) (pos : asked ≠ 0)
    (fit : used r (k+n) d + amount asked ≤ 4096)
    (copy : AtCall r (k+l+3) root 0x205970 0x202863 (reg (stage r (k+l)) 4 - 8)
        (process d true) 0x629980 addr (num (amount asked)) →
      FromReturn r (k+l+3) (k+u) root (reg (stage r (k+l)) 4 - 8) high (amount asked)) :
    (reg (stage r (k+u)) 0 = 0 → Sent r k n u root ret high d (amount asked)) ∧
    (reg (stage r (k+u)) 0 ≠ 0 →
      Receipt r k n (u+3) (u+8) root ret 0xfffffffffffffff2 d .idle) := by
  have a := s.asWrite w pos fit
  rw [←s.proc,←s.address] at copy
  obtain ⟨ok,bad⟩ := a.execute (u := u) (high := high) o copy
  have begin := s.over.order
  constructor
  · intro success
    have op := ok success
    have done := op.finish s.stack o
    have seg := UserSegment.write (u := u) (high := high) (fun _ => a) copy
      (fun _ => ⟨op.source,op.size⟩)
    rw [ite_eq_left success,ite_eq_left success] at seg
    refine ⟨op.source.move (fun x hi => (s.high.ram x hi).symm),op.size,
      done.unwind.restored,done.next,⟨l,by omega,op.occurred.order,s.over,.buffer seg⟩,
      .plain done.unwind.steps⟩
  · intro fault
    have op := bad fault
    have done := (op.finish s.stack o).1
    have seg := UserSegment.write (u := u) (high := high) (data := []) (fun _ => a) copy
      (fun z => False.elim (fault z))
    rw [ite_eq_right fault,ite_eq_right fault] at seg
    have strict := op.strict
    exact ⟨done.unwind.restored,done.next,⟨l,by omega,by omega,s.over,.buffer seg⟩,
      .plain done.unwind.steps⟩

end JobChannel.HTTPS.Agent.Low
