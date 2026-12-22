import Harness.Proofs.PipeNoCopyPaths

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

def emptyResult (writer : Bool) : Word := if writer then parked else 0

theorem Body.empty (s : Body r k l root 0x202704 ret d false addr asked 13 (stride d))
    (o : Ordinary r) :
    Quiet r k (l+13) root ret (emptyResult (sampleAt r k d).buffer.writer) := by
  have a := clearResult o s.dest (by constructor; decide; decide; kernel_rfl)
  have link := s.wire.plain a.below
  obtain ⟨b,flag⟩ := peerGone o a.dest (.base 13 (.d32 0x212968)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (l+1)) 13 + 0x212968 = base d + 8
        rw [a.other 13 (by decide),s.ref]; cases d <;> rfl) link.peer
  change cc (stage r (l+2)) 4 = !(sample (r.state (l+1)).cpu.external d).buffer.writer at flag
  rw [writerEq (s.over.trans (.plain a.still)).frame] at flag
  have cond : cc (stage r (l+2)) 5 = (sampleAt r k d).buffer.writer := by
    rw [cc,condHolds_5,←condHolds_4,←cc,flag,Bool.not_not]; rfl
  have c := setStatus o b.dest
  have f := scale o c.dest
  have z : Retained r (l+4) root 0x202686 := jump32 o f.dest 0xffffff6c (by constructor; decide; decide; kernel_rfl) (by decide)
  have pos : reg (stage r (l+5)) 4 = reg (stage r l) 4 := by
    rw [z.regs,f.other 4 (by decide),c.other 4 (by decide),b.regs,a.other 4 (by decide)]
  have go := (a.still.trans b.still).trans (c.still.trans (f.still.trans z.still))
  have done := (s.toPath.step go z.dest pos (by intro e; cases e)).readExit o
  have value : reg (stage r (l+5)) 0 = emptyResult (sampleAt r k d).buffer.writer := by
    rw [z.regs,f.val,c.val,cond,b.regs,a.val,BitVec.xor_self]
    cases (sampleAt r k d).buffer.writer <;> rfl
  rw [value] at done
  exact done

theorem Syscall.readType (s : Syscall r k root ret d false addr asked) (o : Ordinary r) :
    Body r k (k+32) root 0x2025a9 ret d false addr asked 12 (openAt d false) :=
  (s.select o).readType o

theorem Syscall.zeroRead (s : Syscall r k root ret d false addr 0) (o : Ordinary r) :
    Quiet r k (k+44) root ret 0 := by
  have a := (s.readType o).readCount o
  rw [ite_eq_left rfl] at a
  exact a.toPath.readZero o

theorem Syscall.inspectRead (s : Syscall r k root ret d false addr asked) (o : Ordinary r)
    (pos : asked ≠ 0) (space : Area (r.state k).cpu.external d)
    (bound : used r k d ≤ 4096) :
    Body r k (k+39) root (if used r k d = 0 then 0x202704 else 0x2025ce)
      ret d false addr asked 13 (stride d) ∧ reg (stage r (k+39)) 0 = num (used r k d) := by
  have a := (s.readType o).readCount o
  rw [ite_eq_right pos] at a
  exact (a.readRing o).occupancy o space bound

theorem Syscall.emptyRead (s : Syscall r k root ret d false addr asked) (o : Ordinary r)
    (pos : asked ≠ 0) (area : Area (r.state k).cpu.external d) (empty : used r k d = 0) :
    Quiet r k (k+52) root ret (emptyResult (sampleAt r k d).buffer.writer) := by
  have a := (s.inspectRead o pos area (by omega)).1
  rw [ite_eq_left empty] at a
  exact a.empty o

theorem Syscall.positiveRead (s : Syscall r k root ret d false addr asked) (o : Ordinary r)
    (pos : asked ≠ 0) (area : Area (r.state k).cpu.external d)
    (nonempty : used r k d ≠ 0) (bound : used r k d ≤ 4096) :
    MinRead r k (k+41) root ret d addr asked := by
  obtain ⟨a,count⟩ := s.inspectRead o pos area bound
  rw [ite_eq_right nonempty] at a
  exact a.minRead o bound count

theorem Syscall.inspectWrite (s : Syscall r k root ret d true addr asked) (o : Ordinary r) :
    Body r k (k+31) root (if (sampleAt r k d).buffer.reader then 0x2027b4 else 0x202849)
      ret d true addr asked 14 (stride d) := ((s.select o).writeType o).writeRing o

theorem Syscall.retired (s : Syscall r k root ret d true addr asked) (o : Ordinary r)
    (lost : (sampleAt r k d).buffer.reader = false) :
    Quiet r k (k+37) root ret broken := by
  have a := s.inspectWrite o
  rw [lost,ite_eq_right (by decide)] at a
  exact a.toPath.noReader o

theorem Syscall.zeroWrite (s : Syscall r k root ret d true addr 0) (o : Ordinary r)
    (peer : (sampleAt r k d).buffer.reader = true) :
    Quiet r k (k+39) root ret 0 := by
  have a := s.inspectWrite o
  rw [ite_eq_left peer] at a
  have b := a.writeCount o
  rw [ite_eq_left rfl] at b
  exact b.toPath.writeZero o

theorem Syscall.inspectSpace (s : Syscall r k root ret d true addr asked) (o : Ordinary r)
    (peer : (sampleAt r k d).buffer.reader = true) (pos : asked ≠ 0)
    (space : Area (r.state k).cpu.external d) (bound : used r k d ≤ 4096) :
    Body r k (k+37) root (if used r k d + amount asked ≤ 4096 then 0x202856 else 0x2027d2)
      ret d true addr asked 14 (stride d) := by
  have a := s.inspectWrite o
  rw [ite_eq_left peer] at a
  have b := a.writeCount o
  rw [ite_eq_right pos] at b
  exact b.capacity o space bound

theorem Syscall.full (s : Syscall r k root ret d true addr asked) (o : Ordinary r)
    (peer : (sampleAt r k d).buffer.reader = true)
    (space : Area (r.state k).cpu.external d) (bound : used r k d ≤ 4096)
    (short : 4096 < used r k d + amount asked) :
    Quiet r k (k+43) root ret parked := by
  have pos : asked ≠ 0 := by rintro rfl; rw [show amount 0 = 0 by decide] at short; omega
  have a := s.inspectSpace o peer pos space bound
  rw [ite_eq_right (Nat.not_le_of_lt short)] at a
  exact a.toPath.noRoom o

theorem Syscall.positiveWrite (s : Syscall r k root ret d true addr asked) (o : Ordinary r)
    (peer : (sampleAt r k d).buffer.reader = true) (pos : asked ≠ 0)
    (space : Area (r.state k).cpu.external d) (fit : used r k d + amount asked ≤ 4096) :
    Body r k (k+37) root 0x202856 ret d true addr asked 14 (stride d) := by
  have a := s.inspectSpace o peer pos space (by omega)
  rw [ite_eq_left fit] at a
  exact a

end JobChannel.HTTPS.Agent.Low
