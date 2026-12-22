import Harness.Proofs.PipeFileKind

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

variable {j : BitVec 5} {value : Word}

theorem Body.unchanged (s : Body r k l root p ret d wr addr asked j value)
    (run : Still r l u) (next : Reached r u root q)
    (regs : ∀ j, reg (stage r u) j = reg (stage r l) j) :
    Body r k u root q ret d wr addr asked j value :=
  ⟨s.toPath.step run next (regs 4) (fun _ j _ => regs j),
    (regs 7).trans s.proc,(regs 2).trans s.address,(regs 1).trans s.count,
    (regs 3).trans s.cap,(regs j).trans s.ref⟩

theorem Body.readCount (s : Body r k l root 0x2025a9 ret d false addr asked 12 (openAt d false))
    (o : Ordinary r) :
    Body r k (l+2) root (if asked = 0 then 0x202700 else 0x2025b2)
      ret d false addr asked 12 (openAt d false) := by
  obtain ⟨a,z⟩ := isEmpty1 o s.dest (by constructor; decide; decide; kernel_rfl)
  rw [s.count] at z
  have b := cond32 o a.dest 4 0x14e _ z (by constructor; decide; decide; kernel_rfl) (by decide)
  refine s.unchanged (a.still.trans b.still) ?_ (fun j => (b.regs j).trans (a.regs j))
  have dest := b.dest
  simp only [decide_eq_true_eq] at dest
  exact dest

theorem Body.readRing (s : Body r k l root 0x2025b2 ret d false addr asked 12 (openAt d false))
    (o : Ordinary r) :
    Body r k (l+2) root 0x2025be ret d false addr asked 13 (stride d) := by
  have a := loadField o s.dest 0 (.sib 12 none 0 (.d8 8)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r l) 12 + 8 = _; rw [s.ref]) s.wire.linkBytes
  have b := readStride o a.dest (by constructor; decide; decide; kernel_rfl)
  have keep (j : BitVec 5) (n0 : j ≠ 0) (n13 : j ≠ 13) :=
    (b.other j n13).trans (a.other j n0)
  refine ⟨s.toPath.step (a.still.trans b.still) b.dest
    (keep 4 (by decide) (by decide)) (by intro eq; cases eq),
    (keep 7 (by decide) (by decide)).trans s.proc,
    (keep 2 (by decide) (by decide)).trans s.address,
    (keep 1 (by decide) (by decide)).trans s.count,
    (keep 3 (by decide) (by decide)).trans s.cap,?_⟩
  erw [b.val,a.val,s.wire.channel]
  cases d <;> rfl

theorem readerEq (same : Static mem' mem) (d : Harness.Pipe) :
    (sample mem' d).buffer.reader = (sample mem d).buffer.reader := by
  have lo : (base d+4).toNat + 4 ≤ 0x1200000 := by cases d <;> decide
  exact congrArg (fun x : UInt32 => x != 0) (same.word lo)

theorem writerEq (same : Static mem' mem) (d : Harness.Pipe) :
    (sample mem' d).buffer.writer = (sample mem d).buffer.writer := by
  have lo : (base d+8).toNat + 4 ≤ 0x1200000 := by cases d <;> decide
  exact congrArg (fun x : UInt32 => x != 0) (same.word lo)

theorem Body.writeRing (s : Body r k l root 0x20279b ret d true addr asked 14 (openAt d true))
    (o : Ordinary r) :
    Body r k (l+4) root
      (if (sampleAt r k d).buffer.reader then 0x2027b4 else 0x202849)
      ret d true addr asked 14 (stride d) := by
  have a := loadField o s.dest 0 (.base 14 (.d8 8)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r l) 14 + 8 = _; rw [s.ref]) s.wire.linkBytes
  have b := writeStride o a.dest (by constructor; decide; decide; kernel_rfl)
  have offset : reg (stage r (l+2)) 14 = stride d := by
    erw [b.val,a.val,s.wire.channel]
    cases d <;> rfl
  have prior := a.still.trans b.still
  have wire := s.wire.plain prior.frame
  obtain ⟨c,flag⟩ := peerGone o b.dest (.base 14 (.d32 0x212964)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (l+2)) 14 + 0x212964 = base d + 4
        rw [offset]; cases d <;> rfl) wire.peer
  change cc (stage r (l+3)) 4 = !(sample (r.state (l+2)).cpu.external d).buffer.reader at flag
  rw [readerEq (s.over.trans (.plain prior)).frame] at flag
  have e := cond32 o c.dest 4 0x95 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have keep (j : BitVec 5) (n0 : j ≠ 0) (n14 : j ≠ 14) :
      reg (stage r (l+4)) j = reg (stage r l) j :=
    (e.regs j).trans ((c.regs j).trans ((b.other j n14).trans (a.other j n0)))
  refine ⟨s.toPath.step (prior.trans (c.still.trans e.still)) ?_
    (keep 4 (by decide) (by decide)) ?_,
    (keep 7 (by decide) (by decide)).trans s.proc,
    (keep 2 (by decide) (by decide)).trans s.address,
    (keep 1 (by decide) (by decide)).trans s.count,
    (keep 3 (by decide) (by decide)).trans s.cap,
    (e.regs 14).trans ((c.regs 14).trans offset)⟩
  · have dest := e.dest
    unfold sampleAt
    cases eq : (sample (r.state k).cpu.external d).buffer.reader <;> rw [eq] at dest <;> exact dest
  · intro _ j hj
    exact keep j (upper_regs j hj).1 ((by decide +kernel : ∀ j : BitVec 5, upper j → j ≠ 14) j hj)

theorem Body.writeCount (s : Body r k l root 0x2027b4 ret d true addr asked 14 (stride d))
    (o : Ordinary r) :
    Body r k (l+2) root (if asked = 0 then 0x202852 else 0x2027bd)
      ret d true addr asked 14 (stride d) := by
  obtain ⟨a,z⟩ := isEmpty1 o s.dest (by constructor; decide; decide; kernel_rfl)
  rw [s.count] at z
  have b := cond32 o a.dest 4 0x95 _ z (by constructor; decide; decide; kernel_rfl) (by decide)
  refine s.unchanged (a.still.trans b.still) ?_ (fun j => (b.regs j).trans (a.regs j))
  have dest := b.dest
  simp only [decide_eq_true_eq] at dest
  exact dest

end JobChannel.HTTPS.Agent.Low
