import Harness.Proofs.PipePeerChecks

noncomputable section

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

def used (r : KernelRun) (k : Nat) (d : Harness.Pipe) := (sampleAt r k d).buffer.used
def takeCount (r : KernelRun) (k : Nat) (d : Harness.Pipe) (asked : Word) :=
  min (used r k d) (amount asked)

theorem amount_bound (w : Word) : amount w ≤ 4096 := Nat.min_le_right _ _

theorem amount_positive (ne : x ≠ 0) : 0 < amount x := by
  have nz : x.toNat ≠ 0 := fun eq => ne (BitVec.eq_of_toNat_eq eq)
  unfold amount
  omega

theorem Body.occupancy
    (s : Body r k l root 0x2025be ret d false addr asked 13 (stride d))
    (o : Ordinary r) (space : Area (r.state k).cpu.external d)
    (bound : used r k d ≤ 4096) :
    Body r k (l+3) root (if used r k d = 0 then 0x202704 else 0x2025ce)
      ret d false addr asked 13 (stride d) ∧
    reg (stage r (l+3)) 0 = num (used r k d) := by
  have a := loadField o s.dest 0 (.base 13 (.d32 0x212970)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r l) 13 + 0x212970 = _
        rw [s.ref,countAt]) (s.over.frame.area space).count.toBacked
  have count : reg (stage r (l+1)) 0 = num (used r k d) :=
    a.val.trans (congrArg num (s.over.frame.used d))
  obtain ⟨b,test⟩ := isEmpty0 o a.dest (by constructor; decide; decide; kernel_rfl)
  rw [count] at test
  have branch : cc (stage r (l+2)) 4 = decide (used r k d = 0) := by
    rw [test,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨fun z => (num_small (i := used r k d) (by omega)).symm.trans (congrArg BitVec.toNat z),
      fun z => by rw [z]; rfl⟩
  have c := cond32 o b.dest 4 0x136 _ branch (by constructor; decide; decide; kernel_rfl) (by decide)
  have same (j : BitVec 5) (h : j ≠ 0) : reg (stage r (l+3)) j = reg (stage r l) j :=
    (c.regs j).trans ((b.regs j).trans (a.other j h))
  have dest := c.dest
  simp only [decide_eq_true_eq] at dest
  exact ⟨⟨s.toPath.step (a.still.trans (b.still.trans c.still)) dest
    (same 4 (by decide)) (by intro e; cases e),
    (same 7 (by decide)).trans s.proc,(same 2 (by decide)).trans s.address,
    (same 1 (by decide)).trans s.count,(same 3 (by decide)).trans s.cap,
    (same 13 (by decide)).trans s.ref⟩,(c.regs 0).trans ((b.regs 0).trans count)⟩

structure MinRead (r : KernelRun) (k l : Nat) (root ret : Word) (d : Harness.Pipe)
    (addr asked : Word) : Prop extends Path r k l root 0x2025d5 ret d false where
  proc : reg (stage r l) 7 = process d false
  address : reg (stage r l) 2 = addr
  count : reg (stage r l) 3 = num (takeCount r k d asked)
  ring : reg (stage r l) 13 = stride d

theorem Body.minRead (s : Body r k l root 0x2025ce ret d false addr asked 13 (stride d))
    (o : Ordinary r) (bound : used r k d ≤ 4096)
    (count : reg (stage r l) 0 = num (used r k d)) :
    MinRead r k (l+2) root ret d addr asked := by
  obtain ⟨a,test⟩ := compare o s.dest 0xd8 rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (l+1)) = cmpSpec (reg (stage r l) 0) (reg (stage r l) 3) at test
  have b := minSize o a.dest (by constructor; decide; decide; kernel_rfl)
  have same (j : BitVec 5) (h : j ≠ 3) := (b.other j h).trans (a.regs j)
  refine ⟨s.toPath.step (a.still.trans b.still) b.dest
    (same 4 (by decide)) (by intro e; cases e),
    (same 7 (by decide)).trans s.proc,(same 2 (by decide)).trans s.address,?_,
    (same 13 (by decide)).trans s.ref⟩
  have cap := amount_bound asked
  rw [b.val,cc,test,condHolds_2,Refine.cmpSpec_CF,a.regs,a.regs,count,s.cap,
    num_small (i := used r k d) (by omega),num_small (i := amount asked) (by omega),takeCount]
  split <;> rename_i cond <;> simp only [decide_eq_true_eq] at cond
  · rw [Nat.min_eq_left (Nat.le_of_lt cond)]
  · rw [Nat.min_eq_right (Nat.le_of_not_gt cond)]

end JobChannel.HTTPS.Agent.Low
