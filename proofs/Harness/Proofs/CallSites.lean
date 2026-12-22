import Harness.Proofs.PipeCopyReturn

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

structure AtCall (r : KernelRun) (k : Nat) (root entry ret sp proc dst src len : Word) : Prop where
  dest : Reached r k root entry
  ptr : reg (stage r k) 4 = sp
  cell : Cell (r.state k).cpu.external sp
  top : memLoad (r.state k).cpu.external sp 64 = ret
  process : reg (stage r k) 7 = proc
  toPtr : reg (stage r k) 6 = dst
  fromPtr : reg (stage r k) 2 = src
  count : reg (stage r k) 1 = len

structure Called (r : KernelRun) (k l : Nat) (root entry ret proc dst src : Word) : Prop where
  seen : AtCall r l root entry ret (reg (stage r k) 4 - 8) proc dst src (reg (stage r k) 3)
  saved : ∀ j, callee j → j ≠ 4 → reg (stage r l) j = reg (stage r k) j
  over : Over r k l
  high : Held r k l
  caller : ∀ x : Word, (reg (stage r k) 4).toNat ≤ x.toNat → x.toNat < 0x1600000 →
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]?

theorem spillAway {j : Nat} (pushed : Pushed r j root q (reg (stage r k) 4 - 8) w)
    (prior : Still r k j) (x : Word) (lo : (reg (stage r k) 4).toNat ≤ x.toNat)
    (hi : x.toNat < 0x1600000) :
    (r.state (j+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
  have top := pushed.entry.hi
  have addr : (reg (stage r k) 4 - 8 + 8).toNat =
      (reg (stage r k) 4 - 8).toNat + 8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.sub_add_cancel] at addr
  rw [pushed.store x hi,←prior.frame x hi]
  refine memStore_getElem?_of_ne _ _ _ _ ?_
  intro i lt eq
  have inside := small_add (a := reg (stage r k) 4 - 8) (i := i) (by omega)
  rw [eq] at inside
  omega

theorem toCall (o : Ordinary r) (h : Reached r k root 0x202630)
    (room : Cell (r.state k).cpu.external (reg (stage r k) 4 - 8)) :
    Called r k (k+5) root 0x205b90 0x202643 (reg (stage r k) 15) (reg (stage r k) 14) 0x629980 := by
  have s := toSrc o h
  have p := toProc o s.dest
  have d := toDst o p.dest
  have n := toLen o d.dest
  have prior : Still r k (k+4) := ((s.still.trans p.still).trans d.still).trans n.still
  have saved : ∀ j, callee j → reg (stage r (k+4)) j = reg (stage r k) j := by
    intro j ok
    have except : ∀ j : BitVec 5, callee j → j ≠ 1 ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 2 := by decide +kernel
    obtain ⟨a,b,c,e⟩ := except j ok
    exact (n.other j a).trans ((d.other j b).trans ((p.other j c).trans (s.other j e)))
  have step : Pushed r (k+4) root 0x205b90 (reg (stage r k) 4 - 8) 0x202643 :=
    call o n.dest (by rw [saved 4 (by decide)]) (room.transport prior.frame)
      0x354d (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨⟨step.dest,step.ptr,step.keep (room.transport prior.frame),step.top,?_,?_,?_,?_⟩,
    fun j hj ne => (step.regs j ne).trans (saved j hj), (Over.plain prior).trans step.over,
    step.high.trans prior.high,spillAway step prior⟩
  · rw [step.regs 7 (by decide),n.other 7 (by decide),d.other 7 (by decide),p.val,
      s.other 15 (by decide)]
  · rw [step.regs 6 (by decide),n.other 6 (by decide),d.val,p.other 14 (by decide),
      s.other 14 (by decide)]
  · rw [step.regs 2 (by decide),n.other 2 (by decide),d.other 2 (by decide),
      p.other 2 (by decide),s.val]
  · rw [step.regs 1 (by decide),n.val,d.other 3 (by decide),p.other 3 (by decide),
      s.other 3 (by decide)]

theorem fromCall (o : Ordinary r) (h : Reached r k root 0x202856)
    (room : Cell (r.state k).cpu.external (reg (stage r k) 4 - 8)) :
    Called r k (k+3) root 0x205970 0x202863 (reg (stage r k) 7) 0x629980 (reg (stage r k) 2) := by
  have d := fromDst o h
  have n := fromLen o d.dest
  have prior : Still r k (k+2) := d.still.trans n.still
  have saved : ∀ j, callee j → reg (stage r (k+2)) j = reg (stage r k) j := by
    intro j ok
    have except : ∀ j : BitVec 5, callee j → j ≠ 1 ∧ j ≠ 6 := by decide +kernel
    obtain ⟨a,b⟩ := except j ok
    exact (n.other j a).trans (d.other j b)
  have step : Pushed r (k+2) root 0x205970 (reg (stage r k) 4 - 8) 0x202863 :=
    call o n.dest (by rw [saved 4 (by decide)]) (room.transport prior.frame)
      0x310d (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨⟨step.dest,step.ptr,step.keep (room.transport prior.frame),step.top,?_,?_,?_,?_⟩,
    fun j hj ne => (step.regs j ne).trans (saved j hj), (Over.plain prior).trans step.over,
    step.high.trans prior.high,spillAway step prior⟩
  · rw [step.regs 7 (by decide),n.other 7 (by decide),d.other 7 (by decide)]
  · rw [step.regs 6 (by decide),n.other 6 (by decide),d.val]
  · rw [step.regs 2 (by decide),n.other 2 (by decide),d.other 2 (by decide)]
  · rw [step.regs 1 (by decide),n.val,d.other 3 (by decide)]

end JobChannel.HTTPS.Agent.Low
