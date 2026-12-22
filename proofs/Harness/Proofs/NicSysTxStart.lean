import Harness.Proofs.NicSysCommon

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicSys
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

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

variable {id len buf proc : Word}

variable {slot : Fin 16} {ans : Word} {cfg : FilterConfig}

def LengthOk (len : Word) := 54 ≤ len.toNat ∧ len.toNat ≤ 1514

theorem lengthBranch (len : Word) :
    ((len + 0xfffffffffffffa15).toNat < (0xfffffffffffffa4b#64).toNat) ↔ ¬ LengthOk len := by
  unfold LengthOk
  rw [BitVec.toNat_add]
  change (len.toNat + 18446744073709550101) % 2^64 < 18446744073709550155 ↔ _
  omega

def TxEarly (r : KernelRun) (k : Nat) (slot : Fin 16) (len ans : Word) :=
  (¬ Can r k slot ∧ ans = deny) ∨ (Can r k slot ∧ D r k online 32 = 0 ∧ ans = ioErr) ∨
  (Can r k slot ∧ D r k online 32 ≠ 0 ∧ ¬ LengthOk len ∧ ans = invalid)

structure Picked (r : KernelRun) (k : Nat) (root sp ret proc buf len : Word) : Prop where
  body : TxBody r k root sp ret
  p : R r k 7 = proc
  buffer : R r k 6 = buf
  size : R r k 3 = len

theorem txChecks (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2094b6)
    (b : TxBody r k root sp ret) (args : Args r k (Roles.procAddr slot) buf len) :
    (∃ l, Returned r k l root sp ret (R r l 0) noneAt ∧ TxEarly r k slot len (R r l 0)) ∨
    (Reached r (k+9) root 0x2094ee ∧ Picked r (k+9) root sp ret (Roles.procAddr slot) buf len ∧
     Trace r k (k+9) noneAt ∧ Can r k slot ∧ D r k online 32 ≠ 0 ∧ LengthOk len) := by
  have stackMax := stackFloor_max
  have bd := canAddr slot
  obtain ⟨s2094b6,g2094b6⟩ := op2094b6 o h (a := Roles.procAddr slot + 0x2c0) (by rw [args.1])
    (env.live h (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) rfl
  by_cases denied : D r k (Roles.procAddr slot + 0x2c0) 32 = 0
  · have s2094bd := op2094bd o s2094b6.dest true (by rw [cc,g2094b6,cmpE]; exact decide_eq_true denied)
    have s2095a8 := op2095a8 o s2094bd.dest
    have s2095af := op2095af o s2095a8.dest
    have walk := (((s2094b6.trace.trans s2094bd.trace).trans s2095a8.trace).trans s2095af.trace)
    have out := finishTx o env b s2095af.dest walk emptyOk
      ((s2095af.regs 4).trans ((s2095a8.other 4 (by decide)).trans ((s2094bd.regs 4).trans ((s2094b6.regs 4).trans (b.ptr)))))
      ((s2095af.regs 5).trans ((s2095a8.other 5 (by decide)).trans ((s2094bd.regs 5).trans ((s2094b6.regs 5).trans (b.bp)))))
      ((s2095af.regs 0).trans (s2095a8.val))
    exact .inl ⟨_,⟨out.dest,out.trace,out.stack,rfl⟩,.inl ⟨fun no => no denied,out.val⟩⟩
  have s2094bd := op2094bd o s2094b6.dest false (by rw [cc,g2094b6,cmpE]; exact decide_eq_false denied)
  obtain ⟨s2094c3,g2094c3⟩ := op2094c3 o s2094bd.dest (a := online) rfl
    (env.live s2094bd.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) (noLoad (s2094b6.trace.trans s2094bd.trace) o _ _ (by decide))
  by_cases down : D r k online 32 = 0
  · have s2094ca := op2094ca o s2094c3.dest true (by rw [cc,g2094c3,cmpE]; exact decide_eq_true down)
    have s2095b1 := op2095b1 o s2094ca.dest
    have walk := ((((s2094b6.trace.trans s2094bd.trace).trans s2094c3.trace).trans s2094ca.trace).trans s2095b1.trace)
    have out := finishTx o env b s2095b1.dest walk emptyOk
      ((s2095b1.other 4 (by decide)).trans ((s2094ca.regs 4).trans ((s2094c3.regs 4).trans ((s2094bd.regs 4).trans ((s2094b6.regs 4).trans (b.ptr))))))
      ((s2095b1.other 5 (by decide)).trans ((s2094ca.regs 5).trans ((s2094c3.regs 5).trans ((s2094bd.regs 5).trans ((s2094b6.regs 5).trans (b.bp))))))
      (s2095b1.val)
    exact .inl ⟨_,⟨out.dest,out.trace,out.stack,rfl⟩,.inr (.inl ⟨denied,down,out.val⟩)⟩
  have s2094ca := op2094ca o s2094c3.dest false (by rw [cc,g2094c3,cmpE]; exact decide_eq_false down)
  have s2094d0 := op2094d0 o s2094ca.dest
  have s2094d3 := op2094d3 o s2094d0.dest
  have s2094da := op2094da o s2094d3.dest
  obtain ⟨s2094e1,g2094e1⟩ := op2094e1 o s2094da.dest
  have size : R r (k+5) 2 = len := ((s2094d0.other 2 (by decide)).trans ((s2094ca.regs 2).trans ((s2094c3.regs 2).trans ((s2094bd.regs 2).trans ((s2094b6.regs 2).trans (args.2.2))))))
  have flag : cc (stage r (k+8)) 2 =
      decide ((len + 0xfffffffffffffa15).toNat < (0xfffffffffffffa4b#64).toNat) := by
    rw [cc,g2094e1,cmpB,s2094da.other 1 (by decide),s2094d3.val,size]
    rfl
  by_cases bad : ¬ LengthOk len
  · have s2094e8 := op2094e8 o s2094e1.dest true (flag.trans (decide_eq_true ((lengthBranch _).mpr bad)))
    have walk := ((((((((s2094b6.trace.trans s2094bd.trace).trans s2094c3.trace).trans s2094ca.trace).trans s2094d0.trace).trans s2094d3.trace).trans s2094da.trace).trans s2094e1.trace).trans s2094e8.trace)
    have out := finishTx o env b s2094e8.dest walk emptyOk
      ((s2094e8.regs 4).trans ((s2094e1.regs 4).trans ((s2094da.other 4 (by decide)).trans ((s2094d3.other 4 (by decide)).trans ((s2094d0.other 4 (by decide)).trans ((s2094ca.regs 4).trans ((s2094c3.regs 4).trans ((s2094bd.regs 4).trans ((s2094b6.regs 4).trans (b.ptr))))))))))
      ((s2094e8.regs 5).trans ((s2094e1.regs 5).trans ((s2094da.other 5 (by decide)).trans ((s2094d3.other 5 (by decide)).trans ((s2094d0.other 5 (by decide)).trans ((s2094ca.regs 5).trans ((s2094c3.regs 5).trans ((s2094bd.regs 5).trans ((s2094b6.regs 5).trans (b.bp))))))))))
      ((s2094e8.regs 0).trans ((s2094e1.regs 0).trans (s2094da.val)))
    exact .inl ⟨_,⟨out.dest,out.trace,out.stack,rfl⟩,.inr (.inr ⟨denied,down,bad,out.val⟩)⟩
  have s2094e8 := op2094e8 o s2094e1.dest false (flag.trans (decide_eq_false fun lt => bad ((lengthBranch _).mp lt)))
  have walk := ((((((((s2094b6.trace.trans s2094bd.trace).trans s2094c3.trace).trans s2094ca.trace).trans s2094d0.trace).trans s2094d3.trace).trans s2094da.trace).trans s2094e1.trace).trans s2094e8.trace)
  exact .inr ⟨s2094e8.dest,⟨b.next o walk emptyOk
    ((s2094e8.regs 4).trans ((s2094e1.regs 4).trans ((s2094da.other 4 (by decide)).trans ((s2094d3.other 4 (by decide)).trans ((s2094d0.other 4 (by decide)).trans ((s2094ca.regs 4).trans ((s2094c3.regs 4).trans ((s2094bd.regs 4).trans ((s2094b6.regs 4).trans (b.ptr))))))))))
    ((s2094e8.regs 5).trans ((s2094e1.regs 5).trans ((s2094da.other 5 (by decide)).trans ((s2094d3.other 5 (by decide)).trans ((s2094d0.other 5 (by decide)).trans ((s2094ca.regs 5).trans ((s2094c3.regs 5).trans ((s2094bd.regs 5).trans ((s2094b6.regs 5).trans (b.bp)))))))))),
    ((s2094e8.regs 7).trans ((s2094e1.regs 7).trans ((s2094da.other 7 (by decide)).trans ((s2094d3.other 7 (by decide)).trans ((s2094d0.other 7 (by decide)).trans ((s2094ca.regs 7).trans ((s2094c3.regs 7).trans ((s2094bd.regs 7).trans ((s2094b6.regs 7).trans (args.1)))))))))),
    ((s2094e8.regs 6).trans ((s2094e1.regs 6).trans ((s2094da.other 6 (by decide)).trans ((s2094d3.other 6 (by decide)).trans ((s2094d0.other 6 (by decide)).trans ((s2094ca.regs 6).trans ((s2094c3.regs 6).trans ((s2094bd.regs 6).trans ((s2094b6.regs 6).trans (args.2.1)))))))))),
    ((s2094e8.regs 3).trans ((s2094e1.regs 3).trans ((s2094da.other 3 (by decide)).trans ((s2094d3.other 3 (by decide)).trans ((s2094d0.val).trans (((s2094ca.regs 2).trans ((s2094c3.regs 2).trans ((s2094bd.regs 2).trans ((s2094b6.regs 2).trans (args.2.2)))))))))))⟩,walk,denied,down,Classical.byContradiction bad⟩

end JobChannel.HTTPS.Agent.Low.NicSys
