import Harness.Proofs.NicSysRxStart

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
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

structure Completion where
  hd : H
  index : H
  size : H
  off : Byte

def Completion.slotId (e : Completion) := e.index.setWidth 64
def Completion.count (e : Completion) := e.size.setWidth 64
def Completion.offset (e : Completion) := e.off.setWidth 64
def Valid (e : Completion) := e.slotId.toNat < 32 ∧ e.size ≠ 0 ∧ e.offset.toNat+e.count.toNat ≤ 2048

def completionAt (r : KernelRun) (k : Nat) : Completion :=
  let hd := D r k rxHead 16
  let d := rxCompletion hd
  ⟨hd,D r (k+4) (d+6) 16,D r (k+5) (d+4) 16,D r (k+6) (d+14) 8⟩

structure FieldsRead (r : KernelRun) (k : Nat) (e : Completion) : Prop where
  cq : R r k 13 = 0x1605000
  idx : R r k 14 = e.slotId
  size : R r k 3 = e.count
  off : R r k 1 = e.offset
  hd : R r k 0 = (e.hd.setWidth 8).setWidth 64

variable {e : Completion}
theorem readCompletion (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209732) (b : Body r k root sp ret) (args : Args r k proc buf len) :
    Reached r (k+7) root 0x209756 ∧ Trace r k (k+7) noneAt ∧ Body r (k+7) root sp ret ∧
    Args r (k+7) proc buf len ∧ FieldsRead r (k+7) (completionAt r k) := by
  have stackMax := stackFloor_max
  let hd := D r k rxHead 16
  let d := rxCompletion hd
  have bd : 0x1605000 ≤ d.toNat ∧ d.toNat + 16 ≤ 0x1606000 := readyBound hd
  have addr (n : Nat) (lim : n ≤ 14) :
      0x1605000 ≤ (d+BitVec.ofNat 64 n).toNat ∧ (d+BitVec.ofNat 64 n).toNat+2 ≤ 0x1606000 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  have s209732 := op209732 o h
  have s209738 := op209738 o s209732.dest (a := rxHead) rfl
    (env.live s209732.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; decide)) ((noLoad s209732.trace o _ _ (by decide)).trans (loadByte r k rxHead))
  have s20973f := op20973f o s209738.dest
  have s209741 := op209741 o s20973f.dest
  have off : R r (k+4) 1 = slotOffset (hd.setWidth 8) := by
    rw [s209741.val,s20973f.val,s209738.val,narrow _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq,narrow _ (by decide : 32 ≤ 64)]; rfl
  have off6 : 0x1605000 ≤ (d+6).toNat ∧ (d+6).toNat+2 ≤ 0x1606000 := addr 6 (by decide)
  have s209744 := op209744 o s209741.dest (a := d+6) (by rw [s209741.other 13 (by decide),s20973f.other 13 (by decide),s209738.other 13 (by decide),s209732.val,off,BitVec.shiftLeft_zero]; rfl)
    (env.live s209741.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) rfl
  have off4 : 0x1605000 ≤ (d+4).toNat ∧ (d+4).toNat+2 ≤ 0x1606000 := addr 4 (by decide)
  have s20974a := op20974a o s209744.dest (a := d+4) (by rw [s209744.other 13 (by decide),s209741.other 13 (by decide),s20973f.other 13 (by decide),s209738.other 13 (by decide),s209732.val,s209744.other 1 (by decide),off,BitVec.shiftLeft_zero]; rfl)
    (env.live s209744.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) rfl
  have off14 : 0x1605000 ≤ (d+14).toNat ∧ (d+14).toNat+2 ≤ 0x1606000 := addr 14 (by decide)
  have s209750 := op209750 o s20974a.dest (a := d+14) (by rw [s20974a.other 13 (by decide),s209744.other 13 (by decide),s209741.other 13 (by decide),s20973f.other 13 (by decide),s209738.other 13 (by decide),s209732.val,s20974a.other 1 (by decide),s209744.other 1 (by decide),off,BitVec.shiftLeft_zero]; rfl)
    (env.live s20974a.dest (by unfold DriverPC; decide) _ _ (by unfold Pool; omega)) rfl
  have walk := ((((((s209732.trace.trans s209738.trace).trans s20973f.trace).trans s209741.trace).trans s209744.trace).trans s20974a.trace).trans s209750.trace)
  exact ⟨s209750.dest,walk,b.next o walk emptyOk
    ((s209750.other 4 (by decide)).trans ((s20974a.other 4 (by decide)).trans ((s209744.other 4 (by decide)).trans ((s209741.other 4 (by decide)).trans ((s20973f.other 4 (by decide)).trans ((s209738.other 4 (by decide)).trans ((s209732.other 4 (by decide)).trans (b.ptr))))))))
    ((s209750.other 5 (by decide)).trans ((s20974a.other 5 (by decide)).trans ((s209744.other 5 (by decide)).trans ((s209741.other 5 (by decide)).trans ((s20973f.other 5 (by decide)).trans ((s209738.other 5 (by decide)).trans ((s209732.other 5 (by decide)).trans (b.bp)))))))),
    ⟨((s209750.other 7 (by decide)).trans ((s20974a.other 7 (by decide)).trans ((s209744.other 7 (by decide)).trans ((s209741.other 7 (by decide)).trans ((s20973f.other 7 (by decide)).trans ((s209738.other 7 (by decide)).trans ((s209732.other 7 (by decide)).trans (args.1)))))))),
    ((s209750.other 6 (by decide)).trans ((s20974a.other 6 (by decide)).trans ((s209744.other 6 (by decide)).trans ((s209741.other 6 (by decide)).trans ((s20973f.other 6 (by decide)).trans ((s209738.other 6 (by decide)).trans ((s209732.other 6 (by decide)).trans (args.2.1)))))))),
    ((s209750.other 2 (by decide)).trans ((s20974a.other 2 (by decide)).trans ((s209744.other 2 (by decide)).trans ((s209741.other 2 (by decide)).trans ((s20973f.other 2 (by decide)).trans ((s209738.other 2 (by decide)).trans ((s209732.other 2 (by decide)).trans (args.2.2))))))))⟩,⟨((s209750.other 13 (by decide)).trans ((s20974a.other 13 (by decide)).trans ((s209744.other 13 (by decide)).trans ((s209741.other 13 (by decide)).trans ((s20973f.other 13 (by decide)).trans ((s209738.other 13 (by decide)).trans (s209732.val))))))),
    ((s209750.other 14 (by decide)).trans ((s20974a.other 14 (by decide)).trans (s209744.val))),
    ((s209750.other 3 (by decide)).trans (s20974a.val)),
    (s209750.val),
    ((s209750.other 0 (by decide)).trans ((s20974a.other 0 (by decide)).trans ((s209744.other 0 (by decide)).trans ((s209741.other 0 (by decide)).trans ((s20973f.other 0 (by decide)).trans (s209738.val))))))⟩⟩

theorem malformed (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2097fd) (b : Body r k root sp ret) :
    ∃ l, Returned r k l root sp ret ioErr Driver ∧ D r l online 32 = 0 ∧ k < l ∧ StoreAt r k online (0#32) := by
  have stackMax := stackFloor_max
  have s2097fd := op2097fd o h (a := 0x62a9d8) rfl (env.wr h (by unfold DriverPC; decide) _ _ (by unfold Pool; decide))
  have s209807 := op209807 o s2097fd.dest
  have s20980e := op20980e o s209807.dest
  have tr := (s209807.trace.trans s20980e.trace)
  have walk : Trace r k (k+3) Driver := (s2097fd.trace.afterStep tr).allow (by
    intro x hx; simp [fields] at hx; unfold Driver; omega)
  have out := exitRx o env s20980e.dest (b.next o walk (fun _ h => .inr (.inl h)) ((s20980e.regs 4).trans ((s209807.other 4 (by decide)).trans ((s2097fd.regs 4).trans ((b.ptr))))) ((s20980e.regs 5).trans ((s209807.other 5 (by decide)).trans ((s2097fd.regs 5).trans ((b.bp))))))
  exact ⟨_,⟨out.dest,walk.afterStep out.trace,out.stack,out.val.trans ((s20980e.regs 0).trans ((s209807.val)))⟩,
    (noLoad (tr.trans out.trace) o _ _ (by decide)).trans (s2097fd.load (by decide) (by decide) (by decide)),
    by omega,s2097fd.issue⟩

theorem countBound (e : Completion) : e.count.toNat < 65536 ∧ e.offset.toNat < 256 := by
  unfold Completion.count Completion.offset
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth]; omega

theorem checkCompletion (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209756) (b : Body r k root sp ret)
    (args : Args r k proc buf len) (z : FieldsRead r k e) :
    (¬ Valid e ∧ ∃ l, Returned r k l root sp ret ioErr Driver ∧ D r l online 32 = 0 ∧
      ∃ j, k ≤ j ∧ j < l ∧ StoreAt r j online (0#32)) ∨
    (Valid e ∧ Reached r (k+7) root 0x20977a ∧ Trace r k (k+7) noneAt ∧
      Body r (k+7) root sp ret ∧ Args r (k+7) proc buf len ∧ FieldsRead r (k+7) e) := by
  have bad {j : Nat} (pc : Reached r j root 0x2097fd) (t : Trace r k j noneAt)
      (body : Body r j root sp ret) (no : ¬ Valid e) :
      ¬ Valid e ∧ ∃ l, Returned r k l root sp ret ioErr Driver ∧ D r l online 32 = 0 ∧
        ∃ v, k ≤ v ∧ v < l ∧ StoreAt r v online (0#32) := by
    obtain ⟨l,out,zero,lt,store⟩ := malformed o env pc body
    exact ⟨no,l,out.prepend t.free,zero,j,t.order,lt,store⟩
  obtain ⟨s209756,g209756⟩ := op209756 o h
  by_cases lt : e.slotId.toNat < 32
  case neg =>
    have s20975a := op20975a o s209756.dest true (by rw [cc,g209756,cmpA,z.idx]; apply decide_eq_true; change 31 < e.slotId.toNat; omega)
    have walk : Trace r k (k+2) (noneAt) := (s209756.trace.trans s20975a.trace)
    exact .inl (bad s20975a.dest walk (b.next o walk emptyOk ((s20975a.regs 4).trans ((s209756.regs 4).trans ((b.ptr)))) ((s20975a.regs 5).trans ((s209756.regs 5).trans ((b.bp))))) (fun v => lt v.1))
  case pos =>
    have s20975a := op20975a o s209756.dest false (by rw [cc,g209756,cmpA,z.idx]; apply decide_eq_false; change ¬ 31 < e.slotId.toNat; omega)
    obtain ⟨s209760,g209760⟩ := op209760 o s20975a.dest
    have chk : cc (stage r (k+3)) 4 = decide (e.size = 0) := by
      rw [g209760, BitVec.and_self, s20975a.regs 3, s209756.regs 3, z.size]
      unfold Completion.count
      rw [narrow _ (by decide : 16 ≤ 64),BitVec.setWidth_eq]
    by_cases zero : e.size = 0
    case pos =>
      have s209763 := op209763 o s209760.dest true (by rw [chk]; exact decide_eq_true zero)
      have walk : Trace r k (k+4) (noneAt) := (((s209756.trace.trans s20975a.trace).trans s209760.trace).trans s209763.trace)
      exact .inl (bad s209763.dest walk (b.next o walk emptyOk ((s209763.regs 4).trans ((s209760.regs 4).trans ((s20975a.regs 4).trans ((s209756.regs 4).trans ((b.ptr)))))) ((s209763.regs 5).trans ((s209760.regs 5).trans ((s20975a.regs 5).trans ((s209756.regs 5).trans ((b.bp))))))) (fun v => v.2.1 zero))
    case neg =>
      have s209763 := op209763 o s209760.dest false (by rw [chk]; exact decide_eq_false zero)
      have s209769 := op209769 o s209763.dest
      have total : R r (k+5) 8 = ((e.offset + e.count).setWidth 32).setWidth 64 := by
        rw [s209769.val]
        rw [s209763.regs 1, s209760.regs 1, s20975a.regs 1, s209756.regs 1, z.off, s209763.regs 3, s209760.regs 3, s20975a.regs 3, s209756.regs 3, z.size, BitVec.shiftLeft_zero, show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x]
      obtain ⟨s20976d,g20976d⟩ := op20976d o s209769.dest
      have sum : ((e.offset+e.count).setWidth 32).toNat = e.offset.toNat+e.count.toNat := by
        have := countBound e
        rw [BitVec.toNat_setWidth,BitVec.toNat_add]; omega
      have flag : cc (stage r (k+6)) 3 = decide (2049 ≤ e.offset.toNat+e.count.toNat) := by
        rw [cc,g20976d,cmpAE,total,narrow _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,sum]; rfl
      by_cases fit : e.offset.toNat+e.count.toNat ≤ 2048
      case neg =>
        have s209774 := op209774 o s20976d.dest true (by rw [flag]; exact decide_eq_true (by omega))
        have walk : Trace r k (k+7) (noneAt) := ((((((s209756.trace.trans s20975a.trace).trans s209760.trace).trans s209763.trace).trans s209769.trace).trans s20976d.trace).trans s209774.trace)
        exact .inl (bad s209774.dest walk (b.next o walk emptyOk ((s209774.regs 4).trans ((s20976d.regs 4).trans ((s209769.other 4 (by decide)).trans ((s209763.regs 4).trans ((s209760.regs 4).trans ((s20975a.regs 4).trans ((s209756.regs 4).trans ((b.ptr))))))))) ((s209774.regs 5).trans ((s20976d.regs 5).trans ((s209769.other 5 (by decide)).trans ((s209763.regs 5).trans ((s209760.regs 5).trans ((s20975a.regs 5).trans ((s209756.regs 5).trans ((b.bp)))))))))) (fun v => fit v.2.2))
      case pos =>
        have s209774 := op209774 o s20976d.dest false (by rw [flag]; exact decide_eq_false (by omega))
        have walk : Trace r k (k+7) (noneAt) := ((((((s209756.trace.trans s20975a.trace).trans s209760.trace).trans s209763.trace).trans s209769.trace).trans s20976d.trace).trans s209774.trace)
        exact .inr ⟨⟨lt,zero,fit⟩,s209774.dest,walk,(b.next o walk emptyOk ((s209774.regs 4).trans ((s20976d.regs 4).trans ((s209769.other 4 (by decide)).trans ((s209763.regs 4).trans ((s209760.regs 4).trans ((s20975a.regs 4).trans ((s209756.regs 4).trans ((b.ptr))))))))) ((s209774.regs 5).trans ((s20976d.regs 5).trans ((s209769.other 5 (by decide)).trans ((s209763.regs 5).trans ((s209760.regs 5).trans ((s20975a.regs 5).trans ((s209756.regs 5).trans ((b.bp)))))))))),⟨((s209774.regs 7).trans ((s20976d.regs 7).trans ((s209769.other 7 (by decide)).trans ((s209763.regs 7).trans ((s209760.regs 7).trans ((s20975a.regs 7).trans ((s209756.regs 7).trans ((args.1))))))))),((s209774.regs 6).trans ((s20976d.regs 6).trans ((s209769.other 6 (by decide)).trans ((s209763.regs 6).trans ((s209760.regs 6).trans ((s20975a.regs 6).trans ((s209756.regs 6).trans ((args.2.1))))))))),((s209774.regs 2).trans ((s20976d.regs 2).trans ((s209769.other 2 (by decide)).trans ((s209763.regs 2).trans ((s209760.regs 2).trans ((s20975a.regs 2).trans ((s209756.regs 2).trans ((args.2.2)))))))))⟩,
          ((s209774.regs 13).trans ((s20976d.regs 13).trans ((s209769.other 13 (by decide)).trans ((s209763.regs 13).trans ((s209760.regs 13).trans ((s20975a.regs 13).trans ((s209756.regs 13).trans ((z.cq))))))))),((s209774.regs 14).trans ((s20976d.regs 14).trans ((s209769.other 14 (by decide)).trans ((s209763.regs 14).trans ((s209760.regs 14).trans ((s20975a.regs 14).trans ((s209756.regs 14).trans ((z.idx))))))))),((s209774.regs 3).trans ((s20976d.regs 3).trans ((s209769.other 3 (by decide)).trans ((s209763.regs 3).trans ((s209760.regs 3).trans ((s20975a.regs 3).trans ((s209756.regs 3).trans ((z.size))))))))),((s209774.regs 1).trans ((s20976d.regs 1).trans ((s209769.other 1 (by decide)).trans ((s209763.regs 1).trans ((s209760.regs 1).trans ((s20975a.regs 1).trans ((s209756.regs 1).trans ((z.off))))))))),((s209774.regs 0).trans ((s20976d.regs 0).trans ((s209769.other 0 (by decide)).trans ((s209763.regs 0).trans ((s209760.regs 0).trans ((s20975a.regs 0).trans ((s209756.regs 0).trans ((z.hd)))))))))⟩

end JobChannel.HTTPS.Agent.Low.NicSys
