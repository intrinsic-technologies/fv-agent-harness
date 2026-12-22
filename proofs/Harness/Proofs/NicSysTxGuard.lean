import Harness.Proofs.NicSysTxCopy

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

theorem guardCopy (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x2094fe)
    (z : TxRegs r k root sp ret len) (pass : Bool) (value : R r k 0 = (if pass then 0 else fault)) :
    (pass = false ∧ ∃ l, Returned r k l root sp ret fault noneAt) ∨
    (pass = true ∧ Reached r (k+4) root 0x209511 ∧ Trace r k (k+4) noneAt ∧
      TxRegs r (k+4) root sp ret len) := by
  have s2094fe := op2094fe o h
  have s209501 := op209501 o s2094fe.dest
  obtain ⟨s209508,g209508⟩ := op209508 o s209501.dest
  cases pass
  case false =>
    have s20950b := op20950b o s209508.dest true (by rw [negZ g209508,s209501.other 1 (by decide),s2094fe.val,value]; rfl)
    have walk := (((s2094fe.trace.trans s209501.trace).trans s209508.trace).trans s20950b.trace)
    exact .inl ⟨rfl,_,finishTx o env z.body s20950b.dest walk emptyOk
      ((s20950b.regs 4).trans ((s209508.regs 4).trans ((s209501.other 4 (by decide)).trans ((s2094fe.other 4 (by decide)).trans (z.body.ptr)))))
      ((s20950b.regs 5).trans ((s209508.regs 5).trans ((s209501.other 5 (by decide)).trans ((s2094fe.other 5 (by decide)).trans (z.body.bp)))))
      ((s20950b.regs 0).trans ((s209508.regs 0).trans (s209501.val)))⟩
  case true =>
    have s20950b := op20950b o s209508.dest false (by rw [negZ g209508,s209501.other 1 (by decide),s2094fe.val,value]; rfl)
    have walk := (((s2094fe.trace.trans s209501.trace).trans s209508.trace).trans s20950b.trace)
    exact .inr ⟨rfl,s20950b.dest,walk,z.step o walk
      ((s20950b.regs 4).trans ((s209508.regs 4).trans ((s209501.other 4 (by decide)).trans (s2094fe.other 4 (by decide)))))
      ((s20950b.regs 5).trans ((s209508.regs 5).trans ((s209501.other 5 (by decide)).trans (s2094fe.other 5 (by decide)))))
      ((s20950b.regs 3).trans ((s209508.regs 3).trans ((s209501.other 3 (by decide)).trans (s2094fe.other 3 (by decide)))))⟩

theorem guardFilter (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209523)
    (z : TxRegs r k root sp ret len) (pass : Bool) (value : R r k 0 = boolWord pass) :
    (pass = false ∧ ∃ l, Returned r k l root sp ret accessErr noneAt) ∨
    (pass = true ∧ Reached r (k+2) root 0x20952c ∧ Trace r k (k+2) noneAt ∧
      TxRegs r (k+2) root sp ret len) := by
  obtain ⟨s209523,g209523⟩ := op209523 o h
  cases pass
  case false =>
    have s209526 := op209526 o s209523.dest true (by rw [g209523,value]; rfl)
    have s2095bf := op2095bf o s209526.dest
    have s2095c6 := op2095c6 o s2095bf.dest
    have walk := (((s209523.trace.trans s209526.trace).trans s2095bf.trace).trans s2095c6.trace)
    exact .inl ⟨rfl,_,finishTx o env z.body s2095c6.dest walk emptyOk
      ((s2095c6.regs 4).trans ((s2095bf.other 4 (by decide)).trans ((s209526.regs 4).trans ((s209523.regs 4).trans (z.body.ptr)))))
      ((s2095c6.regs 5).trans ((s2095bf.other 5 (by decide)).trans ((s209526.regs 5).trans ((s209523.regs 5).trans (z.body.bp)))))
      ((s2095c6.regs 0).trans (s2095bf.val))⟩
  case true =>
    have s209526 := op209526 o s209523.dest false (by rw [g209523,value]; rfl)
    have walk := (s209523.trace.trans s209526.trace)
    exact .inr ⟨rfl,s209526.dest,walk,z.step o walk
      ((s209526.regs 4).trans (s209523.regs 4))
      ((s209526.regs 5).trans (s209523.regs 5))
      ((s209526.regs 3).trans (s209523.regs 3))⟩

theorem guardBudget (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209534)
    (z : TxRegs r k root sp ret len) (pass : Bool) (value : R r k 0 = boolWord pass) :
    (pass = false ∧ ∃ l, Returned r k l root sp ret noSpace noneAt) ∨
    (pass = true ∧ Reached r (k+2) root 0x20953d ∧ Trace r k (k+2) noneAt ∧
      TxRegs r (k+2) root sp ret len) := by
  obtain ⟨s209534,g209534⟩ := op209534 o h
  cases pass
  case false =>
    have s209537 := op209537 o s209534.dest true (by rw [g209534,value]; rfl)
    have s2095c8 := op2095c8 o s209537.dest
    have s2095cf := op2095cf o s2095c8.dest
    have walk := (((s209534.trace.trans s209537.trace).trans s2095c8.trace).trans s2095cf.trace)
    exact .inl ⟨rfl,_,finishTx o env z.body s2095cf.dest walk emptyOk
      ((s2095cf.regs 4).trans ((s2095c8.other 4 (by decide)).trans ((s209537.regs 4).trans ((s209534.regs 4).trans (z.body.ptr)))))
      ((s2095cf.regs 5).trans ((s2095c8.other 5 (by decide)).trans ((s209537.regs 5).trans ((s209534.regs 5).trans (z.body.bp)))))
      ((s2095cf.regs 0).trans (s2095c8.val))⟩
  case true =>
    have s209537 := op209537 o s209534.dest false (by rw [g209534,value]; rfl)
    have walk := (s209534.trace.trans s209537.trace)
    exact .inr ⟨rfl,s209537.dest,walk,z.step o walk
      ((s209537.regs 4).trans (s209534.regs 4))
      ((s209537.regs 5).trans (s209534.regs 5))
      ((s209537.regs 3).trans (s209534.regs 3))⟩

theorem txFilter (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x209511)
    (cb : EthFilterCb r root cfg) (z : TxRegs r k root sp ret len) (deep : stackFloor + 0x100 ≤ sp.toNat) (ok : LengthOk len) :
    ∃ l f, Reached r l root 0x209523 ∧ Trace r k l (TxReject sp) ∧
      TxRegs r l root sp ret len ∧ R r l 0 = boolWord (allowedEgressFrame cfg f) ∧
      PacketAt r (k+4) txBuffer len f := by
  have stackMin := stackFloor_min
  have room := z.body.room
  have off32 : (sp-32).toNat = sp.toNat - 32 := room.off 32 (by decide)
  have ⟨lo,hi⟩ := room
  have dma := txBufBound ok
  have off40 : (sp-40).toNat = sp.toNat - 40 := room.off 40 (by decide)
  have off48 : (sp-48).toNat = sp.toNat - 48 := room.off 48 (by decide)
  have sub8 : sp-32-8 = sp-40 := by rw [BitVec.sub_sub]; rfl
  have sub16 : sp-32-8-8 = sp-48 := by rw [sub8,BitVec.sub_sub]; rfl
  have s209511 := op209511 o h
  have s209516 := op209516 o s209511.dest
  have s20951b := op20951b o s209516.dest
  obtain ⟨s20951e,g20951e⟩ := op20951e o s20951b.dest (a := sp-32)
    (by rw [s20951b.other 4 (by decide),s209516.other 4 (by decide),s209511.other 4 (by decide),z.body.ptr,BitVec.sub_sub]; rfl)
    (env.cell s20951b.dest (by unfold DriverPC; decide) (sp-32) (by omega) (by omega))
  have caller : Caller r (k+4) (sp-32) 0x209523 :=
    ⟨s20951e.ptr,s20951e.top,txRoom deep room,by decide⟩
  obtain ⟨j,f,pkt,back⟩ := cb.run (sp := sp-32) (ret := 0x209523) (frame := txBuffer) (len := len)
    s20951e.dest caller ((s20951e.regs 7 (by decide)).trans ((s20951b.other 7 (by decide)).trans ((s209516.other 7 (by decide)).trans (s209511.val)))) ((s20951e.regs 6 (by decide)).trans ((s20951b.other 6 (by decide)).trans (s209516.val)))
    ((s20951e.regs 2 (by decide)).trans ((s20951b.val).trans (((s209516.other 3 (by decide)).trans ((s209511.other 3 (by decide)).trans (z.size))))))
    dma.1 dma.2 ok.1 ok.2
  have post : Trace r (k+4) j (TxReject sp) := by
    apply back.trace.allow
    intro x hx; left
    unfold FilterMask at hx; rw [sub16,sub8] at hx
    unfold octets at hx; unfold StackPart; omega
  have pre : Trace r k (k+4) (TxReject sp) :=
    ((s209511.trace.trans s209516.trace).trans s20951b.trace).beforeStep (g20951e.allow fun x hx => .inl (txStack room x hx))
  have tr := pre.trans post
  have body := z.body.afterCall o tr txRejectOk back.stack
    (back.saved.bp.trans ((s20951e.regs 5 (by decide)).trans ((s20951b.other 5 (by decide)).trans ((s209516.other 5 (by decide)).trans (s209511.other 5 (by decide))))))
  exact ⟨j,f,back.dest,tr,⟨body,back.saved.bx.trans ((s20951e.regs 3 (by decide)).trans ((s20951b.other 3 (by decide)).trans ((s209516.other 3 (by decide)).trans ((s209511.other 3 (by decide)).trans (z.size)))))⟩,back.val,pkt⟩

theorem txCharge (o : Ordinary r) (env : Runtime r root) (h : Reached r k root 0x20952c)
    (cb : TxBudgetCb r root) (z : TxRegs r k root sp ret len) (deep : stackFloor + 0x100 ≤ sp.toNat) :
    ∃ l paid, Reached r l root 0x209534 ∧ Trace r k l (TxInner sp paid) ∧
      TxRegs r l root sp ret len ∧ R r l 0 = boolWord paid ∧ k+2 ≤ l ∧ Charge r (k+2) l len paid := by
  have stackMin := stackFloor_min
  have room := z.body.room
  have off32 : (sp-32).toNat = sp.toNat - 32 := room.off 32 (by decide)
  have ⟨lo,hi⟩ := room
  have off40 : (sp-40).toNat = sp.toNat - 40 := room.off 40 (by decide)
  have sub8 : sp-32-8 = sp-40 := by rw [BitVec.sub_sub]; rfl
  have s20952c := op20952c o h
  obtain ⟨s20952f,g20952f⟩ := op20952f o s20952c.dest (a := sp-32)
    (by rw [s20952c.other 4 (by decide),z.body.ptr,BitVec.sub_sub]; rfl)
    (env.cell s20952c.dest (by unfold DriverPC; decide) (sp-32) (by omega) (by omega))
  have caller : Caller r (k+2) (sp-32) 0x209534 :=
    ⟨s20952f.ptr,s20952f.top,txRoom deep room,by decide⟩
  obtain ⟨j,paid,back,charge⟩ := cb.run (sp := sp-32) (ret := 0x209534) (len := len)
    s20952f.dest caller ((s20952f.regs 7 (by decide)).trans ((s20952c.val).trans (z.size)))
  have post : Trace r (k+2) j (TxInner sp paid) := by
    apply back.trace.allow
    intro x hx
    rcases hx with stack|⟨paid,charge⟩
    · rw [sub8] at stack
      left; unfold octets at stack; unfold StackPart; omega
    · right; refine ⟨paid,?_⟩
      simp [octets] at charge; unfold Budget; omega
  have pre : Trace r k (k+2) (TxInner sp paid) :=
    s20952c.trace.beforeStep (g20952f.allow fun x hx => .inl (txStack room x hx))
  have tr := pre.trans post
  have body := z.body.afterCall o tr txInnerOk back.stack
    (back.saved.bp.trans ((s20952f.regs 5 (by decide)).trans (s20952c.other 5 (by decide))))
  exact ⟨j,paid,back.dest,tr,⟨body,back.saved.bx.trans ((s20952f.regs 3 (by decide)).trans ((s20952c.other 3 (by decide)).trans (z.size)))⟩,back.val,back.trace.order,charge⟩

end JobChannel.HTTPS.Agent.Low.NicSys
