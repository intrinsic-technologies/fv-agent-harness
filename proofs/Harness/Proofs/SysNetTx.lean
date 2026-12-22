import Harness.Proofs.NicSysPublish
import Harness.Proofs.NicSysTxGuard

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

def NoDoorbell (r : KernelRun) (k l : Nat) :=
  ∀ j, k ≤ j → j < l → ∃ out, Device.memory r.env (before r j) = some out ∧
    ∀ a, Mmio a → out[a]? = (M r j)[a]?

def Uncharged (r : KernelRun) (k l : Nat) :=
  D r l 0x62a988 64 = D r k 0x62a988 64 ∧ D r l 0x62a990 64 = D r k 0x62a990 64

structure Rejected (r : KernelRun) (k l : Nat) (sp : Word) : Prop where
  trace : Trace r k l (TxReject sp)
  budget : Uncharged r k l
  quietBar : NoDoorbell r k l
  tail : D r l txTail 16 = D r k txTail 16

theorem rejected (o : Ordinary r) (room : Room sp) (tr : Trace r k l (TxReject sp)) :
    Rejected r k l sp := by
  have stackMin := stackFloor_min
  have hi := room.2
  refine ⟨tr,⟨tr.load o _ _ (by decide) ?_,tr.load o _ _ (by decide) ?_⟩,?_,
    tr.load o _ _ (by decide) ?_⟩
  · intro x hx e; simp [fields] at hx; unfold TxReject StackPart at e; omega
  · intro x hx e; simp [fields] at hx; unfold TxReject StackPart at e; omega
  · intro j lo up
    obtain ⟨out,step,frame⟩ := tr.processorFrame j lo up
    refine ⟨out,step,fun x hx => frame x ?_⟩
    unfold Mmio at hx; unfold TxReject StackPart; omega
  · intro x hx e; simp [fields,txTail] at hx; unfold TxReject StackPart at e; omega

def Rollback (r : KernelRun) (root : Word) (cp : CopyDmaCb r root) (cfg : FilterConfig)
    (k l : Nat) (proc buf len ans : Word) :=
  ∃ j, j ≤ l ∧
    ((Copied cp k j proc buf len false ∧ ans = fault) ∨
    (Copied cp k j proc buf len true ∧ ∃ f, PacketAt r (j+4+4) txBuffer len f ∧
      ((allowedEgressFrame cfg f = false ∧ ans = accessErr) ∨
       (allowedEgressFrame cfg f = true ∧ ∃ i v, j ≤ i ∧ i ≤ v ∧ v ≤ l ∧ Charge r i v len false ∧ ans = noSpace))))

def Sent (r : KernelRun) (root : Word) (cp : CopyDmaCb r root) (cfg : FilterConfig)
    (k l : Nat) (sp ret proc buf len ans : Word) :=
  ∃ j f i v, Copied cp k j proc buf len true ∧ PacketAt r (j+4+4) txBuffer len f ∧
    allowedEgressFrame cfg f = true ∧ j ≤ i ∧ i ≤ v ∧ Charge r i v len true ∧
    Published r (v+2) root sp ret len ∧ v+2+22 ≤ l ∧ (ans = len ∨ ans = ioErr)

def TxAnswer (r : KernelRun) (k l : Nat) (root sp ret : Word) (slot : Fin 16)
    (buf len : Word) (cp : CopyDmaCb r root) (cfg : FilterConfig) :=
  (TxEarly r k slot len (R r l 0) ∧ Trace r k l (StackPart sp) ∧ Quiet r k l) ∨
  (Can r k slot ∧ D r k online 32 ≠ 0 ∧ LengthOk len ∧
    ∃ i, k ≤ i ∧ i < l ∧
      ((Rollback r root cp cfg i l (Roles.procAddr slot) buf len (R r l 0) ∧ Rejected r k l sp) ∨
        Sent r root cp cfg i l sp ret (Roles.procAddr slot) buf len (R r l 0)))

structure TxCallbacks (r : KernelRun) (root : Word) (cfg : FilterConfig) (cp : CopyDmaCb r root) : Prop where
  filter : EthFilterCb r root cfg
  budget : TxBudgetCb r root
  complete : CompleteTxCb r root

theorem txRunSlot (o : Ordinary r) (env : Runtime r root) (cp : CopyDmaCb r root)
    (cb : TxCallbacks r root cfg cp) (start : Reached r i root 0x2094ee)
    (z : Picked r i root sp ret (Roles.procAddr slot) buf len) (deep : stackFloor + 0x100 ≤ sp.toNat)
    (front : Trace r k i (TxReject sp)) (can : Can r k slot) (up : D r k online 32 ≠ 0)
    (ok : LengthOk len) :
    ∃ l, Returned r k l root sp ret (R r l 0) (All sp) ∧ TxAnswer r k l root sp ret slot buf len cp cfg := by
  have stackMin := stackFloor_min
  have room := z.body.room
  obtain ⟨j,good,h1,t1,regs1,val1,moved⟩ := txCopy o env start cp z deep ok
  have ord := moved.1
  have copy := front.trans t1
  rcases guardCopy o env h1 regs1 good val1 with ⟨bad,l,out⟩|⟨yes,h2,t2,regs2⟩
  · rw [bad] at moved
    have tr := copy.afterStep out.trace
    have le := out.trace.order
    exact ⟨_,⟨out.dest,tr.allow txRejectOk,out.stack,rfl⟩,.inr ⟨can,up,ok,i,front.order,by omega,.inl
      ⟨⟨j,le,.inl ⟨moved,out.val⟩⟩,rejected o room tr⟩⟩⟩
  rw [yes] at moved
  obtain ⟨m,f,h3,t3,regs3,val3,packet⟩ := txFilter o env h2 cb.filter regs2 deep ok
  have filt := (copy.afterStep t2).trans t3
  have mlo := t3.order
  rcases guardFilter o env h3 regs3 _ val3 with ⟨bad,l,out⟩|⟨allow,h4,t4,regs4⟩
  · have tr := filt.afterStep out.trace
    have le := out.trace.order
    exact ⟨_,⟨out.dest,tr.allow txRejectOk,out.stack,rfl⟩,.inr ⟨can,up,ok,i,front.order,by omega,.inl
      ⟨⟨j,by omega,.inr ⟨moved,f,packet,.inl ⟨bad,out.val⟩⟩⟩,rejected o room tr⟩⟩⟩
  obtain ⟨v,paid,h5,t5,regs5,val5,vle,charge⟩ := txCharge o env h4 cb.budget regs4 deep
  rcases guardBudget o env h5 regs5 paid val5 with ⟨bad,l,out⟩|⟨paidOk,h6,t6,regs6⟩
  · rw [bad] at t5 charge
    have tr := ((filt.afterStep t4).trans (t5.allow txRejected)).afterStep out.trace
    have le := out.trace.order
    exact ⟨_,⟨out.dest,tr.allow txRejectOk,out.stack,rfl⟩,.inr ⟨can,up,ok,i,front.order,by omega,.inl
      ⟨⟨j,by omega,.inr ⟨moved,f,packet,.inr ⟨allow,m+2+2,v,by omega,vle,le,charge,out.val⟩⟩⟩,
       rejected o room tr⟩⟩⟩
  rw [paidOk] at charge
  obtain ⟨post,t7⟩ := txPublish o env h6 regs6
  have savedPost := post
  obtain ⟨_,_,_,_,_,_,_,dest,caller,arg⟩ := savedPost
  obtain ⟨l,out,result⟩ := cb.complete.run dest caller arg ok.1 ok.2
  have le := out.trace.order
  have tr : Trace r k l (All sp) :=
    ((((filt.afterStep t4).allow txRejectOk).trans
      ((t5.afterStep t6).allow txInnerOk)).trans
      (t7.allow hardwareOk)).trans (out.trace.allow (by
        intro x hx; rcases hx with h|h
        · exact .inl h
        · exact hardwareOk x h))
  exact ⟨_,⟨out.dest,tr,out.stack,rfl⟩,.inr ⟨can,up,ok,i,front.order,by omega,.inr
    ⟨j,f,m+2+2,v,moved,packet,allow,by omega,vle,charge,post,le,result⟩⟩⟩

theorem sys_net_tx (o : Ordinary r) (env : Runtime r root)
    (h : Reached r k root 0x2094b0) (caller : Caller r k sp ret)
    (deep : stackFloor + 0x100 ≤ sp.toNat) (args : Args r k (Roles.procAddr slot) buf len)
    (cp : CopyDmaCb r root) (cb : TxCallbacks r root cfg cp) :
    ∃ l, Returned r k l root sp ret (R r l 0) (All sp) ∧ TxAnswer r k l root sp ret slot buf len cp cfg := by
  have stackMin := stackFloor_min
  have room := caller.room
  obtain ⟨p,b,front,args1⟩ := txPrologue o env h caller args
  have bd := canAddr slot
  have cap : Can r (k+4) slot = Can r k slot := by
    unfold Can; rw [scratchLoad o front (by omega)]
  have onlineEq := scratchLoad (a := online) (n := 32) o front (by decide)
  rcases txChecks o env p b args1 with ⟨l,out,early⟩|⟨d,z,t,can,up,ok⟩
  · have tr := front.afterStep out.trace
    unfold TxEarly at early
    rw [cap,onlineEq] at early
    exact ⟨_,⟨out.dest,tr.allow stackOk,out.stack,rfl⟩,.inl ⟨early,tr,scratchQuiet o room tr⟩⟩
  rw [cap] at can
  rw [onlineEq] at up
  exact txRunSlot o env cp cb d z deep ((front.afterStep t).allow fun _ => Or.inl) can up ok

theorem sysNetTx_preserves_confinement (o : Ordinary r) (env : Runtime r root)
    (h : Reached r k root 0x2094b0) (caller : Caller r k sp ret)
    (deep : stackFloor + 0x100 ≤ sp.toNat) (args : Args r k (Roles.procAddr slot) buf len)
    (cp : CopyDmaCb r root) (cb : TxCallbacks r root cfg cp) :
    ∃ l, Returned r k l root sp ret (R r l 0) (All sp) ∧ TxAnswer r k l root sp ret slot buf len cp cfg ∧
      Confinement r k l := by
  obtain ⟨l,out,ans⟩ := sys_net_tx o env h caller deep args cp cb
  exact ⟨l,out,ans,allConfinement o out.trace⟩

end JobChannel.HTTPS.Agent.Low.NicSys
