import Harness.Proofs.NicSysRepost
import Harness.Proofs.SysNetTx

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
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

variable {e : Completion} {f : ByteArray} {status : B}

def UserSame (r : KernelRun) (k l : Nat) :=
  ∀ x, UserByte x → (M r l)[x]? = (M r k)[x]?

def Consumed (r : KernelRun) (k i l : Nat) (e : Completion) :=
  ∃ j, Advanced r i j ∧ Reposted r j e ∧ l = j+27 ∧
    D r l rxHead 16 = bump (D r k rxHead 16) ∧ D r l rxTail 16 = bump (D r j rxTail 16)

theorem retire (o : Ordinary r) (env : Runtime r root)
    (h : Reached r i root 0x209817) (z : RxRegs r i root sp ret e)
    (value : R r i 0 = ans) (head : D r i rxHead 16 = D r k rxHead 16) :
    ∃ l, Returned r i l root sp ret ans Hardware ∧ Consumed r k i l e := by
  obtain ⟨j,d,advance,walk,z1,value1⟩ := rxAdvance o env h z value
  obtain ⟨out,posted,head1,tail1⟩ := post_rx o env d z1 value1
  exact ⟨_,out.prepend walk,j,advance,posted,rfl,
    head1.trans (advance.2.1.trans (congrArg bump head)),tail1⟩

theorem moveHead {ok : Bool} (o : Ordinary r) (t : Trace r k l (RxMove sp ok)) :
    D r l rxHead 16 = D r k rxHead 16 := by
  apply t.load o _ _ (by decide)
  intro x hx e
  simp [fields,rxHead] at hx
  rcases e with e|e
  · have := e.1; omega
  · have := e.2; unfold UserByte at this; omega

theorem untouchedUser (o : Ordinary r) (room : Room sp) (tr : Trace r k i (StackPart sp))
    (hw : Trace r i l Hardware) : UserSame r k l := by
  have stackMin := stackFloor_min
  intro x hx
  exact (tr.join hw).frame o (.inr (.inr hx)) (by
    have hi := room.2
    unfold UserByte at hx
    intro e
    rcases e with e|e
    · have := e.2; omega
    · unfold Hardware Driver Dma Mmio at e; omega)

def FrameAnswer (r : KernelRun) (k i l : Nat) (root sp proc buf len : Word) (cp : CopyDmaCb r root)
    (e : Completion) (accepted : Bool) :=
  (accepted = false ∧ R r l 0 = again ∧ UserSame r k l ∧ Consumed r k (i+4) l e) ∨
  (accepted = true ∧ ∃ v, i+3+9 ≤ v ∧ v ≤ l ∧ Consumed r k (v+4) l e ∧
    ((cp.transfer true (i+3+9) v proc buf (rxFrame e) (clamp e len) false ∧ R r l 0 = fault ∧
      UserSame r k l ∧ Trace r k (v+4) (StackPart sp) ∧ Quiet r k (v+4)) ∨
     (cp.transfer true (i+3+9) v proc buf (rxFrame e) (clamp e len) true ∧
      (R r l 0).toNat = min e.count.toNat len.toNat)))

theorem rxDeliver {allowed : Bool} (o : Ordinary r) (env : Runtime r root) (cp : CopyDmaCb r root)
    (h : Reached r i root 0x2097bd) (front : Trace r k i (StackPart sp))
    (z : CheckedRx r i root sp ret proc buf len e status allowed) (ok : Valid e)
    (deep : stackFloor + 0x100 ≤ sp.toNat) :
    ∃ l, Returned r k l root sp ret (R r l 0) (All sp) ∧
      FrameAnswer r k i l root sp proc buf len cp e (accepts status allowed) := by
  have stackMin := stackFloor_min
  have room := z.regs.body.room
  rcases rxDecide o h z with ⟨bad,pc,t,b,value⟩|⟨accept,pc,t,b,locals,frame,size⟩
  · have tr := front.afterStep t
    obtain ⟨l,out,done⟩ := retire o env pc b value (scratchLoad o tr (by decide))
    exact ⟨_,⟨out.dest,(tr.allow stackOk).trans (out.trace.allow hardwareOk),out.stack,rfl⟩,
      .inl ⟨bad,out.val,untouchedUser o room tr out.trace,done⟩⟩
  have tr := front.afterStep t
  obtain ⟨v,good,pc1,le,copy,b1,amount,result,moved⟩ := rxMove o env pc cp b locals frame size ok deep
  obtain ⟨pc2,t2,b2,val⟩ := afterMove o pc1 b1 good result amount
  have more := copy.afterStep t2
  have head0 := (moveHead o more).trans (scratchLoad o tr (by decide))
  obtain ⟨l,out,done⟩ := retire o env pc2 b2 val head0
  have walk := ((tr.allow stackOk).trans (more.allow moveOk)).trans (out.trace.allow hardwareOk)
  have le2 := out.trace.order
  refine ⟨_,⟨out.dest,walk,out.stack,rfl⟩,.inr ⟨accept,v,le,by omega,done,?_⟩⟩
  cases good
  case false =>
    have beforePost : Trace r k (v+4) (StackPart sp) := tr.trans (more.allow (by
      intro x hx; rcases hx with h|h
      · exact h
      · exact Bool.noConfusion h.1))
    exact .inl ⟨moved,out.val,untouchedUser o room beforePost out.trace,beforePost,
      scratchQuiet o room beforePost⟩
  case true =>
    exact .inr ⟨moved,by rw [out.val]; exact clampMin _ _⟩

def RxAnswer (r : KernelRun) (k l : Nat) (root sp : Word) (slot : Fin 16)
    (buf len : Word) (cp : CopyDmaCb r root) (cfg : FilterConfig) :=
  let m := k+13
  let e := completionAt r (m+11)
  let j := m+11+7+7+3
  let status := D r (j+1) (rxCompletion e.hd) 32
  (RxEarly r k slot (R r l 0) ∧ Trace r k l noneAt ∧ Quiet r k l) ∨
  (Can r k slot ∧ D r k online 32 ≠ 0 ∧
    ((¬ ReadyAt r m ∧ R r l 0 = again ∧ Trace r k l (StackPart sp) ∧ Quiet r k l) ∨
    (ReadyAt r m ∧
      ((¬ Valid e ∧ R r l 0 = ioErr ∧ D r l online 32 = 0 ∧ Quiet r k l ∧
        ∃ v, m+11+7 ≤ v ∧ v < l ∧ StoreAt r v online (0#32)) ∨
       (Valid e ∧ ∃ i f, j+14 ≤ i ∧ PacketAt r (j+14) (rxFrame e) e.count f ∧
         FrameAnswer r k i l root sp (Roles.procAddr slot) buf len cp e
           (accepts status (allowedIngressFrame cfg f)))))))

theorem sys_net_rx (o : Ordinary r) (env : Runtime r root)
    (h : Reached r k root 0x2096d0) (caller : Caller r k sp ret)
    (deep : stackFloor + 0x100 ≤ sp.toNat) (args : Args r k (Roles.procAddr slot) buf len)
    (cp : CopyDmaCb r root) (cb : EthIngressCb r root cfg) :
    ∃ l, Returned r k l root sp ret (R r l 0) (All sp) ∧ RxAnswer r k l root sp slot buf len cp cfg := by
  have stackMin := stackFloor_min
  have room := caller.room
  rcases rxChecks o env h caller args with ⟨l,out,early⟩|⟨can,up,pc,b,t,z⟩
  · exact ⟨_,out.allow emptyOk,.inl ⟨early,out.trace,scratchQuiet o room out.trace.free⟩⟩
  rcases rxPoll o env pc b z with ⟨wait,l,out⟩|⟨ready,p1,b1,t1,z1⟩
  · have tr := t.afterStep out.trace
    exact ⟨_,⟨out.dest,tr.allow stackOk,out.stack,rfl⟩,.inr ⟨can,up,.inl
      ⟨wait,out.val,tr,scratchQuiet o room tr⟩⟩⟩
  obtain ⟨p2,t2,b2,z2,fields⟩ := readCompletion o env p1 b1 z1
  have read := (t.afterStep t1).afterStep t2
  rcases checkCompletion o env p2 b2 z2 fields with ⟨bad,l,out,zero,store⟩|⟨ok,p3,t3,b3,z3,fields3⟩
  · have tr := read.join out.trace
    have quiet := tr.quiet o (by
      intro x hx
      have := room.2
      left
      rcases hx with h|h
      · have := h.2; omega
      · have := h.2; omega)
    have walk : Trace r k l (All sp) :=
      (read.allow stackOk).trans (out.trace.allow (fun _ h => .inr (.inl h)))
    exact ⟨_,⟨out.dest,walk,out.stack,rfl⟩,.inr ⟨can,up,.inr ⟨ready,.inl ⟨bad,out.val,zero,quiet,store⟩⟩⟩⟩
  obtain ⟨p4,b4,t4,fields4,locals⟩ := saveRx o env p3 b3 z3 fields3
  obtain ⟨i,f,p5,t5,pkt,le,checked⟩ := ingress o env p4 b4 fields4 locals ok deep cb
  have front := ((read.afterStep t3).trans t4).trans t5
  obtain ⟨l,out,answer⟩ := rxDeliver o env cp p5 front checked ok deep
  exact ⟨l,out,.inr ⟨can,up,.inr ⟨ready,.inr ⟨ok,i,f,le,pkt,answer⟩⟩⟩⟩

theorem sysNetRx_preserves_confinement (o : Ordinary r) (env : Runtime r root)
    (h : Reached r k root 0x2096d0) (caller : Caller r k sp ret)
    (deep : stackFloor + 0x100 ≤ sp.toNat) (args : Args r k (Roles.procAddr slot) buf len)
    (cp : CopyDmaCb r root) (cb : EthIngressCb r root cfg) :
    ∃ l, Returned r k l root sp ret (R r l 0) (All sp) ∧ RxAnswer r k l root sp slot buf len cp cfg ∧
      Confinement r k l := by
  obtain ⟨l,out,result⟩ := sys_net_rx o env h caller deep args cp cb
  exact ⟨l,out,result,allConfinement o out.trace⟩

end JobChannel.HTTPS.Agent.Low.NicSys
