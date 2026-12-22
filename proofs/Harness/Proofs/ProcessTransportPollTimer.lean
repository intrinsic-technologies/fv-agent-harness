import Harness.Proofs.ProcessTransportPollClockCert
import Harness.Proofs.ProcessTransportPollRetire
import Harness.Proofs.ProcessTransportPollWrites
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP
open Global
local notation "Fr" => Launch.Machine.Frame

variable [zone : SiteScope]
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {n : Nat} {vs : List Word}
    {env : Secure.Environment σ} {P Q : X86.State σ → Prop}

def AckRoute (env : Secure.Environment σ) (s : X86.State σ) (post : X86.State σ → Prop) : Prop :=
  (∃ t, CertWalk s t ∧ post t) ∨
  ∃ x y a, CertWalk s x ∧ CertClockCall x y a 0xf64 ∧
    ∀ b value, env.syscall a b → Clock.Response a b value → ∃ t, CertWalk b t ∧ post t

theorem AckRoute.prepend (d : CertWalk s t) (h : AckRoute env t P) : AckRoute env s P := by
  rcases h with ⟨u,w,q⟩ | ⟨x,y,a,w,call,k⟩
  · exact .inl ⟨u,d.join w,q⟩
  · exact .inr ⟨x,y,a,d.join w,call,k⟩

theorem AckRoute.bind (h : AckRoute env s P)
    (finish : ∀ t, P t → ∃ u, CertWalk t u ∧ Q u) : AckRoute env s Q := by
  rcases h with ⟨t,w,p⟩ | ⟨x,y,a,w,call,k⟩
  · obtain ⟨u,tail,q⟩ := finish t p
    exact .inl ⟨u,w.join tail,q⟩
  · refine .inr ⟨x,y,a,w,call,?_⟩
    intro b value edge response
    obtain ⟨t,after,p⟩ := k b value edge response
    obtain ⟨u,tail,q⟩ := finish t p
    exact ⟨u,after.join tail,q⟩

structure AckTimer (s : X86.State σ) (n : Nat) (vs : List Word) (q : Queue)
    (t : X86.State σ) : Prop where
  frame : Fr t 0xf72 n vs
  sp : stackPtr t = stackPtr s
  kept : Kept s t
  writes : AckWrites s t (stackPtr s).toNat ((stackPtr s).toNat-48)
  queue : QueueAt t q

theorem ackTimer [StackModel σ] [Separate σ] (env : Secure.Environment σ)
    (p : Fr s 0xf42 (n+6) vs) (a : GlobalAccess s) {q : Queue}
    (atQ : QueueAt s q) (cap : q.buf.length ≤ capacity) :
    AckRoute env s (AckTimer s (n+6) vs q) := by
  have h : At s 0xf42 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨v,hv,wv,gv,dv,_,_⟩ := ackReset h (a.write (by decide))
    (a.write (by decide)) (a.read (by decide))
  have high := p.bank.free.low
  have writes := AckWrites.ofChange (base := (stackPtr s).toNat-48) dv high (by unfold AckRange; intros; omega)
  have qv := atQ.keep cap dv (.inl (by decide)) (.inl (by decide)) (.inr (by decide))
  have sp : stackPtr v = stackPtr s := congrFun gv 4
  have kept : Kept s v := fun j _ => congrFun gv j
  have bank := p.bank.next sp writes.change (Nat.le_refl _)
  split at hv
  · exact .inl ⟨v,wv,⟨hv.mapped,p.wide,hv.ready,hv.ip,bank⟩,sp,kept,writes,qv⟩
  · have fv : Fr v 0xf5f (n+6) vs := ⟨hv.mapped,p.wide,hv.ready,hv.ip,bank⟩
    obtain ⟨y,call⟩ := hv.call bank.room 0x164 0xf64 0xfffff200
      (pinnedf5f p.wide) rfl rfl (by decide)
    have cert := CertStep.ofStep hv (opf5f p.wide) ⟨hv.ip,bank.room⟩ (pinnedf5f p.wide)
      (by decide) (by rw [call.rip]; decide) call.step
    obtain ⟨request,pending⟩ := certClockCall fv call cert
    refine .inr ⟨v,y,request,wv,pending,?_⟩
    intro b value edge response
    obtain ⟨r,back⟩ := pending.resume fv edge response
    have ds : Binary.Change v r floor (stackPtr s).toNat :=
      back.delta.expand pending.room (Nat.le_of_eq (congrArg BitVec.toNat sp))
    have ws : AckWrites v r (stackPtr s).toNat ((stackPtr s).toNat-48) :=
      AckWrites.stack back.delta pending.room (by rw [sp]; exact Nat.le_refl _) high (by rw [sp]; exact Nat.le_refl _)
    have qr := qv.keep cap ds (.inl (by decide)) (.inl (by decide))
      (.inl (Nat.le_trans (Nat.add_le_add_left cap _) (by decide)))
    have ar := (a.keep dv).keep ds
    have hr : At r 0xf64 :=
      ⟨back.frame.mapped,back.frame.ready,p.wide,back.frame.rip⟩
    obtain ⟨t,ht,wt,kt,dt,_⟩ := ackDeadline hr (ar.read (by decide)) (ar.write (by decide))
    have final := (writes.join ws).join (AckWrites.ofChange dt high (by unfold AckRange; intros; omega))
    have st : stackPtr t = stackPtr s := (kt 4 (by decide)).trans (back.sp.trans sp)
    have kt' : Kept r t := by
      intro j hj
      exact kt j ((show ∀ i ∈ preserved, i ∉ ([0] : List Reg) by decide) j hj)
    exact ⟨t,back.cert.join wt,⟨ht.mapped,p.wide,ht.ready,ht.ip,
      p.bank.next st final.change (Nat.le_refl _)⟩,st,
      thenKept (thenKept kept back.saved) kt',final,
      qr.keep cap dt (.inl (by decide)) (.inl (by decide))
        (.inl (Nat.le_trans (Nat.add_le_add_left cap _) (by decide)))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
