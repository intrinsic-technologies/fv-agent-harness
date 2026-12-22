import Harness.Proofs.ProcessTransportPollAckGuard
import Harness.Proofs.ProcessTransportPollCommit
import Harness.Proofs.ProcessTransportPollReturn
import Harness.Proofs.ProcessTransportPollSave
import Harness.Proofs.ProcessTransportPollTimer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word}
    {q : Queue} {i j : Nat}

theorem AckWrites.grow {a b : Nat} (d : AckWrites s t i a) (le : i ≤ j)
    (small : b ≤ a) : AckWrites s t j b := by
  refine ⟨d.change.expand (Nat.le_refl _) le,?_⟩
  intro x out
  exact d.other x (by unfold AckRange at *; omega)

omit [Bindings] trans event in
private theorem queueSame (h : QueueAt s q) (e : t.external = s.external) : QueueAt t q :=
  ⟨by rw [e]; exact h.una,by rw [e]; exact h.nxt,by rw [e]; exact h.len,by rw [e]; exact h.buf⟩

omit [Bindings] in
private theorem restoreSp (x y : Word) (len : x.toNat + 24 = y.toNat) :
    x + 8 + 8 + 8 = y := by
  have lim := y.isLt
  rw [BitVec.add_assoc,BitVec.add_assoc,show (8 : Word) + (8 + 8) = 24 by decide,
    ← BitVec.toNat_inj,BitVec.toNat_add_of_lt] <;>
    simp only [show (24 : Word).toNat = 24 by rfl] <;> omega

structure AckReturned (s : X86.State σ) (vs : List Word) (q : Queue) (t : X86.State σ) : Prop where
  frame : Fr t 0x9e9 0 vs
  sp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  writes : AckWrites s t (stackPtr s).toNat ((stackPtr s).toNat-72)
  queue : QueueAt t q

variable [zone : SiteScope]
variable [StackModel σ] [Separate σ]

private theorem acceptedAck (env : Secure.Environment σ)
    (ack : UInt32) (p : Fr s 0xf0f (n+9) (pcAt 0x9e9 :: vs))
    (a : GlobalAccess s) (atQ : QueueAt s q)
    (cap : q.buf.length ≤ capacity) (live : q.flight ≤ q.buf.length)
    (arg : dword s 7 = ack.toBitVec) (count : (dword s 0).toNat = distance q.una ack)
    (accept : ¬ (distance q.una ack = 0 ∨ q.flight < distance q.una ack)) :
    AckRoute env s (AckReturned s vs (q.ack ack)) := by
  obtain ⟨b,cert,hb⟩ := ackSaves p
  have low := hb.frame.bank.free.low
  have high := p.bank.free.low
  have depth := hb.sp
  have stack := hb.delta.expand low (Nat.le_refl _)
  have qb := ackStack atQ cap stack
  have argB : dword b 7 = ack.toBitVec := by
    unfold dword
    rw [hb.keep 7 (by decide)]
    exact arg
  have deltaB : (dword b 0).toNat = distance q.una ack := by
    unfold dword
    rw [hb.keep 0 (by decide)]
    exact count
  obtain ⟨c,hc⟩ := ackCommit ack hb.frame (a.keep stack) qb cap live argB deltaB accept
  have cap' : (q.ack ack).buf.length ≤ capacity := by
    unfold Queue.ack
    rw [ite_eq_right accept]
    change (q.buf.drop _).length ≤ capacity
    rw [List.length_drop]
    omega
  have ac := (a.keep stack).keep hc.writes.change
  have timer := ackTimer env hc.frame ac hc.queue cap'
  apply AckRoute.prepend (cert.join hc.path)
  apply timer.bind
  intro d hd
  have kept : ∀ j ∈ ([12,13,15] : List Reg), gpr d j = gpr s j := by
    intro j ok
    obtain ⟨m,f⟩ := (show ∀ r ∈ ([12,13,15] : List Reg),
      r ∈ preserved ∧ r ∉ ([4,5] : List Reg) by decide) j ok
    rw [hd.kept j m,hc.live j ok,hb.keep j f]
  obtain ⟨e,fe,we,ke,se,me⟩ := ackRestore s hd.frame kept
  obtain ⟨t,ft,wt,kt,st,mt⟩ := ackReturn fe
  have dc : (stackPtr c).toNat ≤ (stackPtr s).toNat := by rw [hc.sp]; omega
  have writes : AckWrites s d (stackPtr s).toNat ((stackPtr s).toNat-72) :=
    ((AckWrites.stack hb.delta low (Nat.le_refl _) high (by omega)).join
      (hc.writes.grow (by omega) (by omega))).join (hd.writes.grow dc (by rw [hc.sp]; omega))
  have sp : stackPtr e = stackPtr s := by
    rw [se,hd.sp,hc.sp]
    exact restoreSp _ _ depth
  exact ⟨t,we.join wt,ft,by rw [st,sp],thenKept ke kt,
    writes.join (.still (mt.trans me)),queueSame hd.queue (mt.trans me)⟩

theorem onAckRoute (env : Secure.Environment σ) (ack : UInt32)
    (p : Fr s 0xef7 (n+9) (pcAt 0x9e9 :: vs)) (a : GlobalAccess s)
    (atQ : QueueAt s q) (cap : q.buf.length ≤ capacity) (live : q.flight ≤ q.buf.length)
    (arg : dword s 7 = ack.toBitVec) :
    AckRoute env s (AckReturned s vs (q.ack ack)) := by
  have entry : At s 0xef7 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨b,path,count,keep⟩ := ackGuard q ack entry arg
    (a.read (by decide)) (a.read (by decide)) atQ.una atQ.nxt
  have sp : stackPtr b = stackPtr s := keep 4 (by decide)
  have bank := p.bank.same sp path.mem
  have saved : Kept s b := by
    intro j hj
    exact keep j ((show ∀ r ∈ preserved, r ∉ ([0,1,2] : List Reg) by decide) j hj)
  by_cases reject : distance q.una ack = 0 ∨ q.flight < distance q.una ack
  · rw [ite_eq_left reject] at path
    have fb : Fr b 0xf76 (n+9) (pcAt 0x9e9 :: vs) :=
      ⟨path.mapped,p.wide,path.ready,path.ip,bank⟩
    obtain ⟨t,ft,wt,kt,st,mt⟩ := ackReturn fb
    have mem := mt.trans path.mem
    have unchanged : q.ack ack = q := by unfold Queue.ack; rw [ite_eq_left reject]
    rw [unchanged]
    exact .inl ⟨t,path.walk.join wt,ft,by rw [st,sp],thenKept saved kt,.still mem,
      queueSame atQ mem⟩
  · rw [ite_eq_right reject] at path
    have fb : Fr b 0xf0f (n+9) (pcAt 0x9e9 :: vs) :=
      ⟨path.mapped,p.wide,path.ready,path.ip,bank⟩
    have pass : dword b 7 = ack.toBitVec := by
      unfold dword
      rw [keep 7 (by decide)]
      exact arg
    have yes := acceptedAck env ack fb (a.same path.mem) (queueSame atQ path.mem)
      cap live pass count reject
    apply AckRoute.prepend path.walk
    apply yes.bind
    intro t ht
    have writes := ht.writes
    rw [sp] at writes
    exact ⟨t,.nil t,ht.frame,by rw [ht.sp,sp],thenKept saved ht.saved,
      (AckWrites.still path.mem).join writes,ht.queue⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
