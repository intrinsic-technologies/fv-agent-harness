import Harness.Proofs.ServiceHighPostPrivateCalls
import Harness.Proofs.ServiceHighPostMoves

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http Http.Cpu ServiceElf.Ops
open Secure (globalEnd Point)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body : Bytes} {ra : Word}

open Secure (Delta Turned verifiedAddr deadlineAddr)

variable [StackModel σ] [Separate σ]

theorem turnEntry (q : BeforeHeader root s ra 0x1af5 key body) (yes : dword s 0 ≠ 0) :
    ∃ u, ProtectedWalk s u ∧ Point u 0x12d6 7 [pcAt 0x1b00] ∧
      CallEffect s u ∧
      ∀ {env : Secure.Environment σ} {t : X86.State σ} {v : Clock.Reading},
        Turned env u t v → Begun env root s t ra key body v := by
  have p := q.frame.point
  obtain ⟨a,u,path,c,keep,zero⟩ := Private.beginCall (savedAt p.toFrame) yes p.bank.room
    (by have := p.high; omega)
  obtain ⟨point,d,dist,sp⟩ := q.frame.descend c (n := 7) (by decide)
  have push := Binary.store c.store (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← c.sp] at push
  refine ⟨u,path,point,⟨d,push.expand (Nat.le_refl _) (Nat.le_of_eq dist),dist⟩,?_⟩
  intro env t v r
  obtain ⟨es,w⟩ := r.path
  have flags := (Secure.flags_stack push point.top).then r.flags
  have moved := turnDelta r point.high
  have delta := (PostDelta.tls d).join (moved.widen (by omega))
  have here : At t 0x1b00 := ⟨point.toFrame.next moved.change (by decide),r.ready,
    point.wide,r.rip.trans point.bank.top⟩
  have aligned := r.sp.trans sp
  refine ⟨⟨es,w.prepend c.walk⟩,⟨a,u,c,r⟩,delta,aligned,q.carry here delta aligned ?_,
    (r.kept 3 (by decide)).trans zero,flags,?_⟩
  · intro j hj
    have off := (show ∀ j ∈ ([5,12,13,14,15] : List Reg),
      j ∈ preserved ∧ j ∉ ([4] : List Reg) ∧ j ∉ ([3] : List Reg) by decide) j hj
    rw [r.kept j off.1,c.push.keep j off.2.1,keep j off.2.2]
  · intro ok
    have ans : gpr t 0 = 1 := by
      rw [dword,r.answer] at ok
      rw [r.answer]
      split
      · rfl
      · split at ok <;> contradiction
    obtain ⟨vf,_,_,len⟩ := r.exactDeadline ans
    exact ⟨(r.flags.byte (.inl rfl)).trans vf,len⟩

theorem bodyEntry (q : AfterSend root s ra 0x1bbb body) (yes : dword s 0 ≠ 0) :
    ∃ u, ProtectedWalk s u ∧ Point u 0x16fd 13 [pcAt 0x1bca] ∧
      CallEffect s u ∧ Http.Cpu.BodyAt u (gpr u 7) body ∧
      (gpr u 6).toNat = body.length ∧
      stackPtr u + 8 = stackBuf u ∧
      ∀ {env : Secure.Environment σ} {t : X86.State σ} {ok : Bool},
        Secure.Sent env u t body ok →
        Transmission env s t body ok ∧ AfterSend root t ra 0x1bca body := by
  have p := q.frame.point
  obtain ⟨a,u,path,c,keep,dest,num⟩ := Private.bodyCall (savedAt p.toFrame) yes p.bank.room
    (by have := p.high; omega)
  obtain ⟨point,d,dist,sp⟩ := q.frame.descend c (n := 13) (by decide)
  have args : Http.Cpu.BodyAt u (gpr u 7) body := by
    rw [dest]; exact (PostDelta.tls d).moveBody q.payload
  have len : (gpr u 6).toNat = body.length := by
    have bound := args.bound
    unfold bodyMax at bound
    rw [num,q.length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have push := Binary.store c.store (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← c.sp] at push
  have fixed := c.regs keep (by decide)
  have aligned : stackPtr u + 8 = stackBuf u := by
    rw [sp,q.frame.aligned,stackBuf,stackBuf,fixed 5 (by decide)]
  refine ⟨u,path,point,⟨d,push.expand (Nat.le_refl _) (Nat.le_of_eq dist),dist⟩,args,len,aligned,?_⟩
  intro env t ok r
  have tr := transmission c.walk (d.widen (by omega)) (Secure.flags_stack push point.top) dist sp r
  have here : At t 0x1bca :=
    ⟨point.toFrame.next r.delta.change (by decide),r.ready,point.wide,
      r.rip.trans point.bank.top⟩
  have frame := q.frame.change here tr.delta.change (Nat.le_refl _) tr.sp
    ((r.kept 5 (by decide)).trans (fixed 5 (by decide)))
  refine ⟨tr,frame,?_,?_,?_,?_⟩
  · rw [r.kept 15 (by decide),fixed 15 (by decide)]
    exact (PostDelta.tls tr.delta).moveBody q.payload
  · rw [r.kept 12 (by decide),c.push.keep 12 (by decide),keep 12 (by decide),q.length]
  · rw [r.kept 14 (by decide),fixed 14 (by decide),q.output]
  · rw [r.kept 3 (by decide),fixed 3 (by decide),q.zero]

theorem responseEntry (p : PostReady root ra key body)
    (q : AfterSend root s ra 0x1bca body) (yes : dword s 0 ≠ 0)
    (before : PostDelta root s (stackPtr root).toNat) :
    ∃ u, ProtectedWalk s u ∧ ResponseInput u (pcAt 0x1bd6) ∧
      CallEffect s u ∧ PostDelta root u (stackPtr root).toNat ∧
      ∀ {t : X86.State σ}, ReadyToStep t → t.RIP = pcAt 0x1bd6 →
        stackPtr t = stackPtr u + 8 → Kept u t →
        ResponseDelta u t (stackPtr u).toNat → PostFrame root t ra 0x1bd6 := by
  have frame := q.frame
  have high := frame.dist
  obtain ⟨a,u,path,c,keep,dest⟩ := Private.responseCall frame.point.here yes frame.point.bank.room
    (by have := frame.point.high; omega)
  obtain ⟨point,d,dist,sp⟩ := frame.descend c (n := 33) (by decide)
  have moved := before.join (PostDelta.tls (d.widen (by omega)))
  have st := p.stack.move moved.change
  have push := Binary.store c.store (Nat.le_trans frame.point.bank.room.low MemoryLayout.limit_le)
  rw [← c.sp] at push
  refine ⟨u,path,⟨point,Nat.lt_of_lt_of_le (by decide) point.wide,dest.trans q.output,
    p.parser.move moved,fun x n size l r => st x n size (by omega) (by omega),
    p.input.literals.move moved.change (by decide)⟩,
    ⟨d,push.expand (Nat.le_refl _) (Nat.le_of_eq dist),dist⟩,moved,?_⟩
  intro t ready rip rsp kept delta
  have here : At t 0x1bd6 :=
    ⟨point.toFrame.next delta.change (by decide),ready,point.wide,rip⟩
  have ch := d.change.then (delta.widen (by omega)).change
  exact frame.change here ch (by omega) (rsp.trans sp)
    ((kept 5 (by decide)).trans ((c.push.keep 5 (by decide)).trans (keep 5 (by decide))))

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost.Private
