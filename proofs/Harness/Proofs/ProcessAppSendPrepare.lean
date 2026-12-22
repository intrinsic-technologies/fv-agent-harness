import Harness.Proofs.ProcessAppSendTest
import Harness.Proofs.ProcessAppSendEnter

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Secure
open Http.Cpu (At)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u root : Slot.CPU} {n : Nat} {vs : List Word} {xs : Bytes}

variable {a b q : Slot.CPU} {value : Clock.Reading}

structure Prepared (s q u : Slot.CPU) (vs : List Word) (xs : Bytes) (a b : Slot.CPU) : Prop where
  path : Path s q 0x175f
  call : Pushed q u 0x1e309 (pcAt 0x1764)
  step : ServiceStep q u
  point : Secure.Point u 0x1e309 5 (pcAt 0x1764 :: vs)
  same : SameTransport q u
  attempt : Secure.Attempt xs a b u
  distance : (stackPtr u).toNat + 8 = (stackPtr s).toNat
  failure : gpr u 3 = 0
  off : (stackPtr u).toNat ≤ (gpr u 6).toNat ∨
    (0x10016067c ≤ (gpr u 6).toNat ∧ (gpr u 6).toNat + (gpr u 2).toNat ≤ 0x1013e7db0)
  caller : Secure.Point q 0x175f 6 vs
  base : stackPtr q = stackPtr s
  returned : ∀ {t : Slot.CPU} {env : Environment Slot.Mem},
    ForeignReturn env .mbedtls_ssl_write u t →
      Secure.Point t 0x1764 6 vs ∧ WroteChunk env s t xs a b

theorem prepare (p : Secure.Point s 0x1744 6 vs) (r : Secure.Sending s xs)
    (sample : Clock.Response a b value) (now : gpr s 0 = value.ns) (live : timely s = true) :
    ∃ q u, Prepared s q u vs xs a b := by
  obtain ⟨q,hq,kq,stream,buf,size,len⟩ := AppSend.writeArgs p.here
  rw [r.remaining] at len
  have spq : stackPtr q = stackPtr s := kq 4 (by decide)
  have pq := p.after (.same hq.mem) hq.ready hq.ip spq
  obtain ⟨u,call⟩ := pq.here.call pq.bank.room 0x1e309 0x1764 0x1cba5
    (pinned175f p.wide) rfl rfl (by decide)
  obtain ⟨pu,du,fu,dist⟩ := pq.push call
  rw [spq] at du dist
  have delta := (Delta.same hq.mem).join du
  have moved := r.payload.move delta (by omega)
  have args : WriteArgs u (xs.take (part xs)) := by
    have l : (xs.take (part xs)).length = part xs := by rw [List.length_take,part]; omega
    refine ⟨by rw [call.keep 7 (by decide),stream,r.stream],?_,?_,?_⟩
    · rw [call.keep 6 (by decide),buf]
      exact moved.bytes.take _
    · rw [call.keep 2 (by decide),size,len,l]; rfl
    · rw [l,part]; have := r.more; omega
  have attempt : Secure.Attempt xs a b u := by
    have m := Binary.store call.mem (Nat.le_trans pq.bank.room.low MemoryLayout.limit_le)
    rw [← call.sp] at m
    refine ⟨args,(((flags_same hq.mem).then fu).byte (a := verifiedAddr) (.inl rfl)).trans
      r.verified,value,sample,?_⟩
    unfold timely at live
    rw [loadBelow (x := deadlineAddr) (n := 64) m (Nat.le_trans (by decide) pu.top)
        (Nat.le_of_lt (stackPtr u).isLt),
      loadBelow (x := finishByAddr) (n := 64) m (Nat.le_trans (by decide) pu.top)
        (Nat.le_of_lt (stackPtr u).isLt),hq.mem,← now]
    exact live
  have checked := ServiceStep.ofStep pq.here (op175f p.wide) ⟨pq.rip,pq.bank.room⟩
    (pinned175f p.wide) call.step (flow := by rw [call.rip]; decide)
  refine ⟨q,u,hq,call,checked,pu,sameStack pq call pu.top,attempt,dist,?_,?_,pq,spq,?_⟩
  · rw [call.keep 3 (by decide),kq 3 (by decide),r.failed]
  · rw [call.keep 6 (by decide),buf,call.keep 2 (by decide),size,len]
    rcases moved.off with stack | ⟨lo,hi⟩
    · exact .inl stack
    · exact .inr ⟨lo,Nat.le_trans
        (Nat.add_le_add (Nat.le_refl _) (Nat.min_le_left xs.length 16384)) hi⟩
  intro t env res
  have ch := delta.join (res.delta.widen (by omega))
  have sp : stackPtr t = stackPtr s := by
    rw [res.sp,call.sp,pushAddr,BitVec.sub_add_cancel,spq]
  refine ⟨p.after ch res.ready (res.rip.trans pu.bank.top) sp,
    ⟨⟨u,Mixed.prepend ((forget hq.walk).join (walk_one call.step)) (.external pu.rip res.event),attempt⟩,
      ch,((flags_same hq.mem).then fu).then res.flags,sp,?_,?_⟩⟩
  · intro j hj ne
    have free : ∀ j ∈ preserved, j ≠ 13 → j ∉ ([0,2,6,7,13] : List Reg) := by decide
    rw [res.kept j hj,singleKept call.keep j hj,kq j (free j hj ne)]
  · rw [res.kept 13 (by decide),call.keep 13 (by decide)]; exact len

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
