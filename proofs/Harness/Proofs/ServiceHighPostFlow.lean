import Harness.Proofs.ServiceHighPostLink

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Controller (Edition)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu
open Secure (globalEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {ed : Edition} {k n m t : Nat}
  {s root : Slot.CPU} {z : Socket} {peer : Peer} {key body : Bytes}

theorem readResponse (rt : Routines) (p : Premises r ed k t)
    (ready : PostReady root (pcAt 0x4aed) key body)
    (high : globalEnd + 2304 ≤ (stackPtr root).toNat)
    (le : n ≤ m) (h : Online r k m t z peer s) (can : QueueProof.Clear z s)
    (q : AfterSend root s (pcAt 0x4aed) 0x1bca body)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n t root := by
  obtain ⟨u,path,args,push,moved,back⟩ := responseEntry ready q yes d
  rcases h.advance p can path push.stack args.point.top with done | ⟨j,step,entry,empty⟩
  · exact .inl done
  rcases rt.response p.pin p.horizon p.view p.library p.keyed p.forms p.dispatch p.sends
      entry.session empty args with done | ⟨l,y,other,v,raw,lt,session,eligible,_,result⟩
  · exact .inl done
  have frame := back result.ready result.rip result.sp result.kept result.delta
  obtain ⟨w,trail,clean,ans⟩ := HighPost.parsed frame
  have bound : (stackPtr u).toNat ≤ (stackPtr root).toNat := by
    have := q.frame.dist
    have := push.dist
    omega
  have arrived := entry.restart session eligible result.delta.flags
  exact HighPost.close rt p high (Nat.le_trans le (Nat.le_trans step (Nat.le_of_lt lt))) session.link
    arrived.finishable trail (.parsed clean moved result trail ans bound)

theorem sendBody (rt : Routines) (p : Premises r ed k t)
    (ready : PostReady root (pcAt 0x4aed) key body)
    (high : globalEnd + 2304 ≤ (stackPtr root).toNat)
    (le : n ≤ m) (h : Online r k m t z peer s) (can : QueueProof.Clear z s)
    (q : AfterSend root s (pcAt 0x4aed) 0x1bbb body)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n t root := by
  obtain ⟨u,path,point,push,args,len,back⟩ := bodyEntry q yes
  rcases h.advance p can path push.stack point.top with done | ⟨j,step,entry,empty⟩
  · exact .inl done
  rcases rt.send (ra := 0x1bca) p.pin p.horizon p.view p.forms p.dispatch p.sends p.library
      p.keyed entry.session empty (by decide) point args.src len
      (Nat.le_trans args.high (by decide))
      (.inr ⟨Nat.le_trans (by decide) args.low,Nat.le_trans args.high (by decide)⟩) with
    done | ⟨l,y,other,v,ok,lt,session,eligible,resume,sent⟩
  · exact .inl done
  obtain ⟨tr,after⟩ := back sent
  have moved := d.join ((PostDelta.tls tr.delta).widen (by have := q.frame.dist; omega))
  have arrived := h.restart session eligible tr.flags
  have later := Nat.le_trans le (Nat.le_trans step (Nat.le_of_lt lt))
  by_cases no : dword v 0 = 0
  · exact HighPost.reject rt p high later session.link arrived.finishable after.frame moved
      (.inr (.inr (.inr rfl))) no (fun _ => after.zero)
  have success : ok = true := by
    cases ok
    · exact (no (by rw [dword,sent.answer]; rfl)).elim
    · rfl
  exact readResponse rt p ready high later arrived (resume success) after moved no

theorem sendRequest (rt : Routines) (p : Premises r ed k t)
    (ready : PostReady root (pcAt 0x4aed) key body)
    (high : globalEnd + 2304 ≤ (stackPtr root).toNat)
    (le : n ≤ m) (h : Online r k m t z peer s) (can : QueueProof.Clear z s)
    (q : BeforeHeader root s (pcAt 0x4aed) 0x1b00 key body)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0)
    (zero : gpr s 3 = 0) : Outcome r k n t root := by
  obtain ⟨a,u,path,args⟩ := headerEntry rt.buffer q yes
  have low : globalEnd ≤ (stackPtr s).toNat - 64 := by have := q.frame.point.high; omega
  rcases h.advance p can path args.change low with done | ⟨j,step,entry,empty⟩
  · exact .inl done
  rcases rt.send (ra := 0x1bbb) p.pin p.horizon p.view p.forms p.dispatch p.sends p.library
      p.keyed entry.session empty (by decide) args.point args.payload args.len args.fit
      (.inl args.off) with done | ⟨l,y,other,v,ok,lt,session,eligible,resume,sent⟩
  · exact .inl done
  obtain ⟨tr,after⟩ := resumeHeader q zero args sent
  have moved := d.join ((PostDelta.tls tr.delta).widen (by have := q.frame.dist; omega))
  have arrived := h.restart session eligible tr.flags
  have later := Nat.le_trans le (Nat.le_trans step (Nat.le_of_lt lt))
  by_cases no : dword v 0 = 0
  · exact HighPost.reject rt p high later session.link arrived.finishable after.frame moved
      (.inr (.inr (.inl rfl))) no (fun _ => after.zero)
  have success : ok = true := by
    cases ok
    · exact (no (by rw [dword,sent.answer]; rfl)).elim
    · rfl
  exact sendBody rt p ready high later arrived (resume success) after moved no

theorem beginTurn (rt : Routines) (p : Premises r ed k t)
    (ready : PostReady root (pcAt 0x4aed) key body)
    (high : globalEnd + 2304 ≤ (stackPtr root).toNat)
    (le : n ≤ m) (h : Online r k m t z peer s) (can : QueueProof.Clear z s)
    (q : BeforeHeader root s (pcAt 0x4aed) 0x1af5 key body)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n t root := by
  obtain ⟨u,path,point,push,back⟩ := turnEntry q yes
  rcases h.advance p can path push.stack point.top with done | ⟨j,step,entry,empty⟩
  · exact .inl done
  rcases rt.turn p.horizon p.view p.forms p.dispatch entry.session.link point
      (push.change.write (d.change.write ready.start.deadline)) with
    done | ⟨l,v,value,lt,link,result,same,quiet⟩
  · exact .inl done
  have b := back result
  have moved := d.join (b.delta.widen (by have := q.frame.dist; omega))
  have arrived := h.restart (entry.session.preserve p.view link same)
    (entry.eligible.preserve (Nat.le_of_lt lt) same quiet) b.flags
  have later := Nat.le_trans le (Nat.le_trans step (Nat.le_of_lt lt))
  by_cases no : dword v 0 = 0
  · exact HighPost.reject rt p high later link arrived.finishable b.here.frame moved
      (.inr (.inl rfl)) no (fun _ => b.zero)
  exact sendRequest rt p ready high later arrived (empty.preserve same) b.here moved no b.zero

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
