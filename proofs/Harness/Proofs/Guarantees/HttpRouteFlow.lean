import Harness.Proofs.Guarantees.HttpRouteCleanup

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline Harness.Proofs.Headline.Transport
open Harness.Spec.ServiceSecurity (setupOrder confirmation)
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http.Cpu
open Secure (globalEnd startedAddr connectedAddr verifiedAddr)

variable {r : KernelRun} {k n m i j : Nat} {key wire raw : Bytes}
    {earlier : List TlsExchange} {ws hs bs : List TlsWrite}
    {root s u v : Slot.CPU} {z y : Socket} {peer other : Peer}

theorem readResponse (rt : Routines r k n) (p : Request r k n m key wire earlier root)
    (h : Online r k n m i z peer s)
    (out : Outgoing r k m i key wire earlier (bs.reverse ++ hs.reverse))
    (first : PaidWrites r (k+m) (Http.header key wire.length) hs [])
    (last : PaidWrites r (k+m) wire bs [])
    (q : AfterSend root s (pcAt 0x4aed) 0x1bca wire)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n m key wire earlier root := by
  obtain ⟨u,path,args,push,moved,back⟩ := HighPost.responseEntry p.ready q yes d
  rcases h.advance p out path (by rw [args.point.rip]; decide) push.stack args.point.top with
    done | ⟨j,_,entry,before⟩
  · exact done
  rcases responsePhase (root := root) rt.response before first last entry.session args with
    done | ⟨l,y,other,v,x,raw,lt,session,result,prior,parsed⟩
  · exact done
  have frame := back result.ready result.rip result.sp result.kept result.delta
  obtain ⟨w,trail,clean,ans⟩ := HighPost.parsed frame
  have bound : (stackPtr u).toNat ≤ (stackPtr root).toNat := by
    have := q.frame.dist
    have := push.dist
    omega
  have arrived := entry.move (Nat.le_of_lt lt) session result.delta.flags
  exact HttpRoute.cleanup rt p (Nat.le_trans before.lower (Nat.le_of_lt lt)) prior parsed session.link
    arrived.finishable trail (.parsed clean moved result trail ans bound)

theorem sendBody (rt : Routines r k n) (p : Request r k n m key wire earlier root)
    (h : Online r k n m i z peer s) (out : Outgoing r k m i key wire earlier hs.reverse)
    (first : PaidWrites r (k+m) (Http.header key wire.length) hs [])
    (q : AfterSend root s (pcAt 0x4aed) 0x1bbb wire)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n m key wire earlier root := by
  obtain ⟨u,path,point,push,args,len,back⟩ := HighPost.bodyEntry q yes
  rcases h.advance p out path (by rw [point.rip]; decide) push.stack point.top with
    done | ⟨j,step,entry,before⟩
  · exact done
  rcases sendPhase (root := root) (ra := 0x1bca) rt.send p.run p.keyed before entry.session
      (by decide) point args.src len (Nat.le_trans args.high (by decide))
      (.inr ⟨Nat.le_trans (by decide) args.low,Nat.le_trans args.high (by decide)⟩)
      entry.setup entry.verified (fun _ cut => bodyOrder first cut) with
    done | ⟨l,y,other,v,ok,ds,lt,session,sent,written,paid⟩
  · exact done
  obtain ⟨tr,after⟩ := back sent
  have moved := d.join ((PostDelta.tls tr.delta).widen (by have := q.frame.dist; omega))
  have arrived := h.move (Nat.le_trans step (Nat.le_of_lt lt)) session tr.flags
  cases ok with
  | false =>
    exact HttpRoute.reject rt p written session.link arrived.finishable after.frame moved
      (.inr (.inr (.inr rfl))) (tr.check.mpr rfl) (fun _ => after.zero)
  | true =>
    exact HttpRoute.readResponse rt p arrived written first (paid rfl) after moved
      (fun bad => Bool.noConfusion (tr.check.mp bad))

theorem sendHeader (rt : Routines r k n) (p : Request r k n m key wire earlier root)
    (h : Online r k n m i z peer s) (out : Outgoing r k m i key wire earlier [])
    (q : BeforeHeader root s (pcAt 0x4aed) 0x1b00 key wire)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0)
    (zero : gpr s 3 = 0) : Outcome r k n m key wire earlier root := by
  obtain ⟨a,u,path,args⟩ := HighPost.headerEntry rt.buffer q yes
  have low : globalEnd ≤ (stackPtr s).toNat - 64 := by have := q.frame.point.high; omega
  rcases h.advance p out path (by rw [args.point.rip]; decide) args.change low with
    done | ⟨j,step,entry,before⟩
  · exact done
  rcases sendPhase (root := root) (ra := 0x1bbb) rt.send p.run p.keyed before entry.session
      (by decide) args.point args.payload args.len args.fit (.inl args.off)
      entry.setup entry.verified (fun _ cut => headerOrder (wire := wire) cut) with
    done | ⟨l,y,other,v,ok,ds,lt,session,sent,written,paid⟩
  · exact done
  rw [List.append_nil] at written
  obtain ⟨tr,after⟩ := HighPost.resumeHeader q zero args sent
  have moved := d.join ((PostDelta.tls tr.delta).widen (by have := q.frame.dist; omega))
  have arrived := h.move (Nat.le_trans step (Nat.le_of_lt lt)) session tr.flags
  cases ok with
  | false =>
    exact HttpRoute.reject rt p written session.link arrived.finishable after.frame moved
      (.inr (.inr (.inl rfl))) (tr.check.mpr rfl) (fun _ => after.zero)
  | true =>
    exact HttpRoute.sendBody rt p arrived written (paid rfl) after moved
      (fun bad => Bool.noConfusion (tr.check.mp bad))

theorem beginTurn (rt : Routines r k n) (p : Request r k n m key wire earlier root)
    (h : Online r k n m i z peer s) (out : Outgoing r k m i key wire earlier [])
    (q : BeforeHeader root s (pcAt 0x4aed) 0x1af5 key wire)
    (d : PostDelta root s (stackPtr root).toNat) (yes : dword s 0 ≠ 0) :
    Outcome r k n m key wire earlier root := by
  obtain ⟨u,path,point,push,back⟩ := HighPost.turnEntry q yes
  rcases h.advance p out path (by rw [point.rip]; decide) push.stack point.top with
    done | ⟨j,step,entry,before⟩
  · exact done
  rcases rt.turn p.run.horizon p.run.view p.run.forms entry.session.link point
      (push.change.write (d.change.write p.ready.start.deadline)) with
    done | ⟨l,v,value,lt,link,result,same⟩
  · exact before.current.cut before.lower (Nat.le_of_add_le_add_left entry.session.link.bound)
      before.calls done
  have b := back result
  have moved := d.join (b.delta.widen (by have := q.frame.dist; omega))
  have session := preserveSession entry.session p.run (restart link) same
  have arrived := h.move (Nat.le_trans step (Nat.le_of_lt lt)) session b.flags
  have next := before.move (Nat.le_of_lt lt) link
  by_cases no : dword v 0 = 0
  · exact HttpRoute.reject rt p next session.link arrived.finishable b.here.frame moved
      (.inr (.inl rfl)) no (fun _ => b.zero)
  exact HttpRoute.sendHeader rt p arrived next b.here moved no b.zero

end Harness.Proofs.ServiceObservable.HttpRoute
