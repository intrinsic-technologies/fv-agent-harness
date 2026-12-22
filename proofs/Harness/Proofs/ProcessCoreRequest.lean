import Harness.Proofs.ProcessCorePorts

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Gate JobChannel.CoreTransfer JobChannel.Controller.Writing
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open scoped JobChannel.Controller.Slot2
open Core (CPU)

variable {P : Prop} {r : KernelRun} {k n off ret turn : Nat} {ed : Edition}
  {s a caller origin : CPU} {q : Ports} {x : BitVec 64} {data d : Bytes}
  {keys : List Bytes} {cfg : Harness.Config}

theorem Missing.putRequest (h : Missing r k n P s q) (run : Replay r k n ed P)
    (go : Controller.Dispatch (Built.image ed) s caller a off ret [] .request x data)
    (space : Storage s) (sp : stackPtr s = driveSP)
    (fail : ∀ {w : CPU}, Resumed (Built.image ed) s w ret 2 →
      ∃ u, Exit (Built.image ed) w u 2)
    (range : 0x100002000 ≤ x.toNat ∧ x.toNat + data.length ≤ 0x100348000)
    (inside : internal (pcAt off).toNat := by decide)
    (dead : Compiled.incoming (pcAt ret) = 0 := by kernel_rfl) :
    ∃ w q', Resumed (Built.image ed) s w ret 0 ∧ Missing r k n P w q' := by
  have inv := go.invocation
  have offer : Offer (Built.image ed) s caller a off ret .request x data :=
    ⟨⟨inv.start.toPlaced,space.move (Scratch.still go.setup.mem).change,
      go.same.trans sp⟩,(CheckedTravel.path go.setup.encoded).join
        (CheckedTravel.step inv.start.rip inv.call.checked inside),.still go.setup.mem,inv⟩
  obtain ⟨rs,w,unused,c,e,more⟩ := h.request run offer.route inv offer.atCall.depth range dead
  have initial : Outbox.Ready (produced q.request ++ []) q.request := by
    rw [List.append_nil]; exact h.1.request.ready
  obtain ⟨sent,pending,session,_⟩ := Outbox.account (inv.checked rs).plain inv.caller rfl e initial
  have resume : ∀ {rc : BitVec 64}, CoreTransfer.Returned a w rc →
      Resumed (Built.image ed) s w ret rc := by
    intro rc ret_
    have post := offer.resume session ret_ (by intro bad; contradiction)
    exact ⟨post.point,offer.memory.join post.scratch,thenKept go.kept post.kept,
      by rw [post.offset,go.setup.mem],post.rc⟩
  have fin := (inv.admits session).endState
  cases status : (Harness.transfer data (rs.map Signal.outcome)).status <;> rw [status] at fin
  · exact ⟨w,_,resume fin.2,more⟩
  · obtain ⟨_,exit⟩ := fail (resume fin.2)
    exact (more.endAt run exit).elim
  · exact (Bool.noConfusion (show true = false from fin.1))

theorem Missing.sendRequest (h : Missing r k n P s q) (run : Replay r k n ed P)
    (p : Sending (Built.image ed) ed cfg origin s keys turn d)
    (f : Text (Built.image ed) ed) (driver : Driver (Built.image ed) ed) :
    ∃ w q', Awaiting (Built.image ed) ed cfg origin w keys turn d ∧ Missing r k n P w q' := by
  obtain ⟨_,_,head⟩ := offerHeader f p.ready.point p.ready.high p.ready.addr p.ready.head
  obtain ⟨t,q₁,ret_,next⟩ := h.putRequest run head p.space p.depth
    (fun ret => failRequestHeader f driver p.context.saved ret)
    (by change _ ∧ headerAddr.toNat + 5 ≤ _; decide)
  obtain ⟨a,go,body⟩ := p.payload f ret_
  obtain ⟨_,_,more⟩ := offerBody f (body.point.frame 2) body.buf body.size
  obtain ⟨u,q₂,ok,tail⟩ := (next.travel run go).putRequest run more
    body.point.space body.point.depth
    (fun ret => failRequestBody f driver body.context.saved body.io ret)
    ⟨by decide,Nat.le_trans (Nat.add_le_add_left body.buf.size _) (by decide)⟩
  obtain ⟨w,path,wait⟩ := body.listen f ok
  exact ⟨w,q₂,wait,tail.travel run path⟩

end JobChannel.HTTPS.Agent.ProcessCore
