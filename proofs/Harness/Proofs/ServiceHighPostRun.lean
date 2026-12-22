import Harness.Proofs.ServiceHighPostEntry
import Harness.Proofs.ServiceHighPostFlow
import Harness.Proofs.ProcessTransportCursorApp

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops
open Secure (globalEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k : Nat} {s u : Slot.CPU} {key body : Bytes} {z : Socket}

theorem Opening.service (h : Opening s u) (f : Saved s 0x1a82 6 [pcAt 0x4aed]) :
    ServiceWalk s u := by
  obtain ⟨a,push,path⟩ := h
  have step := ServiceStep.ofStep (savedAt f) (op1a82 f.wide) ⟨f.rip,f.bank.room⟩
    (pinned1a82 f.wide) push.step (flow := by rw [push.rip]; decide)
  exact .cons step (by rw [push.rip]; decide) (by rw [push.rip]; decide) path.service

theorem run (start : AppWalk.SecureStart) (turn : AppEntry.Turn) (buffer : BufferGuest)
    (send : AppSend.Run) (response : HighHttp.ResponseWalk) (erase : HighMain.PostErases)
    (finish : AppFinish.Walk) : Run := by
  intro r ed k n t z root caller s loop wire pin horizon first view tls forms dispatch sends
    link rest post
  have keyed : Main.bootKey r k ≠ none := by
    intro eq
    have valid := post.source.valid
    rw [eq] at valid
    contradiction
  have p : Premises r ed k t := ⟨pin,horizon,first,view,tls,forms,dispatch,sends,keyed⟩
  have rt : Routines := ⟨start,turn,buffer,send,response,erase,finish⟩
  have high : globalEnd + 2304 ≤ (stackPtr s).toNat := by
    have := post.source.ctx.stack
    have := post.call.distance
    change 0x103ef1000 + 2304 ≤ _
    omega
  obtain ⟨u,entry,path⟩ := HighPost.enterStart post.ready
  have f := post.ready.input.frame
  rcases link.servicePath horizon view forms (path.service f)
      (by rw [f.rip,entry.point.rip]; decide) with done | ⟨j,step,next⟩
  · exact .inl done
  obtain ⟨room,same,cleared,address⟩ := startArgs entry high rest post.source.valid
  have socket := rest.socket.preserve link.reach.tracked.valid.1 same
  rcases start pin horizon view tls forms dispatch sends keyed next socket rest.idle cleared
      address entry.point entry.arg entry.access entry.room room with
    done | ⟨m,y,v,ok,lt,back,h⟩
  · exact .inl done
  obtain ⟨q,delta⟩ := resumeStart entry h.here h.sp h.kept h.delta
  have later := Nat.le_trans (Nat.le_of_lt step) (Nat.le_of_lt lt)
  cases ok with
  | false =>
    have no : dword v 0 = 0 := by rw [dword,h.answer]; rfl
    exact HighPost.reject rt p high later back (.failedStart h) q.frame delta (.inl rfl)
      no (fun ne => (ne rfl).elim)
  | true =>
    have yes : dword v 0 ≠ 0 := by rw [dword,h.answer]; decide
    rcases h.connection with ⟨bad,_⟩ | ⟨connected,started,⟨peer,session⟩,eligible,can⟩
    · contradiction
    exact HighPost.beginTurn rt p post.ready high later
      ⟨session,eligible,started,connected⟩ (can rfl) q delta yes

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPost
