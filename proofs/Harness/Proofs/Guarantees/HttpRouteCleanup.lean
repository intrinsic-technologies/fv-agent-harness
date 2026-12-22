import Harness.Proofs.Guarantees.HttpRouteLink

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

theorem cleanup {x : TlsExchange} (rt : Routines r k n)
    (p : Request r k n m key wire earlier root)
    (lo : m ≤ i) (prior : PostCalls r (k+m) (k+i))
    (parsed : BeforeCleanup r k m i key wire earlier x raw)
    (link : JournalLinked (k+i) r k i (k+n) (AppWalk.config r k) z s)
    (h : Finishable r k n i z s raw) (path : CertPath s v 0x1b5f)
    (q : HighPost.ToClean root v raw) : Outcome r k n m key wire earlier root := by
  obtain ⟨a,b,w,erase⟩ := rt.erase q.frame.cleanup
  have sim : Simulates r k (k+n) := fun {_ _} edge =>
    p.run.horizon.simulates p.run.view p.run.forms edge
  have hi := Nat.le_of_add_le_add_left link.bound
  have stopped := parsed.current.cut (s := root) lo hi prior
  rcases link.walkQuiet p.run.horizon sim (path.walk.join erase)
      (by rw [w.point.rip]; decide) with done | ⟨j,step,next,_⟩
  · exact stopped done
  have same : SameTransport s b :=
    SameTransport.trans (fun _ _ => by rw [path.mem]) (SameTransport.above w.patch.change (by decide))
  have connected : memLoad b.external connectedAddr 8 = memLoad s.external connectedAddr 8 := by
    rw [loadBefore w.patch.change connectedAddr 8 (by decide) (by decide),path.mem]
  have verified : memLoad b.external verifiedAddr 8 = memLoad s.external verifiedAddr 8 := by
    rw [loadBefore w.patch.change verifiedAddr 8 (by decide) (by decide),path.mem]
  have room : globalEnd + 344 ≤ (stackPtr b).toNat := by
    have := p.high
    have := q.frame.dist
    have := w.distance
    omega
  have live : memLoad b.external connectedAddr 8 = 1 →
      ∃ peer, JournalSession (k+i) r k j (k+n) (AppWalk.config r k) z peer b := by
    intro up
    obtain ⟨peer,session⟩ := h.live (connected.symm.trans up)
    exact ⟨peer,preserveSession session p.run next same⟩
  obtain ⟨ed,pin⟩ := p.run.pin
  have keyed : Main.bootKey r k ≠ none := by rw [p.keyed]; simp
  rcases rt.finish pin p.run.horizon p.run.first p.run.view p.run.tls keyed p.run.forms p.run.dispatch
      next w.point room (fun ok => connected.trans (h.verified (verified.symm.trans ok))) live with
    done | ⟨l,y,c,lt,back,finished⟩
  · exact stopped done
  obtain ⟨out,ret,result⟩ := q.finish (by unfold ArenaReady; rw [path.mem]; exact h.arena)
    (by rw [path.mem]; exact h.again) w finished
  rcases back.walkLast p.run.horizon sim ret (by rw [result.rip]; decide) with
    done | ⟨last,le,dest,_,src⟩
  · exact stopped done
  have moved : c.RIP ≠ out.RIP := by rw [finished.rip,result.rip]; decide
  exact parsed.complete p.fresh lo (by omega) prior dest (src moved) result

theorem reject {site : Nat} (rt : Routines r k n)
    (p : Request r k n m key wire earlier root)
    (out : Outgoing r k m i key wire earlier ws)
    (link : JournalLinked (k+i) r k i (k+n) (AppWalk.config r k) z s)
    (h : Finishable r k n i z s []) (q : PostFrame root s (pcAt 0x4aed) site)
    (delta : PostDelta root s (stackPtr root).toNat)
    (atTest : site = 0x1af5 ∨ site = 0x1b00 ∨ site = 0x1bbb ∨ site = 0x1bca)
    (no : dword s 0 = 0) (zero : site ≠ 0x1af5 → gpr s 3 = 0) :
    Outcome r k n m key wire earlier root := by
  obtain ⟨v,path,frame,ans⟩ := HighPost.failed q atTest no zero
  exact HttpRoute.cleanup rt p out.lower out.calls out.early link h path
    (.failed frame (delta.join (.tls (.same path.mem))) ans)

end Harness.Proofs.ServiceObservable.HttpRoute
