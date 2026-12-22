import Harness.Proofs.Guarantees.HttpRouteOrder
import Harness.Proofs.AppWalkPost
import Harness.Proofs.Guarantees.ReplyHistoryParsed

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline
open JobChannel (Bytes)
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open Harness.Proofs.ReplyHistory (Joined Parsed)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j k m l d : Nat} {key wire raw : Bytes}
    {earlier : List TlsExchange} {hs bs : List TlsWrite} {blocks parser : List Bytes}
    {x : TlsExchange} {s u : Slot.CPU}

structure BeforeCleanup (r : KernelRun) (k m j : Nat) (key wire : Bytes)
    (earlier : List TlsExchange) (x : TlsExchange) (raw : Bytes) : Prop where
  record : tlsAttempts r k j = earlier ++ [x]
  tick : x.tick = k+m
  body : x.body = wire
  order : SendOrder r key x
  parse : ∃ i parser, x.tick ≤ i ∧ Joined r i (k+j) parser x.reads.reverse ∧
    Http.Cpu.AllBlocksUsed parser ∧ raw = Http.response parser

theorem BeforeCleanup.early (le : m ≤ j)
    (record : tlsAttempts r k j = earlier ++ [x])
    (tick : x.tick = k+m) (body : x.body = wire)
    (calls : SendOrder r key x) (empty : x.reads = []) :
    BeforeCleanup r k m j key wire earlier x [] := by
  refine ⟨record,tick,body,calls,k+j,[],by omega,?_,?_,?_⟩
  · rw [empty,List.reverse_nil]
    exact .quiet (Nat.le_refl _) (fun _ lo hi => by omega)
  · intro mode mid result last head
    have no : Http.readHead ⟨[],[],0⟩ = none := rfl
    rw [no] at head
    contradiction
  · rfl

theorem beforeCleanupOfReads (le : m ≤ i) (record : tlsAttempts r k i = earlier ++
      [{tick := k+m, body := wire, writes := bs.reverse ++ hs.reverse}])
    (first : PaidWrites r (k+m) (Http.header key wire.length) hs [])
    (last : PaidWrites r (k+m) wire bs [])
    (reads : ReadSpan r (k+i) (k+j) blocks)
    (joined : Joined r (k+i) (k+j) parser blocks)
    (used : Http.Cpu.AllBlocksUsed parser) :
    ∃ x, BeforeCleanup r k m j key wire earlier x (Http.response parser) := by
  obtain ⟨x,hx,tick,body,calls,eq⟩ := readOrder record first last reads
  exact ⟨x,hx,tick,body,calls,k+i,parser,by omega,by rw [eq]; exact joined,used,rfl⟩

theorem BeforeCleanup.current (h : BeforeCleanup r k m j key wire earlier x raw) :
    Current r k j (k+m) key wire earlier :=
  ⟨x,h.record,h.tick,h.body,h.order⟩

private theorem status (dest : Boundary r (d+1) u) (back : AppWalk.PostBack s u raw) :
    Kernel.Spec.Machine.dword (r.state (d+1)).cpu 0 = 0 ↔ raw = [] := by
  have reg : JobChannel.Gate.gpr u 0 = Kernel.Spec.Machine.gpr (r.state (d+1)).cpu 0 :=
    dest.agree.regs.gpr ⟨0,by decide⟩
  have small := back.bound
  have size : (Kernel.Spec.Machine.dword (r.state (d+1)).cpu 0).toNat = raw.length := by
    rw [Kernel.Spec.Machine.dword,← reg,back.answer,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  rw [← BitVec.toNat_inj,size]
  exact List.length_eq_zero_iff

theorem BeforeCleanup.finish (h : BeforeCleanup r k m j key wire earlier x raw)
    (fresh : tlsAttempts r k m = earlier ++ [{tick := k+m, body := wire}])
    (le : k+j ≤ d) (stop : k+l = d+1) (silent : JournalQuiet r (k+j) (d+1))
    (src : serviceUser r d = true) (dest : Boundary r (d+1) u)
    (back : AppWalk.PostBack s u raw) :
    tlsAttempts r k l = earlier ++ [x] ∧ Parsed r x d raw := by
  have quiet : JournalQuiet r (k+j) (k+l) := by rw [stop]; exact silent
  have record := (quiet.same (by omega)).trans h.record
  have post : serviceArrival r d ServiceSite.postResume = true :=
    arrival_iff.mpr ⟨src,serviceUser_iff.mpr dest.user,dest.agree.regs.rip.symm.trans back.rip⟩
  obtain ⟨i,bs,lo,read,used,eq⟩ := h.parse
  exact ⟨record,post,fun a low high => noSecondPost fresh record a (by rw [← h.tick]; exact low)
    (by omega),status dest back,i,k+j,bs,lo,le,read,used,eq,silent⟩

end Harness.Proofs.ServiceObservable.HttpRoute
