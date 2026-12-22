import Harness.Proofs.Controller.CommandTrace

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
  {batch todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing

variable [Separate σ] [StackModel σ]

theorem sendArguments (f : Program img ed) (old : Saved s origin)
    (head : Agrees a .command headerAddr []
      (Harness.transfer call.frame.header (signals.map Signal.outcome)) mid)
    (ok : (Harness.transfer call.frame.header (signals.map Signal.outcome)).status = .complete)
    (prev : Scratch s mid.state)
    (h : Offer img mid.state caller b 0x380 0x385 .command (argPtr pos call) call.args)
    (q : Index caller n turn idx) (r : CommandAt caller idx pos seen call)
    (e : Session b .command (argPtr pos call) b [] call.args mid.unused stop) :
    Delivery img s b n turn idx (argPtr pos call) mid.sent [] stop
      (Harness.send call.frame (signals.map Signal.outcome)) := by
  rw [continued head ok]
  have agree := h.inv.admits e
  refine ⟨by rw [agree.sent,List.nil_append],by rw [List.append_nil,agree.pending],agree.unused,?_⟩
  have fin := agree.endState
  have m := prev.join h.memory
  dsimp only
  cases result : (Harness.transfer call.args (mid.unused.map Signal.outcome)).status <;> rw [result] at fin
  · have back := h.afterWrite e fin.2
    obtain ⟨t,go,next⟩ := afterArguments back.point f.toDriver (back.index q)
      (back.command r).size (m.join back.scratch) back.rc
    exact ⟨fin.1,t,go.forget,next⟩
  · have back := h.afterWrite e fin.2
    exact ⟨fin.1,failedArguments back.point f.toDriver ((m.join back.scratch).saved old) back.rc⟩
  · exact fin

variable [UniqueCells σ]

theorem firstOffer (p : At img s 0x2c0 driveSP) (f : Program img ed)
    (q : Index s n turn idx) (h : Entry s idx pos seen (.call call)) :
    ∃ t a, Offer img s t a 0x355 0x35a .command headerAddr call.frame.header ∧
      Index t n turn idx ∧ CommandAt t idx pos seen call := by
  obtain ⟨u,pu,sp,qu,chosen⟩ := chooseRow p f.writers q h
  have path := p.read pu sp
  have change := Scratch.still pu.mem
  obtain ⟨t,a,offer,qt,ht⟩ := headerOffer path.last f qu (change.entry h) chosen
  exact ⟨t,a,⟨offer.atCall,path.route.join offer.route,change.join offer.memory,offer.inv⟩,qt,ht⟩

theorem commandSend (p : At img s 0x2c0 driveSP) (f : Program img ed) (old : Saved s origin)
    (q : Index s n turn idx) (h : Entry s idx pos seen (.call call))
    (trace : CommandTrace s pos call signals a x left right stop) :
    Delivery img s a n turn idx x left right stop
      (Harness.send call.frame (signals.map Signal.outcome)) := by
  obtain ⟨t,b,offer,qt,ht⟩ := firstOffer p f q h
  cases trace with
  | header path e short =>
    obtain rfl := offer.only path.route path.outside
    exact stopped f old offer e short
  | body path e ok second run =>
    obtain rfl := offer.only path.route path.outside
    have agree := offer.inv.admits e
    have done_ := (zeroIff agree).mp ok
    have fin := agree.endState
    rw [done_] at fin
    have back := offer.afterWrite e fin.2
    obtain ⟨w,c,next,qw,r⟩ := argumentOffer back.point f (back.index qt) (back.command ht) back.rc
    obtain rfl := next.only second.route second.outside
    exact sendArguments f old agree done_ (offer.memory.join back.scratch) next qw r run

end Dispatch

end JobChannel.Controller
