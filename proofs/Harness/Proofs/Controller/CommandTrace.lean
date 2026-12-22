import Harness.Proofs.Controller.CommandEnd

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

structure Boundary (s t : X86.State σ) : Prop where
  route : Travel s t
  outside : ¬ Ordinary t

theorem Offer.boundary (h : Offer img s caller a i j pipe x data) : Boundary s a :=
  ⟨h.route,by rw [Ordinary,h.inv.enter.rip]; decide⟩

inductive CommandTrace (s : X86.State σ) (pos : Nat) (call : Harness.Call) (rs : List Signal) :
    X86.State σ → Word → Bytes → Bytes → Stop σ → Prop where
  | header {a : X86.State σ} {z : Stop σ} (path : Boundary s a)
      (e : Session a .command headerAddr a [] call.frame.header rs z)
      (short : ¬(z.returned = true ∧ gpr z.state 0 = 0)) :
      CommandTrace s pos call rs a headerAddr [] call.args z
  | body {a b : X86.State σ} {m z : Stop σ} (path : Boundary s a)
      (e : Session a .command headerAddr a [] call.frame.header rs m)
      (ok : m.returned = true ∧ gpr m.state 0 = 0)
      (second : Boundary m.state b)
      (run : Session b .command (argPtr pos call) b [] call.args m.unused z) :
      CommandTrace s pos call rs b (argPtr pos call) m.sent [] z

theorem continued (h : Agrees a .command headerAddr []
    (Harness.transfer call.frame.header (signals.map Signal.outcome)) mid)
    (ok : (Harness.transfer call.frame.header (signals.map Signal.outcome)).status = .complete) :
    Harness.send call.frame (signals.map Signal.outcome) =
      { Harness.transfer call.args (mid.unused.map Signal.outcome) with
        sent := mid.sent ++ (Harness.transfer call.args (mid.unused.map Signal.outcome)).sent } := by
  rw [h.unused,h.sent,List.nil_append]
  simp only [Harness.send,ok,↓reduceIte]
  rfl

variable [Separate σ] [StackModel σ]

theorem stopped (f : Program img ed) (old : Saved s origin)
    (h : Offer img s caller a 0x355 0x35a .command headerAddr call.frame.header)
    (e : Session a .command headerAddr a [] call.frame.header signals stop)
    (short : ¬(stop.returned = true ∧ gpr stop.state 0 = 0)) :
    Delivery img s a n turn idx headerAddr [] call.args stop
      (Harness.send call.frame (signals.map Signal.outcome)) := by
  have agree := h.inv.admits e
  have fail := mt (zeroIff agree).mpr short
  simp only [Harness.send,ite_eq_right fail]
  refine ⟨by rw [agree.sent,List.nil_append,List.nil_append],by rw [agree.pending]; rfl,agree.unused,?_⟩
  have fin := agree.endState
  dsimp only
  cases result : (Harness.transfer call.frame.header (signals.map Signal.outcome)).status
  · exact (fail result).elim
  · rw [result] at fin
    have back := h.afterWrite e fin.2
    exact ⟨fin.1,failedHeader back.point f ((h.memory.join back.scratch).saved old) back.rc⟩
  · rw [result] at fin; exact fin

end Dispatch

end JobChannel.Controller
