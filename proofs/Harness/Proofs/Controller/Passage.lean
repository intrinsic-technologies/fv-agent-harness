import Harness.Proofs.Controller.Ports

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
variable {cnt turn before current num : Nat} {args extra prior : Bytes}
  {todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing
variable {record : Harness.Record} {frame : Harness.Frame} {remaining : List Harness.Item}
variable {r : ReplyHead} {beg hst zst : X86.State σ} {first tailSignals : List Signal}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
  {c c' c₀ : Harness.Traffic.Channel} {sent input consumed rest : Bytes}
variable {q q' q₀ last : Ports} {net results requests replies commands outputs : Bytes}
variable {history additions : List Harness.Record} {fuel : Nat} {outputs₀ : List Harness.Output}
  {plan : Harness.Plan} {calls : List Harness.Call}
variable {r₀ r₁ r₂ : Ports} {f : Harness.Isolation.Flow} {rs more : List Signal}

inductive Passage : X86.State σ → Ports → X86.State σ → Ports → Prop where
  | cpu {s t : X86.State σ} {q : Ports} (route : Travel s t) : Passage s q t q
  | cycle {s t : X86.State σ} {q q' : Ports}
      (pc : s.RIP = pcAt 0xb00) (event : Cycle s q t q' true) : Passage s q t q'
  | join {s t u : X86.State σ} {q q' r : Ports}
      (a : Passage s q t q') (b : Passage t q' u r) : Passage s q u r

def Ports.load (q : Ports) (rs : List Signal) : Ports := {q with schedule := rs}

def Reaches (s : X86.State σ) (q : Ports) (t : X86.State σ) (q' : Ports) : Prop :=
  ∃ rs, ∀ tail, Passage s (q.load (rs ++ tail)) t (q'.load tail)

theorem Reaches.join (a : Reaches s q t q') (b : Reaches t q' u last) : Reaches s q u last := by
  obtain ⟨rs,x⟩ := a
  obtain ⟨ss,y⟩ := b
  exact ⟨rs++ss,fun tail => by rw [List.append_assoc]; exact (x _).join (y tail)⟩

theorem Reaches.cpu (go : Travel s t) (q : Ports) : Reaches s q t q :=
  ⟨[],fun _ => .cpu go⟩

theorem Reaches.refl (s : X86.State σ) (q : Ports) : Reaches s q s q := .cpu (.nil _) q

theorem Reaches.after (p : Reaches s q t q') (go : Travel t u) :
    Reaches s q u q' := p.join (.cpu go _)

theorem Reaches.prepend (p : Reaches s q t q') (go : Travel a s) :
    Reaches a q t q' := (Reaches.cpu go _).join p

end Dispatch

end JobChannel.Controller
