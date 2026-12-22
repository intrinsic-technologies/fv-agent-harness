import Harness.Proofs.Controller.PortRequest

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
variable {record : Harness.Record} {frame : Harness.Frame} {remaining : List Harness.Item}
variable {r : ReplyHead} {beg hst zst : X86.State σ} {first tailSignals : List Signal}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
  {c c' c₀ : Harness.Traffic.Channel} {sent input consumed rest : Bytes}
variable {q q' q₀ last : Ports} {net results requests replies commands outputs : Bytes}

variable [StackModel σ]

theorem failRequestHeader (f : Text img ed) (k : Driver img ed)
    (old : Saved s origin) (ret : Resumed img s t 0xf3 2) :
    ∃ u, Exit img t u 2 := by
  obtain ⟨a,pa,_,keep,val⟩ := headerFailure f.send (ret.point.frame 2) ret.rc
  have path := ret.point.read pa (keep 4 (by decide))
  obtain ⟨u,h⟩ := stopInput (rc := 2) path.last k ((ret.scratch.saved old).move path.delta)
    (by rw [dword,val]; rfl)
  exact ⟨u,h.prepend path.route⟩

theorem failRequestBody (f : Text img ed) (k : Driver img ed)
    (old : Saved s origin) (code : gpr s 13 = 2) (ret : Resumed img s t 0x124 2) :
    ∃ u, Exit img t u 2 := by
  obtain ⟨a,pa,_,same⟩ := bodyBranch f.send (ret.point.frame 2)
  rw [dword,ret.rc,ite_eq_left (by decide)] at pa
  have path := ret.point.same pa same
  obtain ⟨u,h⟩ := stopInput (rc := 2) path.last k ((ret.scratch.saved old).move path.delta)
    (by rw [dword,same,ret.kept 13 (by decide),code]; rfl)
  exact ⟨u,h.prepend path.route⟩

structure Payload (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin s : X86.State σ) (keys : List Bytes) (turn : Nat) (d : Bytes) : Prop where
  point : At img s 0x110 driveSP
  context : Context s origin ed cfg keys
  bp : gpr s 5 = mainBP
  round : gpr s 3 = word turn
  keep : gpr s 15 = word d.length
  size : gpr s 14 = word (d ++ cfg.last).length
  io : gpr s 13 = 2
  buf : Buffer s (d ++ cfg.last)

omit [StackModel σ] in
theorem Sending.payload (p : Sending img ed cfg origin s keys turn d)
    (f : Text img ed) (ret : Resumed img s t 0xf3 0) :
    ∃ u, CheckedTravel t u ∧ Payload img ed cfg origin u keys turn d := by
  obtain ⟨u,pu,_,keep,_,io⟩ := headerBranch f.send (ret.point.frame 2)
  rw [dword,ret.rc,ite_eq_left (by decide)] at pu
  have path := ret.point.read pu (keep 4 (by decide))
  have ch := ret.scratch.join (.still pu.mem)
  exact ⟨u,path.route,path.last,ch.context p.context,
    (keep 5 (by decide)).trans (ret.kept.bp.trans p.bp),
    (keep 3 (by decide)).trans ((ret.kept 3 (by decide)).trans p.round),
    (keep 15 (by decide)).trans ((ret.kept 15 (by decide)).trans p.keep),
    (keep 14 (by decide)).trans ((ret.kept 14 (by decide)).trans p.ready.count),
    io,ch.buf p.ready.buf⟩

end Dispatch

end JobChannel.Controller
