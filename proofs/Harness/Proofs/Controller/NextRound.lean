import Harness.Proofs.Controller.BatchTrace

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

structure Top (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin s : X86.State σ) (keys : List Bytes) (turn : Nat) (d : Bytes) : Prop where
  point : At img s 0x88 driveSP
  context : Context s origin ed cfg keys
  bp : gpr s 5 = mainBP
  round : gpr s 3 = word turn
  buf : Buffer s d
  room : d.length + cfg.last.length ≤ maxRequest

omit [Bindings] in
theorem reserveHeader (limit : 5 ≤ turn) (small : turn < 2^32) :
    (word32 turn + 0xfffffffb).setWidth 64 = word (turn-5) := by
  have sub : word32 turn + 0xfffffffb = word32 turn - word32 5 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [sub,show word32 turn - word32 5 = word32 (turn-5) from
    BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) limit,widen32 (by omega)]

variable [StackModel σ]

theorem Progress.again (p : Progress img ed cfg origin s keys n turn n d [])
    (f : Program img ed) (limit : 5 ≤ turn) (small : turn < 2^32) :
    ∃ t, CheckedTravel s t ∧ Top img ed cfg origin t keys (turn-5) d := by
  have atEnd : At img s 0x40b driveSP := p.point
  obtain ⟨a,pa,ea⟩ := at40b (atEnd.start f.writers.drive)
  obtain ⟨b,pb,eb⟩ := at438 pa
  obtain ⟨c,pc,ec⟩ := at43b pb
  have here := atEnd.read pc (by rw [ec,eb,ea]; rfl)
  obtain ⟨y,py,ey⟩ := at79 (here.last.start f.loop)
  obtain ⟨z,pz,ez⟩ := at7c py
  obtain ⟨u,pu,eu,fu⟩ := at7f pz
  obtain ⟨t,pt,et⟩ := at82 pu
  have flag : octet z 15 = 1 := by rw [octet,ez,ey,ec,eb,ea]; exact p.finished rfl
  have go : cond u 4 = false := by rw [fu,flag]; rfl
  rw [go] at pt
  have path := here.extend pt (by rw [et,eu,ez,ey]; rfl)
  refine ⟨t,path.route,path.last,p.context.move path.delta,?_,?_,
    unchanged p.transcript (pt.mem.trans pc.mem),?_⟩
  · rw [et,eu,ez,ey,ec,eb,ea]; exact p.index.bp
  · have round : gpr c 3 = word turn := by rw [ec,eb,ea]; exact p.index.round
    rw [et,eu,ez,ey,dword,round,shrink32 (by omega)]
    exact reserveHeader limit small
  · have size := p.room
    rw [p.context.prompt.lastLen]
    simp only [fitsBatch,Harness.reserve,List.map_nil,List.sum_nil,Nat.add_zero] at size
    exact size

end Dispatch

end JobChannel.Controller
