import Harness.Proofs.Controller.RoundSuffix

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

structure Sending (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin s : X86.State σ) (keys : List Bytes) (turn : Nat) (d : Bytes) : Prop where
  ready : AtSend img s [] (d ++ cfg.last)
  context : Context s origin ed cfg keys
  space : Storage s
  depth : stackPtr s = driveSP
  bp : gpr s 5 = mainBP
  round : gpr s 3 = word turn
  keep : gpr s 15 = word d.length

variable [Separate σ] [StackModel σ]

theorem Top.send (p : Top img ed cfg origin s keys (turn-5) d) (f : Text img ed)
    (small : turn < 2^32) (paid : Harness.requestCost (d ++ cfg.last) ≤ turn) :
    ∃ t, CheckedTravel s t ∧
      Sending img ed cfg origin t keys (turn - Harness.requestCost (d ++ cfg.last)) d := by
  obtain ⟨a,path,buf,size,prev,bp,round⟩ := p.appendSuffix f
  obtain ⟨t,pt,go,regs,change,packet,left,addr,head,_⟩ :=
    localEnvelope f.send (path.last.frame 2) (headerSpace path.last.space)
      (by rw [path.last.depth]; decide) buf size round small paid
  have sp : stackPtr t = driveSP := (regs 4 (by decide)).trans path.last.depth
  exact ⟨t,path.route.join (.path go),
    ⟨pt,by rw [sp]; decide,packet,(regs 14 (by decide)).trans size,addr,head⟩,
    (Scratch.io change).context (p.context.move path.delta),path.last.space.move change,sp,
    (regs 5 (by decide)).trans bp,left,(regs 15 (by decide)).trans prev⟩

theorem Top.noSend (p : Top img ed cfg origin s keys (turn-5) d) (f : Text img ed)
    (driver : Driver img ed) (limit : 5 ≤ turn) (small : turn < 2^32)
    (unpaid : ¬ Harness.requestCost (d ++ cfg.last) ≤ turn) :
    ∃ t, Exit img s t 3 := by
  obtain ⟨a,path,buf,size,_,_,round⟩ := p.appendSuffix f
  obtain ⟨b,pb,eb⟩ := chargeRequest (path.last.point.site f.send) size round
    (bufferSmall buf.size) (by omega)
  unfold Harness.requestCost at unpaid
  rw [ite_eq_right (by omega)] at pb
  have rejected := path.extend pb (by rw [eb]; rfl)
  obtain ⟨c,pc,ec⟩ := at448 (rejected.last.start driver.writers.drive)
  have ending := rejected.extend pc (by rw [ec]; rfl)
  obtain ⟨t,exit⟩ := leaveMain (rc := 3) ending.last driver.writers
    (p.context.saved.move ending.delta) (by rw [dword,ec]; rfl)
  exact ⟨t,exit.prepend ending.route⟩

end Dispatch

end JobChannel.Controller
