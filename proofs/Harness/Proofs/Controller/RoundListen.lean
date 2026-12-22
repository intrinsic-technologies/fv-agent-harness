import Harness.Proofs.Controller.RequestStop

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

structure Awaiting (img : ByteArray) (ed : Edition) (cfg : Harness.Config)
    (origin s : X86.State σ) (keys : List Bytes) (turn : Nat) (d : Bytes) : Prop where
  listening : Listening img s d
  context : Context s origin ed cfg keys
  round : gpr s 3 = word turn

variable [Separate σ]

theorem Payload.listen (p : Payload img ed cfg origin s keys turn d) (f : Text img ed)
    (ret : Resumed img s t 0x124 0) :
    ∃ u, CheckedTravel t u ∧ Awaiting img ed cfg origin u keys turn d := by
  obtain ⟨a,pa,fa,same⟩ := bodyBranch f.send (ret.point.frame 2)
  rw [dword,ret.rc,ite_eq_right (by decide)] at pa fa
  have path := ret.point.same pa same
  have ch := ret.scratch.join (.still pa.mem)
  have fixed := ret.kept.same same
  have len := (fixed 15 (by decide)).trans p.keep
  obtain ⟨u,pu,step,regs,store,buf⟩ := rollback f.send fa (ch.buf p.buf) len
  have m : Delta a u (upper driveSP) :=
    ⟨store.expand (Nat.le_refl _) (by decide),
      fun x le _ => store.other x (.inr (Nat.le_trans (by decide) le))⟩
  have sp : stackPtr u = driveSP :=
    (show stackPtr u = stackPtr a from congrFun regs 4).trans path.last.depth
  refine ⟨u,path.route.join (.step fa.rip step),
    ⟨pu,path.last.space.move store,buf,by rw [regs,len],?_,sp,?_⟩,
    (ch.context p.context).move m,?_⟩
  · rw [regs,fixed 13 (by decide),p.io]
  · rw [regs,fixed.bp,p.bp,sp]; rfl
  · rw [regs,fixed 3 (by decide),p.round]

variable [StackModel σ] [UniqueCells σ]

theorem Trace.sendRequest (trace : Trace last s q) (current : Synced q requests commands net results)
    (p : Sending img ed cfg origin s keys turn d) (f : Text img ed) (k : Driver img ed) :
    let sent := requests ++ (Harness.Frame.request (d ++ cfg.last)).bytes
    Bound last sent commands ∨
      ∃ w q', Awaiting img ed cfg origin w keys turn d ∧ Synced q' sent commands net results ∧
        Trace last w q' := by
  obtain ⟨_,_,head⟩ := offerHeader f p.ready.point p.ready.high p.ready.addr p.ready.head
  dsimp only [Harness.Frame.bytes]
  rw [← List.append_assoc]
  rcases trace.putRequest current head p.space p.depth (fun ret => failRequestHeader f k
      p.context.saved ret) with early | ⟨t,q₁,first,ret,run⟩
  · exact .inl (early.grow (List.prefix_append ..) List.prefix_rfl)
  obtain ⟨a,go,body⟩ := p.payload f ret
  obtain ⟨_,_,more⟩ := offerBody f (body.point.frame 2) body.buf body.size
  rcases (run.after go).putRequest first more body.point.space body.point.depth
      (fun h => failRequestBody f k body.context.saved body.io h) with
    early | ⟨u,q₂,second,ok,tail⟩
  · exact .inl early
  obtain ⟨w,path,wait⟩ := body.listen f ok
  exact .inr ⟨w,q₂,wait,second,tail.after path⟩

end Dispatch

end JobChannel.Controller
