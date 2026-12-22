import Harness.Proofs.Controller.PortReply
import Harness.Proofs.Controller.ReadSpec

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

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem Trace.receiveReply (trace : Trace last s q)
    (current : Synced q requests commands net results)
    (p : Awaiting img ed cfg origin s keys turn d) (f : Text img ed) (k : Driver img ed) :
    Bound last requests commands ∨
      ∃ data rest t q', Harness.parse .reply net = .got (.reply data) rest ∧
        ParserEntry img s t d data ∧ Known t keys ∧ Synced q' requests commands rest results ∧
        Trace last t q' := by
  obtain ⟨bytes,ahead,five⟩ := Inbox.readAhead (input := net) List.nil_prefix 5
  obtain ⟨r,rfl⟩ := ReplyHead.ofBytes five
  obtain ⟨u,a,hd⟩ := readHeader f p.listening.point r.bytes r.length
  have h := hd.invocation
  have path := (Travel.path hd.setup.route).join (Travel.step h.start.rip h.call.step)
  have old := (Scratch.still hd.setup.mem).known p.context.known
  have fail : ∀ z, Session a .reply headerAddr a [] r.bytes q.schedule z →
      (Harness.transfer r.bytes (q.schedule.map Signal.outcome)).status = .failed →
      CoreTransfer.Returned a z.state 2 → ∃ t, Exit img z.state t 2 := by
    intro z e err _
    obtain ⟨_,cursor,reading,rc,_⟩ := p.listening.failed k.input hd e err
    exact p.reject k cursor reading rc (.inr rfl)
  rcases trace.takeReply current path h (hd.same.trans p.listening.sp) old
      (by rw [r.length]; decide) ahead fail with early | ⟨m,q₁,tail,eq,ready,run,ok,known,reads⟩
  · exact .inl early
  obtain ⟨b,pb,read,code,len,table⟩ := p.listening.checked k.input hd run ok
  by_cases valid : r.accept
  · rw [ite_eq_left valid] at pb read
    obtain ⟨data,src,size⟩ := Inbox.readAhead (input := tail) List.nil_prefix r.size
    have fits : JobChannel.fits replyMax data.length := by rw [size]; exact valid.2
    obtain ⟨v,y,body⟩ := pull k.input f p.listening read len valid size
    have travel := ((Travel.path pb.route).join (.path body.setup.route)).join
      (Travel.step body.call.start.rip body.call.call.step)
    have ids := (Scratch.still (body.setup.mem.trans pb.mem)).known known
    have range : replyAddr.toNat ≤ replyAddr.toNat ∧
        replyAddr.toNat + data.length ≤ headerEnd :=
      ⟨Nat.le_refl _,Nat.le_trans (Nat.add_le_add_left fits.2 _) (by decide)⟩
    have stop : ∀ z, Session y .reply replyAddr y [] data q₁.schedule z →
        (Harness.transfer data (q₁.schedule.map Signal.outcome)).status = .failed →
        CoreTransfer.Returned y z.state 2 → ∃ t, Exit img z.state t 2 := by
      intro z e _ ret
      obtain ⟨_,cursor,reading,rc,_,_⟩ :=
        body.restore k.input p.listening read table e fits.2 ret (.inr rfl)
      exact p.reject k cursor reading rc (.inr rfl)
    rcases reads.takeReply ready travel body.call (body.sp.trans read.sp) ids range src stop with
      early | ⟨z,q₂,rest,part,complete,e,done_,kept,more⟩
    · exact .inl early
    have agree := body.call.admits e
    have fin := agree.endState
    rw [done_] at fin
    obtain ⟨v',pv,reading,rc,count,loc⟩ :=
      body.restore k.input p.listening read table e fits.2 fin.2 (.inl rfl)
    have resident := agree.bytes
    rw [agree.sent,List.nil_append,(Harness.transfer_prefix ..).2 done_] at resident
    obtain ⟨t,into,change,entry⟩ := enterParser k.input p.listening reading rc count loc fits
      (by rw [pv.mem]; exact resident)
    obtain ⟨equiv,good⟩ := ReplyHead.frame valid size
    have same := (Scratch.still pv.mem).join (.stack change)
    exact .inr ⟨data,rest,t,q₂,by rw [eq,part,← List.append_assoc,equiv,Harness.parse_encoded good],
      entry,same.known kept,complete,more.after (.path (pv.route.join into.forget))⟩
  · rw [ite_eq_right valid] at pb read
    obtain ⟨_,exit⟩ := p.reject k pb read code (by split <;> simp)
    exact .inl (reads.endAt exit ▸ ready.bound)

end Dispatch

end JobChannel.Controller
