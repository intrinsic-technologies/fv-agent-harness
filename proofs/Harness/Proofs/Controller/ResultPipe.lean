import Harness.Proofs.Controller.PortRead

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

def AfterResult (img : ByteArray) (s : X86.State σ) (n turn idx : Nat) (last : Ports)
    (requests commands net results : Bytes) (call : Harness.Call) : Prop :=
  Bound last requests commands ∨
    ∃ frame rest t q, Harness.parse .result results = .got frame rest ∧
      (Harness.Record.call call frame).good ∧ Synced q requests commands net rest ∧
      Trace last t q ∧ At img t 0x2da driveSP ∧ Current s t n turn idx ∧
      ToRender t idx (.call call frame)

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem Trace.resultPipe (trace : Trace last s q) (current : Synced q requests commands net results)
    (p : ReadStart img root s n turn idx) (f : Program img ed)
    (text : utfCode.found img) (old : Saved root origin) (call : Harness.Call) :
    AfterResult img root n turn idx last requests commands net results call := by
  obtain ⟨bytes,ahead,five⟩ := Inbox.readAhead (input := results) List.nil_prefix 5
  obtain ⟨r,rfl⟩ := ReplyHead.ofBytes five
  obtain ⟨u,a,offer,h⟩ := resultOffer p f r
  rcases trace.takeResult current offer (h.memory.saved old)
      (by rw [r.length]; decide) ahead (fun p => failResultHeader p f) with
    early | ⟨v,q₁,tail,eq,syn,ret,head,reads⟩
  · exact .inl early
  obtain ⟨data,src,len⟩ := Inbox.readAhead (input := tail) List.nil_prefix r.size
  have second := resultPayload ret.point f (h.resume ret) old ret.rc head (fun _ => len)
  by_cases ok : acceptsResult r
  · rw [ite_eq_left ok] at second
    obtain ⟨b,y,payload,h',size⟩ := second
    have small : data.length ≤ Harness.resultMax := len ▸ ok.2
    have range : resultAddr.toNat ≤ resultAddr.toNat ∧
        resultAddr.toNat + data.length ≤ headerEnd :=
      ⟨Nat.le_refl _,Nat.le_trans (Nat.add_le_add_left small _) (by decide)⟩
    rcases reads.takeResult syn payload (h'.memory.saved old) range src
        (fun p => failResultBody p f) with
      early | ⟨w,q₂,rest,body,done_,back,raw,run⟩
    · exact .inl early
    have next := finishResult back.point f text (h'.resume back) old back.rc
      ((back.kept 15 (by decide)).trans size) ⟨small,fun _ => raw⟩ call r.tag
    cases good : Harness.text data with
    | true =>
      rw [good] at next
      obtain ⟨t,point,go,cur,args⟩ := next
      obtain ⟨ident,fits⟩ := resultFrame ok len
      have parsed : Harness.parse .result results = .got ⟨r.tag,data⟩ rest := by
        rw [eq,body,← List.append_assoc,ident,Harness.parse_encoded fits]
      exact .inr ⟨_,rest,t,q₂,parsed,⟨fits,good⟩,done_,run.after go,point,cur,args⟩
    | false =>
      rw [good] at next
      obtain ⟨_,exit⟩ := next
      exact .inl (run.endAt exit ▸ done_.bound)
  · rw [ite_eq_right ok] at second
    obtain ⟨_,exit⟩ := second
    exact .inl (reads.endAt exit ▸ syn.bound)

end Dispatch

end JobChannel.Controller
