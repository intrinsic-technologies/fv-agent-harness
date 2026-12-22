import Harness.Proofs.Controller.RoundListen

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

theorem lowerKeys (ch : Binary.Change s t replyAddr.toNat headerEnd) (h : Known s keys) :
    Known t keys := by
  refine ⟨h.fit,(lowerLoad ch).trans h.count,?_⟩
  intro i lt
  have row := h.table i lt
  have low := keyOrder (Nat.zero_le i)
  have b := idNat (off := 0) row.limit (by decide)
  have a := idNat (off := 1) row.limit (by decide)
  have pos : headerEnd ≤ key 0 := by decide
  have hi := keyOrder (i := i+1) (j := 4096) row.limit
  rw [keyNext] at hi
  have bound : key 4096 ≤ 2^64 := by decide
  have len : keys[i].length ≤ 64 := row.fits.2
  exact ⟨row.limit,row.fits,(upperLoad ch (by omega) (by omega)).trans row.length,
    aboveBytes ch (by omega) (by omega) row.bytes⟩

variable [Separate σ]

theorem sessionKeys (run : CoreTransfer.Checked origin .reply x s d data signals outcome)
    (caller : CoreTransfer.Caller origin) (room : Bank origin 1 vs)
    (lower : key 4096 ≤ (pushAddr origin).toNat) (top : (stackPtr origin).toNat ≤ upper driveSP)
    (low : replyAddr.toNat ≤ x.toNat) (high : x.toNat + d.length + data.length ≤ headerEnd)
    (e : Session origin .reply x s d data signals stop) (h : Known s keys) :
    Known stop.state keys := by
  induction run with
  | @user s t _ _ _ _ _ block _ ih =>
    have first : Scratch s t := by
      rcases block.effect with eq | ⟨rfl,mem⟩
      · exact .still eq
      · exact .stack (spillChange room mem) lower top
    exact ih high (block.path.consume caller e) (first.known h)
  | complete exit _ | failed exit _ => rw [e.exit caller exit.rip]; exact h
  | waiting call => rw [e.idle caller call.trap.pc_is_call]; exact h
  | park call _ ih => exact ih high (e.parked caller call.trap.pc_is_call) h
  | reply call amount _ ih =>
    obtain ⟨t,kernel,tail⟩ := e.resumed caller call.trap
    rw [← amount] at kernel tail
    refine ih t kernel.reply ?_ tail (lowerKeys (kernel.effect ?_) h)
    · rw [List.length_append,List.length_take,List.length_drop]
      omega
    · intro _
      rw [List.length_take]; omega

theorem replyKeys (h : Invocation img s a i j [] .reply x data)
    (sp : stackPtr s = driveSP) (bounds : replyAddr.toNat ≤ x.toNat ∧
      x.toNat + data.length ≤ headerEnd)
    (e : Session a .reply x a [] data signals stop) (old : Known s keys) : Known stop.state keys := by
  have spa : stackPtr a = driveSP-8 := by rw [h.call.sp,pushAddr,sp]
  have push := (down h.start h.call).2
  have prev := Scratch.stack push (by rw [spa]; decide) (by rw [sp]; decide)
  exact sessionKeys (h.checked signals) h.caller h.enter.bank (by rw [pushAddr,spa]; decide)
    (by rw [spa]; decide) bounds.1 bounds.2 e (prev.known old)

end Dispatch

end JobChannel.Controller
