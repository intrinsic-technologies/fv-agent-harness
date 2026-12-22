import Harness.Proofs.Controller.ResultPayload
import Harness.Proofs.Controller.UtfValid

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

variable [Separate σ] [StackModel σ]

theorem validateResult (p : At img s 0x417 driveSP) (f : Program img ed)
    (text : utfCode.found img) (ptr : gpr s 7 = resultAddr)
    (len : dword s 6 = word32 data.length) (out : Output s false data) :
    ∃ t, At img t 0x41c driveSP ∧ CheckedTravel s t ∧ Scratch s t ∧ Fixed s t ∧
      Output t false data ∧ gpr t 0 = if Harness.text data then 1 else 0 := by
  have entry := p.frame 2
  obtain ⟨a,pa,push⟩ := invoke417 (n := 1) f.writers.drive entry
  obtain ⟨_,ch⟩ := down entry push
  have spa : stackPtr a = driveSP - 8 := by rw [push.sp,pushAddr,p.depth]
  have slot : pushAddr a = driveSP - 16 := by rw [pushAddr,spa]; rfl
  rw [p.depth,spa] at ch
  have ax := (push.keep 7 (by decide)).trans ptr
  have range := InData.result out.fit
  have before := range.below
  have bytes : ByteSource a (gpr a 7) data := by
    rw [ax]
    exact (range.stable p.space (out.data rfl)).source.move ch
      (Nat.le_trans before (by decide)) (by decide)
  have wide : (pcAt 0x41c).toNat < memoryLimit σ :=
    Nat.lt_of_lt_of_le (by decide : (pcAt 0x41c).toNat < 0x100100000) p.point.wide
  obtain ⟨t,h⟩ := UTF8.validate text pa wide bytes
    (by rw [ax,slot]; exact Nat.le_trans before (by decide))
    ((push.keep.dword 6 (by decide)).trans len) (Nat.lt_of_le_of_lt out.fit (by decide))
  have delta := h.delta
  rw [spa,slot] at delta
  have m : Binary.Change s t (driveSP-16).toNat driveSP.toNat :=
    (ch.expand (by decide) (Nat.le_refl _)).then (delta.expand (Nat.le_refl _) (by decide))
  have point := p.point.modified m (by decide) h.ready (h.rip.trans pa.bank.top)
  have sp : stackPtr t = driveSP := by rw [h.sp,spa]; rfl
  exact ⟨t,⟨point,p.space.move m,sp⟩,(CheckedTravel.step entry.rip push.checked).join
      (.path (h.checked (by rw [point.rip]; kernel_rfl))),
    .stack m,thenKept (singleKept push.keep) h.saved,out.move (.stack m (by decide)),h.value⟩

end Dispatch

end JobChannel.Controller
