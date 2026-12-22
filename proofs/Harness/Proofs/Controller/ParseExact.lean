import Harness.Proofs.Controller.ParseEvaluate
import Harness.Proofs.Controller.ParserEntry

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

open _root_.JobChannel.Harness
variable [StackModel σ]

structure Parsed (img : ByteArray) (s t : X86.State σ) (d : Bytes) (keys : List Bytes)
    (batch : List Item) : Prop where
  checked : CheckedRun s t
  returned : Returned img s t (result (ids batch).length)
  change : Binary.Change s t seenAddr.toNat entrySP.toNat
  space : Storage t
  buf : Buffer t d
  body : Resident t.external replyAddr (serialize batch)
  size : memLoad t.external driveSP 64 = word (serialize batch).length
  items : Records t 0 1 keys.length batch
  table : Known t (keys ++ ids batch)
  valid : ValidBatch keys batch

omit [StackModel σ] in
theorem Parsed.run (ok : Parsed img s t d keys batch) : Run s t := ok.checked.forget

variable [Separate σ]

theorem parse (entry : ParserEntry img origin s d (serialize batch))
    (f : parseCode.found img) (text : utfCode.found img) (known : Known s keys)
    (valid : ValidBatch keys batch) (limit : (keys ++ ids batch).length ≤ 4096) :
    ∃ t, Parsed img s t d keys batch := by
  have src : Suffix s 0 (serialize batch).length (serialize batch) :=
    ⟨by rw [bump_zero]; exact entry.body,Nat.zero_add _,entry.fits.2⟩
  obtain ⟨a,pa,ch,active,l,table,bytes,stack⟩ :=
    prepareRows (cnt := batch.length) entry.point f entry.space entry.sp entry.arg
      valid.1 src known
  obtain ⟨t,pt,patch,ret,h,kt⟩ := evaluate active f text l table bytes valid limit stack
  have delta : Binary.Change s t seenAddr.toNat entrySP.toNat :=
    (ch.expand (by decide) (Nat.le_refl _)).then (patch.change.expand (Nat.le_refl _) (by decide))
  have span : replyAddr.toNat + replyMax ≤ savedSP.toNat := by decide
  have len := entry.fits.2
  have start : Suffix a 0 (serialize batch).length (serialize batch) :=
    ⟨ch.resident src.bytes (by rw [bump_zero]; omega) (by decide),src.endAt,src.bound⟩
  have reply := (start.move patch (arraySafe _ _)).bytes
  rw [bump_zero] at reply
  have copy := delta.above (v := driveSP) (by decide) (entry.space.stack.read _ _)
  exact ⟨t,pa.join pt,ret,delta,entry.space.move delta,
    patch.buffer (arraySafe _ _) (entry.buf.later ch (by decide) (by decide)),reply,
    copy.trans entry.copy,h,kt,valid⟩

end Parsing

end JobChannel.Controller
