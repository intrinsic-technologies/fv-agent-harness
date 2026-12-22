import Harness.Proofs.Controller.BadCount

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

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

variable [StackModel σ] [Separate σ]

theorem failOrBatch (f : parseCode.found img) (utf : utfCode.found img)
    (entry : ParserEntry img origin s d data) (table : Known s keys)
    (fresh : keys.Nodup) (room : keys.length + 8 ≤ 4096) :
    (∃ t, Dispatch.Rejected img s t) ∨ ∃ items, Harness.validate keys data = some items := by
  have src : Suffix s 0 data.length data :=
    ⟨by rw [bump_zero]; exact entry.body,Nat.zero_add _,entry.fits.2⟩
  cases data with
  | nil => exact (Nat.lt_irrefl 0 entry.fits.1).elim
  | cons ch tail =>
    have back : ch.toNat.toUInt8 = ch := UInt8.toNat_inj.mp (encodeSize ch.toNat_lt)
    have input : Suffix s 0 (ch::tail).length (ch.toNat.toUInt8 :: tail) := by
      rw [back]; exact src
    by_cases fit : 0 < ch.toNat ∧ ch.toNat ≤ 8
    case neg => exact .inl (invalidCount entry.point f entry.space entry.sp ch.toNat_lt fit input)
    obtain ⟨a,pa,delta,p,l,old,bytes,stack⟩ := prepareRows entry.point f entry.space
      entry.sp entry.arg fit input table
    rcases checkRows p f utf l fit.1 fit.2 (Nat.le_refl _) old bytes (by omega) fresh with
      bad | ⟨items,len,raw,ok,all⟩
    · obtain ⟨t,pt,mem,ret⟩ := bad.returned f stack
      exact .inl ⟨t,pa.join pt,ret,
        (delta.expand (by decide) (Nat.le_refl _)).then (mem.expand (Nat.le_refl _) (by decide))⟩
    rw [Nat.zero_add] at len
    have eq : ch :: tail = serialize items := by rw [serialize,len,back,raw]
    have valid : ValidBatch keys items :=
      ⟨by rw [len]; exact fit,ok,all,by rw [← eq]; exact entry.fits⟩
    exact .inr ⟨items,by rw [eq]; exact validate_complete valid⟩

theorem rejectsMalformed (f : parseCode.found img) (utf : utfCode.found img) :
    Dispatch.RejectsMalformed img σ := by
  intro s a d data keys entry table fresh room no
  rcases failOrBatch f utf entry table fresh room with failed | ⟨items,ok⟩
  · exact failed
  rw [no] at ok
  contradiction

end Parsing

end JobChannel.Controller
