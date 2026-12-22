import Harness.Proofs.Controller.BadCopy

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

theorem checkName (p : Active img s 0x651) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos d.length keys.length tag) (v : gpr s 13 = word d.length)
    (tally : memLoad s.external tallySlot 32 = word32 calls)
    (table : Known s keys) (src : Suffix s pos size (d ++ rest))
    (fit : JobChannel.fits idMax d.length) (limit : keys.length < 4096) (pending : idx < cnt) :
    BadRow img s ∨ d.all idChar = true ∧ d ∉ keys := by
  have bound := src.fit
  rw [List.length_append] at bound
  have last : replyMax < 2^32 := by decide
  obtain ⟨a,pa,ra,la,k⟩ := idSave p f l v tally (by omega) (by omega)
  have left := keyOrder (i := keys.length) (j := 4096) table.fit
  have ta := table.keep pa.patch localSafe rfl left
  have sa := src.move pa.patch localSafe
  have ptr := sa.prefix pa.atEnd.space
  rw [← ra.ptr] at ptr
  by_cases dup : d ∈ keys
  · exact .inl ((duplicateId pa.atEnd f ta ptr fit dup la ra.len k (ra.pending pending)).before pa)
  by_cases valid : d.all idChar = true
  · exact .inr ⟨valid,dup⟩
  obtain ⟨b,pb,qb⟩ := distinctId pa.atEnd f ta ptr fit dup la ra.len k
  have path := pa.extend pb (qb 4 (by decide)) (qb 5 (by decide))
  have bad := badCopy path.atEnd f (ra.keep qb) (la.same pb.mem) fit limit pending
    (src.move path.patch localSafe) valid
  exact .inl (bad.before path)

theorem checkId (p : Active img s 0x607) (f : parseCode.found img)
    (l : TagAt s size cnt idx pos calls keys.length tag)
    (r : InBounds size cnt idx pos calls keys.length) (table : Known s keys)
    (src : Suffix s (pos+1) size raw) (limit : keys.length < 4096) :
    BadRow img s ∨ ∃ name rest : Bytes, raw = name.length.toUInt8 :: (name ++ rest) ∧
      JobChannel.fits idMax name.length ∧ name.all idChar = true ∧ name ∉ keys := by
  rcases splitId p f l r src with bad | ⟨name,rest,rfl,fit⟩
  · exact .inl bad
  obtain ⟨a,pa,la,va,tally,_⟩ := idSetup p f l r src fit limit
  have old := table.keep pa.patch (fieldSafe _ _) rfl (keyOrder table.fit)
  have bytes := src.tail.move pa.patch (fieldSafe _ _)
  rcases checkName pa.atEnd f la va tally old bytes fit limit r.more with bad | ok
  · exact .inl (bad.before pa)
  exact .inr ⟨name,rest,rfl,fit,ok⟩

end Parsing

end JobChannel.Controller
