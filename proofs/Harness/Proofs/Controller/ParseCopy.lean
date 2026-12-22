import Harness.Proofs.Controller.ParseCopyByte
import Harness.Proofs.Controller.ParseSuffix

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

variable [Separate σ] [StackModel σ]

theorem copyId (p : Active img s 0x6fe) (f : parseCode.found img)
    (args : IdArgs s size cnt idx pos d.length tag) (l : IdLocals s cnt calls k d.length)
    (fit : JobChannel.fits Harness.idMax d.length) (klt : k < 4096)
    (suf : Suffix s pos size (d ++ rest)) (valid : d.all Harness.idChar = true) :
    ∃ t, Flow img s t 0x7aa (names k) ∧ IdArgs t size cnt idx pos d.length tag ∧
      IdLocals t cnt calls k d.length ∧ Resident t.external (idByte k 1) d := by
  have limit : d.length ≤ 64 := fit.2
  have right := keyOrder (i := k+1) (j := 4096) klt
  rw [keyNext] at right
  have base := idNat (off := 1) klt (by decide)
  have end_ : key 4096 ≤ indexSlot.toNat := by decide
  have last := indexSlot.isLt
  have len := suf.fit
  rw [List.length_append] at len
  have low : replyAddr.toNat + replyMax ≤ key 0 := by decide
  have left := keyOrder (Nat.zero_le k)
  obtain ⟨a,pa,start⟩ := beginCopy p f args.len l fit
  have src := UTF8.sameBytes (suf.prefix p.space) pa.mem
  have span : (idByte k 1).toNat + d.length ≤ 2^64 := by omega
  have fill := Compiled.fillAt parseCode d (Writer img s k d.length) span start
  have all : ∃ t, Compiled.Route parseCode a t ∧ Writer img s k d.length d.length t ∧
      Binary.Change a t (idByte k 1).toNat ((idByte k 1).toNat + d.length) ∧
      Resident t.external (idByte k 1) d := by
    apply fill
    intro i hi b now ch
    apply copyByte now f hi limit klt _ (List.all_eq_true.mp valid _ (List.getElem_mem hi))
    rw [now.stable 9 (by decide),args.ptr]
    exact src.move ch (by rw [suf.addr]; omega) (by omega)
  obtain ⟨t,pt,post,ch,mem⟩ := all
  have final := post.active
  rw [copyPC,ite_eq_left rfl] at final
  exact ⟨t,⟨final,.parser (pa.encoded.join pt),
      .addName ((Binary.Change.still pa.mem).then ch) (by omega) (by omega)⟩,
    args.keep post.stable,(l.same pa.mem).below ch (by omega),mem⟩

end Parsing

end JobChannel.Controller
