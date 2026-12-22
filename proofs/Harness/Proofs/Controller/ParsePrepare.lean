import Harness.Proofs.Controller.ParseInit
import Harness.Proofs.Controller.ParsePrologue
import Harness.Proofs.Controller.ParseIdSave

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

theorem Known.stack (table : Known s keys) (m : Binary.Change s t lo hi)
    (low : key 4096 ≤ lo) (small : lo ≤ 2^64) : Known t keys := by
  have before : seenAddr.toNat + 4 ≤ key 4096 := by decide
  refine ⟨table.fit,(readBelow m (by change seenAddr.toNat+4 ≤ lo; omega)
    small).trans table.count,?_⟩
  intro i lt
  have v := table.table i lt
  have bound := keyOrder (i := i+1) (j := 4096) v.limit
  rw [keyNext] at bound
  have len : keys[i].length ≤ 64 := v.fits.2
  exact ⟨v.limit,v.fits,(readBelow m (by rw [idNat v.limit (by decide)]; omega)
    small).trans v.length,m.resident v.bytes (by rw [idNat v.limit (by decide)]; omega) small⟩

variable [StackModel σ] [Separate σ]

theorem prepareRows (p : FrameAt img s 0x4c0 32 [pcAt 0x1c6]) (f : parseCode.found img)
    (space : Storage s) (sp : stackPtr s = entrySP) (arg : gpr s 7 = word size)
    (fit : 0 < cnt ∧ cnt ≤ 8) (src : Suffix s 0 size (cnt.toUInt8 :: rest))
    (known : Known s keys) :
    ∃ t, CheckedRun s t ∧ Binary.Change s t savedSP.toNat entrySP.toNat ∧ Active img t 0x520 ∧
      Loop t size cnt 0 1 0 keys.length ∧ Known t keys ∧ Suffix t 1 size rest ∧
      Upper t savedSP (saved s) := by
  obtain ⟨a,pa,frame,sa,total,n,same⟩ := header p f space arg fit src
  obtain ⟨b,pb,path,ch,sb,fp,arg',n'⟩ := prologue frame f (sa.trans sp)
  have delta := (Binary.Change.still pa.mem).then ch
  have table := known.stack delta (by decide) (by decide)
  obtain ⟨t,pt,active,l⟩ := init pb f (space.move delta) sb fp (arg'.trans total)
    (n'.trans n) fit table
  have change := delta.then (.still pt.mem)
  have used := pb.bank.used
  rw [sb,same] at used
  have limit := src.tail.fit
  have high : replyAddr.toNat + replyMax ≤ savedSP.toNat := by decide
  exact ⟨t,((CheckedRun.parser pa.encoded).join path).join (.parser pt.encoded),change,active,l,
    table.stack (.still (lo := savedSP.toNat) (hi := savedSP.toNat) pt.mem) (by decide) (by decide),
    ⟨change.resident src.tail.bytes (by rw [src.tail.addr]; omega) (by decide),
      src.tail.endAt,src.bound⟩,
    used.move (.still (lo := 0) (hi := savedSP.toNat) pt.mem) (Nat.le_refl _)⟩

end Parsing

end JobChannel.Controller
