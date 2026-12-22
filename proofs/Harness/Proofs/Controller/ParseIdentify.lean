import Harness.Proofs.Controller.ParseInstall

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

variable [StackModel σ] [Separate σ]

theorem identify (p : Active img s 0x607) (f : parseCode.found img)
    (l : TagAt s size cnt idx pos calls keys.length tag)
    (r : InBounds size cnt idx pos calls keys.length) (table : Known s keys)
    (src : Suffix s (pos+1) size (name.length.toUInt8 :: (name ++ rest)))
    (fit : JobChannel.fits Harness.idMax name.length) (valid : name.all Harness.idChar = true)
    (fresh : name ∉ keys) (limit : keys.length < 4096) :
    ∃ t, Flow img s t 0x57a (arrays idx keys.length) ∧
      LengthAt t size cnt idx (pos+2+name.length) (calls+1) (keys.length+1) tag ∧
      Known t (keys ++ [name]) ∧ Suffix t (pos+2+name.length) size rest ∧
      memLoad t.external (field idx 0) 32 = memLoad s.external (field idx 0) 32 ∧
      memLoad t.external (field idx 4) 32 = word32 keys.length := by
  obtain ⟨a,pa,la,va,tally,index⟩ := idSetup p f l r src fit limit
  have keysBound := keyOrder table.fit
  have old := table.keep pa.patch (fieldSafe _ _) rfl keysBound
  have bytes := src.tail.move pa.patch (fieldSafe _ _)
  have few := Nat.le_trans r.tally (Nat.le_of_lt r.limit)
  obtain ⟨t,pt,lt,kt⟩ := installId pa.atEnd f la va tally old bytes fit valid fresh limit (by omega)
  have high := rowOrder (i := idx+1) (j := 8) r.limit
  have before := pa.expand (q := arrays idx keys.length) (Nat.le_add_right ..) keysBound
    (fun _ => rfl)
  have after := pt.expand (q := arrays idx keys.length)
    (rowOrder (Nat.le_of_lt r.limit)) (Nat.le_refl _) (fun _ => rfl)
  rw [rowNext] at high
  have saved := pa.patch.fieldKept (fieldSafe _ _) r.limit (off := 0)
    (by decide) (by change row idx+0+4 ≤ row idx+4; omega)
  have code := pt.patch.fieldKept (nameSafe _) r.limit (off := 0)
    (by decide) (by change row idx+0+4 ≤ row 8; omega)
  have id := pt.patch.fieldKept (nameSafe _) r.limit (off := 4)
    (by decide) (by change row idx+4+4 ≤ row 8; omega)
  exact ⟨t,before.join after,lt,kt,bytes.cut.move pt.patch (nameSafe _),code.trans saved,
    id.trans index⟩

end Parsing

end JobChannel.Controller
