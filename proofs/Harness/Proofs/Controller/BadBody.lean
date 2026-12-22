import Harness.Proofs.Controller.BadText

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

omit [Bindings] in
theorem splitLength (fit : 4 ≤ raw.length) :
    ∃ n : Nat, ∃ rest : Bytes, n < 2^32 ∧ raw = le32 n ++ rest := by
  rcases raw with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals try contradiction
  refine ⟨read32 a b c d,tail,?_,?_⟩
  · have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    unfold read32; omega
  · rw [le32_read32]; rfl

variable [StackModel σ] [Separate σ]

theorem checkBody (p : Active img s 0x57a) (f : parseCode.found img)
    (utf : utfCode.found img) (l : LengthAt s size cnt idx pos calls seen tag)
    (src : Suffix s pos size raw) (pending : idx < cnt) (index : idx < 8)
    (c : calls < 2^32) (k : seen < 2^32) :
    BadRow img s ∨ ∃ body rest : Bytes,
      raw = le32 body.length ++ (body ++ rest) ∧
      0 < body.length ∧ (tag ≠ 7 → body.length ≤ argsMax) ∧ Harness.text body = true := by
  have small := sizeLimit src.bound
  have endAt := src.endAt
  by_cases full : 4 ≤ raw.length
  case neg => exact .inl (shortLength p f l pending (by omega) (by omega) small)
  obtain ⟨n,tail,bound,rfl⟩ := splitLength full
  rw [List.length_append,show (le32 n).length = 4 from rfl] at endAt
  obtain ⟨a,pa,la,v⟩ := readLength p f l src bound
  obtain ⟨b,pb,lb,w,_⟩ := writeFields pa.atEnd f la index v bound (by omega)
  by_cases sizeOK : 0 < n ∧ pos+4+n ≤ size
  case neg =>
    have bad := invalidLength pb.atEnd f lb pending w bound (by omega) sizeOK small
    exact .inl ((bad.before pb).before pa)
  by_cases cap : tag ≠ 7 → n ≤ argsMax
  case neg =>
    obtain ⟨d,pd,ld,len,x,sp,bp⟩ :=
      checkLength (pb.atEnd.atPc.site f) lb w sizeOK.1 sizeOK.2 small
    have path := pb.atEnd.read (p := locals) pd sp bp
    have arg : tag ≠ 7 := fun eq => cap fun ne => (ne eq).elim
    have bad := overCap path.atEnd f (ld.pending pending) x len bound arg (fun h => cap fun _ => h)
    exact .inl (((bad.before path).before pb).before pa)
  have tailLen : n ≤ tail.length := by omega
  have len : (tail.take n).length = n := by rw [List.length_take,Nat.min_eq_left tailLen]
  have bytes : le32 n ++ tail = le32 (tail.take n).length ++ (tail.take n ++ tail.drop n) := by
    rw [len,List.take_append_drop]
  have positive : 0 < (tail.take n).length := len.symm ▸ sizeOK.1
  have ok : tag ≠ 7 → (tail.take n).length ≤ argsMax := by rw [len]; exact cap
  by_cases valid : Harness.text (tail.take n) = true
  · exact .inr ⟨_,_,bytes,positive,ok,valid⟩
  rw [bytes] at src
  obtain ⟨d,pd,ld,v',_⟩ := payload p f l index src positive ok
  have data : Suffix d (pos+4) size (tail.take n ++ tail.drop n) :=
    (src.cut (d := le32 (tail.take n).length)).move pd.patch (fieldSafe _ _)
  exact .inl ((invalidText pd.atEnd f utf ld v' data pending valid c k).before pd)

end Parsing

end JobChannel.Controller
