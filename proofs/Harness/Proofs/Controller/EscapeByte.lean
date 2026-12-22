import Harness.Proofs.Controller.EscapePlain
import Harness.Proofs.Controller.EscapeControl
import Harness.Proofs.Controller.UtfState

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

theorem Stable.first (p : Stable s x (ch :: raw)) : Stable s x [ch] := by
  refine ⟨p.source.take 1,p.ne,?_⟩
  rcases p.range with h | ⟨l,h⟩
  · left; simp only [List.length_cons,List.length_nil] at *; omega
  · right; refine ⟨l,?_⟩; simp only [List.length_cons,List.length_nil] at *; omega

theorem Stable.rest (p : Stable s x (ch :: raw)) : Stable s (x+1) raw := by
  have bound : x.toNat + 1 < 2^64 := by
    have a : seenAddr.toNat < 2^64 := by decide
    have b : bottom.toNat < 2^64 := by decide
    rcases p.range with h | ⟨_,h⟩ <;> rw [List.length_cons] at h <;> omega
  have inc : (x+1).toNat = x.toNat + 1 := bumpNat bound
  refine ⟨ByteSource.cut (d := [ch]) p.source,?_,?_⟩
  · intro h
    rw [h] at inc
    change 0 = _ at inc; omega
  · rw [inc]
    rcases p.range with h | ⟨l,h⟩
    · left; rw [List.length_cons] at h; omega
    · right; rw [List.length_cons] at h; omega

variable [Separate σ] [StackModel σ]

theorem escapeByte (p : At img s 0xbb0 escapeSP) (f : Routines img ed) (r : Constants s ed)
    (bp : gpr s 5 = escapeBP) (src : Stable s (gpr s 3) [ch]) (buf : Buffer s d) :
    ∃ t, Checked img s t escapeSP 0xc20 0xc3e d (Harness.escapeByte ch) := by
  obtain ⟨a,pa,ea⟩ := atbb0 (p.start f.escape) (src.source.read 0 (by simp))
  have m : memLoad s.external (gpr s 3 + 0) 8 = ch.toBitVec := resident8 src.source.data 0 (by simp)
  have val : dword a 0 = word32 ch.toNat := by rw [dword,ea,m]; exact UTF8.byte32 ch
  obtain ⟨b,pb,eb,fb⟩ := atbb3 pa
  obtain ⟨u,pu,eu⟩ := atbb6 pb
  rw [fb,val,natWord32 (Nat.lt_trans ch.toNat_lt (by decide))] at pu
  have prev := p.read pu (by rw [eu,eb,ea]; rfl)
  have keep := (((Fixed.refl s).write ea).same eb).same eu
  have value : dword u 0 = word32 ch.toNat := by rw [dword,eu,eb]; exact val
  by_cases ctrl : ch.toNat < 32
  · have ok := prev.last
    rw [decide_eq_true (show ch.toNat ≤ 31 by omega)] at ok
    obtain ⟨t,pt⟩ := controlByte ok f (r.move prev.delta) value (keep.bp.trans bp) (unchanged buf pu.mem)
    rw [Harness.escapeByte,ite_eq_left ctrl]
    exact ⟨t,pt.before prev keep⟩
  · have ok := prev.last
    rw [decide_eq_false (show ¬ch.toNat ≤ 31 by omega)] at ok
    have src' := src.move prev.delta
    rw [← keep 3 (by decide)] at src'
    obtain ⟨t,pt⟩ := plainByte ok f (r.move prev.delta) value src' ctrl (unchanged buf pu.mem)
    exact ⟨t,pt.before prev keep⟩

end Writing

end JobChannel.Controller
