import Harness.Proofs.Controller.BadId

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

def ItemPrefix (keys : List Bytes) (raw : Bytes) : Prop :=
  ∃ x : Item, ∃ rest : Bytes,
    raw = x.encode ++ rest ∧ x.valid = true ∧ (keys ++ ids [x]).Nodup

omit [Bindings] in
theorem freshAppend (orig : keys.Nodup) (fresh : name ∉ keys) : (keys ++ [name]).Nodup := by
  refine List.nodup_append.mpr ⟨orig,by simp,?_⟩
  intro x hx y hy eq
  rw [List.mem_singleton] at hy
  exact fresh ((eq.trans hy) ▸ hx)

variable [StackModel σ] [Separate σ]

theorem checkCall (p : Active img s 0x607) (f : parseCode.found img) (utf : utfCode.found img)
    (l : TagAt s size cnt idx pos calls keys.length tool.tag)
    (r : InBounds size cnt idx pos calls keys.length) (table : Known s keys)
    (src : Suffix s (pos+1) size raw) (limit : keys.length < 4096) (orig : keys.Nodup) :
    BadRow img s ∨ ItemPrefix keys (tool.tag :: raw) := by
  rcases checkId p f l r table src limit with bad | ⟨name,rest,rfl,fit,valid,fresh⟩
  · exact .inl bad
  obtain ⟨a,pa,la,_,bytes,_,_⟩ := identify p f l r table src fit valid fresh limit
  have few := Nat.le_trans r.tally (Nat.le_of_lt r.limit)
  rcases checkBody pa.atEnd f utf la bytes r.more r.limit (by omega) (by omega) with
    bad | ⟨body,tail,rfl,positive,cap,ok⟩
  · exact .inl (bad.before pa)
  have sizeOK : JobChannel.fits argsMax body.length :=
    ⟨positive,cap (by cases tool <;> decide)⟩
  refine .inr ⟨.call ⟨tool,name,body⟩,tail,?_,?_,freshAppend orig fresh⟩
  · simp only [Item.encode,List.append_assoc,List.cons_append,List.nil_append]
  · simp only [Item.valid,Call.valid,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨fit,valid⟩,sizeOK⟩,ok⟩

theorem checkMessage (p : Active img s 0x578) (f : parseCode.found img)
    (utf : utfCode.found img) (l : TagAt s size cnt idx pos calls keys.length 7)
    (r : InBounds size cnt idx pos calls keys.length)
    (src : Suffix s (pos+1) size raw) (orig : keys.Nodup) :
    BadRow img s ∨ ItemPrefix keys (7 :: raw) := by
  obtain ⟨a,pa,la⟩ := messageHeader p f l r
  have few := Nat.le_trans r.tally (Nat.le_of_lt r.limit)
  rcases checkBody pa.atEnd f utf la (src.move pa.patch localSafe)
    r.more r.limit (by omega) (idLimit r.used) with bad | ⟨body,tail,rfl,positive,_,ok⟩
  · exact .inl (bad.before pa)
  have size := src.fit
  rw [List.length_append,List.length_append] at size
  refine .inr ⟨.message body,tail,?_,?_,?_⟩
  · simp only [Item.encode,Frame.bytes,Frame.header,List.append_assoc,List.cons_append]
  · simp only [Item.valid,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨positive,by omega⟩,ok⟩
  · rw [show ids [.message body] = [] from rfl,List.append_nil]; exact orig

theorem checkItem (p : Active img s 0x520) (f : parseCode.found img)
    (utf : utfCode.found img) (l : Loop s size cnt idx pos calls keys.length)
    (pending : idx < cnt) (fit : cnt ≤ 8) (tally : calls ≤ idx)
    (table : Known s keys) (src : Suffix s pos size raw)
    (limit : keys.length < 4096) (orig : keys.Nodup) :
    BadRow img s ∨ ItemPrefix keys raw := by
  have e := src.endAt
  cases raw with
  | nil =>
    have same : pos = size := by simpa using e
    rw [same] at l
    exact .inl (missingTag p f l pending)
  | cons tag tail =>
    rw [List.length_cons] at e
    have r : InBounds size cnt idx pos calls keys.length :=
      ⟨src.bound,fit,pending,by omega,tally,table.fit⟩
    by_cases ok : tag.toNat ≤ 7
    case neg => exact .inl (invalidTag p f l r src ok)
    obtain ⟨a,pa,la,_⟩ := decodeTag p f l r src ok
    have bytes := src.tail.move pa.patch (fieldSafe _ _)
    by_cases msg : tag = 7
    · subst tag
      rw [splitAtTag,ite_eq_left rfl] at pa
      exact (checkMessage pa.atEnd f utf la r bytes orig).imp_left (fun bad => bad.before pa)
    rw [splitAtTag,ite_eq_right msg] at pa
    obtain ⟨tool,rfl⟩ := toolTag ok msg
    have old := table.keep pa.patch (fieldSafe _ _) rfl (keyOrder table.fit)
    exact (checkCall pa.atEnd f utf la r old bytes limit orig).imp_left (fun bad => bad.before pa)

end Parsing

end JobChannel.Controller
