import Harness.Proofs.Controller.ParseCompare
import Harness.Proofs.Controller.ParsePrevSites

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

theorem Comparing.next (r : Comparing s d raw i) (m : t.external = s.external)
    (e : Minor s t) (k : gpr t 2 = word j) : Comparing t d raw j := by
  refine ⟨?_,?_,(e 6 (by decide)).trans r.len,k⟩
  · rw [e 9 (by decide)]; exact UTF8.sameBytes r.fresh m
  · rw [e 10 (by decide)]; exact UTF8.sameBytes r.old m

theorem nextPair (h : Site parseCode s 0x6cb) (r : Comparing s d raw i)
    (more : i+1 < d.length) (fit : d.length < 2^64) :
    ∃ t, Compiled.Cursor parseCode s t 0x6c0 ∧ Minor s t ∧ Comparing t d raw (i+1) := by
  obtain ⟨a,pa,ea⟩ := at6cb (Compiled.start h)
  obtain ⟨b,pb,eb,fb⟩ := at6ce pa
  obtain ⟨t,pt,et⟩ := at6d1 pb
  have k : gpr a 2 = word (i+1) := by rw [ea,r.pos,successor]; rfl
  have c : gpr a 6 = word d.length := by rw [ea]; exact r.len
  have diff := distinct fit (j := i+1) (by omega) (by omega)
  rw [fb,k,c,beq_eq_false_iff_ne.mpr diff] at pt
  have keep := (((Minor.refl s).write ea).same eb).same et
  exact ⟨t,pt,keep,r.next pt.mem keep (by rw [et,eb,k])⟩

theorem mismatch {s : X86.State σ} {i : Nat} (h : Site parseCode s 0x6c0) (r : Comparing s d raw i)
    (lt : i < d.length) (fit : d.length < 2^64)
    (len : d.length = raw.length) (diff : d ≠ raw)
    (prefixEq : ∀ j, ∀ hj : j < i, d[j]'(by omega) = raw[j]'(by omega)) :
    ∃ t, Compiled.Cursor parseCode s t 0x684 ∧ Minor s t ∧
      ∃ j, j < d.length ∧ gpr t 2 = word j := by
  have high : i < raw.length := by omega
  obtain ⟨a,pa,ma,k⟩ := compareBytes h r lt high
  by_cases eq : d[i] = raw[i]
  · rw [ite_eq_left eq] at pa
    have next : ∀ j, ∀ hj : j < i+1, d[j]'(by omega) = raw[j]'(by omega) := by
      intro j hj
      by_cases last : j = i
      · subst j; exact eq
      exact prefixEq j (by omega)
    have more : i+1 < d.length := by
      by_cases enough : i+1 < d.length
      · exact enough
      · exact (diff (List.ext_getElem len (fun j _ _ => next j (by omega)))).elim
    obtain ⟨b,pb,mb,rb⟩ := nextPair pa.toSite (r.next pa.mem ma k) more fit
    obtain ⟨t,pt,mt,last⟩ := mismatch pb.toSite rb more fit len diff next
    exact ⟨t,(pa.join pb).join pt,(ma.then mb).then mt,last⟩
  · rw [ite_eq_right eq] at pa
    exact ⟨a,pa,ma,i,lt,k⟩
termination_by d.length-i
decreasing_by omega

theorem different (h : Site parseCode s 0x684) (len : gpr s 6 = word n)
    (index : gpr s 2 = word i) (lt : i < n) (small : n < 2^32) :
    ∃ t, Compiled.Cursor parseCode s t 0x688 ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,fa⟩ := at684 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := at686 pa
  rw [fa,subword index (by omega),subword len small,ne32 lt small] at pt
  exact ⟨t,pt,et.trans ea⟩

end Parsing

end JobChannel.Controller
