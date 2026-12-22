import Harness.Proofs.Controller.EscapeByte
import Harness.Proofs.Controller.EscapeBackSites
import Harness.Proofs.Controller.ParseAllowed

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

def loopPoint (i n : Nat) := if i = n then 0xc3e else 0xbb0

structure Encoding (s : X86.State σ) (i n : Nat) : Prop where
  bp : gpr s 5 = escapeBP
  count : gpr s 15 = word n
  neg : gpr s 13 = -word n
  now : gpr s 14 = word (i+1)
  flag : octet s 12 = if i = n then 1 else 0

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Encoding.move (l : Encoding s i n) (h : Fixed s t) : Encoding t i n :=
  ⟨h.bp.trans l.bp,(h 15 (by decide)).trans l.count,(h 13 (by decide)).trans l.neg,
   (h 14 (by decide)).trans l.now,by rw [octet,h 12 (by decide)]; exact l.flag⟩

omit [Bindings] in
theorem endBranch (lt : i < n) (small : n < 2^32) :
    ((word (i+1) + ((-word n) <<< 0) + 0 + 1) == 1) = decide (i+1 = n) := by
  have eq := Parsing.endTest (i := i+1) (n := n) (by omega) (by omega)
  rw [BitVec.shiftLeft_zero] at eq ⊢
  rw [BitVec.add_comm (word (i+1))]
  exact eq

theorem advanceEncoding (p : At img s 0xc20 escapeSP) (f : Routines img ed)
    (l : Encoding s i n) (lt : i < n) (small : n < 2^32) :
    ∃ t, Compiled.Cursor (escapeCode ed) s t (loopPoint (i+1) n) ∧ Encoding t (i+1) n ∧
      gpr t 3 = gpr s 3 + 1 ∧ gpr t 4 = gpr s 4 := by
  obtain ⟨a,pa,ea,fa⟩ := atc20 (p.start f.escape)
  obtain ⟨b,pb,eb⟩ := atc23 pa
  rw [fa,l.now,l.count,natWord (by omega),natWord (by omega)] at eb
  obtain ⟨c,pc,ec⟩ := atc27 pb
  obtain ⟨v,pv,ev⟩ := atc2a pc
  obtain ⟨w,pw,ew⟩ := atc2e pv
  obtain ⟨u,pu,eu⟩ := atc31 pw
  obtain ⟨z,pz,ez,fz⟩ := atc34 pu
  obtain ⟨t,pt,et⟩ := atc38 pz
  have first : gpr c 14 = word (i+1) := by rw [ec,eb,ea]; exact l.now
  have second : gpr c 13 = -word n := by rw [ec,eb,ea]; exact l.neg
  have cmp : gpr u 0 = word (i+1) + ((-word n) <<< 0) + 0 + 1 := by
    rw [eu,ew,ev,first,second]; rfl
  rw [fz,cmp,endBranch lt small] at pt
  refine ⟨t,?_,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · unfold loopPoint
    by_cases last : i+1 = n
    · rw [ite_eq_left last]; rw [decide_eq_true last] at pt; exact pt
    · rw [ite_eq_right last]; rw [decide_eq_false last] at pt; exact pt
  · rw [et,ez,eu,ew,ev,ec,eb,ea]; exact l.bp
  · rw [et,ez,eu,ew,ev,ec,eb,ea]; exact l.count
  · rw [et,ez,eu,ew,ev]; exact second
  · have val : gpr w 14 = word (i+1) := by rw [ew,ev]; exact first
    rw [et,ez,eu,val]; exact successor _
  · rw [octet,et,ez,eu,ew,ev,ec,eb]
    change (mergeGPR 8 (if !decide (i+1 < n) then 1 else 0) (gpr a 12)).setWidth 8 = _
    rw [narrow]
    by_cases last : i+1 = n
    · rw [ite_eq_left last,decide_eq_false (by omega : ¬ i+1 < n)]; rfl
    · rw [ite_eq_right last,decide_eq_true (by omega : i+1 < n)]; rfl
  · rw [et,ez,eu,ew,ev,ec,eb,ea]; rfl
  · rw [et,ez,eu,ew,ev,ec,eb,ea]; rfl

end Writing

end JobChannel.Controller
