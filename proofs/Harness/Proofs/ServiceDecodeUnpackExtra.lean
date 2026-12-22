import Harness.Proofs.ServiceDecodeUnpackSearch
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields
variable [Separate σ] [StackModel σ]

structure ExtraScan (s t : X86.State σ) (pc i k : Nat) (bs : Bytes) : Prop extends At s t pc where
  row : gpr t 3 = cell i 0
  strings : gpr t 14 = decoded
  base : gpr t 12 = pcAt 0x29480
  index : gpr t 15 = BitVec.ofNat 64 (k*28)
  name : CText s.external (gpr t 13) bs

omit [StackModel σ] in
theorem At.text (p : At s t pc) (src : CText s.external x bs) : CText t.external x bs := by
  have := p.args.above
  have := p.args.depth
  have := src.lo
  have := src.hi
  exact ⟨src.lo,src.hi,src.clean,p.total.bytes src.bytes
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by
      simp only [List.length_append,List.length_cons,List.length_nil]
      unfold writes Spills SpanAt; intros; omega)⟩

theorem compareExtra (p : ExtraScan s t 0x44f0 i k bs) (hk : k < 25) :
    ∃ u, ExtraScan s u 0x44fc i k bs ∧ Changed t.external u.external (nested s) ∧
      (dword u 0 = 0 ↔ bs = metadata k) := by
  obtain ⟨a,ha,ga⟩ := x44f0 p.site.start
  have addr : gpr t 12 + (gpr t 15 <<< (0 : Nat)) + 0 = pcAt (extraAt k) := by
    rw [p.base,p.index,BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,
      BitVec.add_zero,extraAt,pcAt,pcAt,BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr] at ga
  obtain ⟨b,hb,gb⟩ := x44f4 ha
  have pb := p.toAt.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨d,w⟩ := x44f7 pb.site pb.pushRoom
  obtain ⟨u,pu,diff,eq,keep⟩ := pb.strcmp w (Nat.lt_of_lt_of_le (by decide) p.wide)
    (xs := bs) (by rw [hb.mem,gb,ga]; exact p.toAt.text p.name)
    (extraName hk) (by rw [gb,ga]; rfl)
  rw [hb.mem] at diff
  refine ⟨u,⟨pu,?_,?_,?_,?_,?_⟩,diff,eq⟩
  · rw [keep 3 (by decide),gb,ga]; exact p.row
  · rw [keep 14 (by decide),gb,ga]; exact p.strings
  · rw [keep 12 (by decide),gb,ga]; exact p.base
  · rw [keep 15 (by decide),gb,ga]; exact p.index
  · rw [keep 13 (by decide),gb,ga]; exact p.name

omit [StackModel σ] in
theorem extraNext (p : ExtraScan s t 0x4504 i k bs) (hk : k < 25) :
    ∃ u, ExtraScan s u (if k+1 = 25 then 0x4511 else 0x44f0) i (k+1) bs ∧
      u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x4504 p.site.start
  have idx : gpr t 15 + 0x1c = BitVec.ofNat 64 ((k+1)*28) := by
    rw [p.index,Nat.add_mul,Nat.one_mul,BitVec.ofNat_add]; rfl
  rw [idx] at ga
  obtain ⟨b,hb,gb,fb⟩ := x4508 ha
  obtain ⟨c,hc,gc⟩ := x450f hb
  have n : gpr a 15 = BitVec.ofNat 64 ((k+1)*28) := by rw [ga]; rfl
  have br : (if cond b 5 then 0x44f0 else 0x4511 : Nat) =
      (if k+1 = 25 then 0x4511 else 0x44f0) := by
    rw [fb,n]
    split <;> split
    · next h eq => rw [eq] at h; contradiction
    · rfl
    · rfl
    · next h ne =>
      have eq : (BitVec.ofNat 64 ((k+1)*28)) ≠ 0x2bc := by
        intro e
        have v := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at v
        change _ = 700 at v
        omega
      rw [beq_eq_false_iff_ne.mpr eq] at h
      contradiction
  rw [br] at hc
  have pc := p.toAt.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  refine ⟨c,⟨pc,?_,?_,?_,?_,?_⟩,hc.mem⟩
  · rw [gc,gb,ga]; exact p.row
  · rw [gc,gb,ga]; exact p.strings
  · rw [gc,gb,ga]; exact p.base
  · rw [gc,gb,n]
  · rw [gc,gb,ga]; exact p.name

def extraPC (k : Nat) := if k = 25 then 0x4511 else 0x4595

theorem extraLoop {fuel : Nat} (p : ExtraScan s t 0x44f0 i k bs)
    (hk : k < 25) (bound : k + fuel = 25) :
    ∃ u, ExtraScan s u (extraPC (search metadata bs fuel k)) i (search metadata bs fuel k) bs ∧
      Changed t.external u.external (nested s) := by
  induction fuel generalizing t k with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨a,pa,d,eq⟩ := compareExtra p hk
    obtain ⟨b,hb,gb,fb⟩ := x44fc pa.site.start
    obtain ⟨c,hc,gc⟩ := x44fe hb
    rw [fb] at hc
    have q : ExtraScan s c (if dword a 0 == 0 then 0x4595 else 0x4504) i k bs :=
      ⟨pa.toAt.later hc (by rw [gc,gb]) (by rw [gc,gb]),
        by rw [gc,gb]; exact pa.row,by rw [gc,gb]; exact pa.strings,
        by rw [gc,gb]; exact pa.base,by rw [gc,gb]; exact pa.index,
        by rw [gc,gb]; exact pa.name⟩
    rw [search]
    by_cases hit : bs = metadata k
    · rw [eq.mpr hit,beq_self_eq_true] at q
      rw [ite_eq_left hit,extraPC,ite_eq_right (by omega)]
      exact ⟨c,q,hc.mem.symm ▸ d⟩
    rw [ite_eq_right hit]
    rw [beq_eq_false_iff_ne.mpr (fun e => hit (eq.mp e))] at q
    obtain ⟨e,pe,me⟩ := extraNext q hk
    have delta : Changed t.external e.external (nested s) := by rw [me,hc.mem]; exact d
    by_cases endOfTable : k+1 = 25
    · have : fuel = 0 := by omega
      rw [this,search,extraPC,ite_eq_left endOfTable]
      rw [ite_eq_left endOfTable] at pe
      exact ⟨e,pe,delta⟩
    rw [ite_eq_right endOfTable] at pe
    obtain ⟨u,pu,du⟩ := ih pe (by omega) (by omega)
    exact ⟨u,pu,delta.trans du⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
