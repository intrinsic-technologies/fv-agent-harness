import Harness.Proofs.ServiceDecodeUnpackStore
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
variable {bits : BitVec 32} {ks : List Nat} {obj : Nat} {f : Index}
  {v : Member} {vs : List Member}

def select (obj k : Nat) (f : Index) (v : Member) : Option Index :=
  if k = 20 then
    if obj = 1 then (if v.accepted then some f else none) else none
  else if obj = 1 ∧ k = 17 then (if v.accepted then some f else none)
  else some (put f k v.index)

def advance (obj : Nat) (f : Index) (v : Member) :=
  select obj (search key v.name 20 0) f v

def reduce (obj : Nat) (f : Index) : List Member → Option Index
  | [] => some f
  | v :: vs => (advance obj f v).bind (fun g => reduce obj g vs)

def Progress (s t : X86.State σ) (obj i : Nat) : Option Index → Prop
  | none => At s t 0x45d1
  | some f => Advanced s t obj i f

variable [Separate σ] [StackModel σ]

theorem scanMember (p : KeyScan s t 0x4493 i 0) (h : Matches s.external i j v)
    (state : Current s t.external obj i f) (small : obj ≤ 65536)
    (arg : dword s 7 = BitVec.ofNat 32 obj) :
    ∃ u, Progress s u obj i (advance obj f v) := by
  let k := search key v.name 20 0
  have bound : k ≤ 20 := (searchBound key v.name 20 0).2
  obtain ⟨a,pa,da⟩ := keyLoop (fuel := 20) p h.row (by decide) rfl
  have cur := state.move p.args da
  have saved : field32 a.external (frameAt s 56) obj := by
    rw [field32,truncLoad,cur.object]; exact arg
  obtain ⟨b,pb,base,mb⟩ := dispatch pa saved small bound
  have q : KeyScan s b (route obj k) i k := pb
  have st : Current s b.external obj i f := mb.symm ▸ cur
  have useExtra (r : KeyScan s b 0x44c4 i k) :
      ∃ u, Progress s u obj i (if v.accepted then some f else none) := by
    obtain ⟨u,pu,du⟩ := checkMetadata r h st.bits st.offset base
    have endState := st.move p.args du
    unfold Pass at pu
    split
    · next ok =>
      rw [ite_eq_left ok] at pu
      have done : Advanced s u obj i f := ⟨pu,endState.toSaved,endState.offset⟩
      exact ⟨u,done⟩
    · next err => rw [ite_eq_right err] at pu; exact ⟨u,pu⟩
  change ∃ u, Progress s u obj i (select obj k f v)
  unfold route at q
  unfold select
  by_cases miss : k = 20
  · rw [ite_eq_left miss] at q ⊢
    by_cases root : obj = 1
    · rw [ite_eq_left root] at q ⊢; exact useExtra q
    rw [ite_eq_right root] at q ⊢; exact ⟨b,q.toAt⟩
  rw [ite_eq_right miss] at q ⊢
  by_cases text : obj = 1 ∧ k = 17
  · rw [ite_eq_left text] at q ⊢; exact useExtra q
  rw [ite_eq_right text] at q ⊢
  obtain ⟨u,pu⟩ := recordKey q (by omega) st base
  rw [← h.index]
  exact ⟨u,pu⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
