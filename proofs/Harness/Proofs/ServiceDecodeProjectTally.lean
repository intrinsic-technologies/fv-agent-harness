import Harness.Proofs.ServiceDecodeProjectLocate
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

variable {items : List Item} {item : Item} {num : Nat}

namespace Projection

variable {tab : Table} {f : Fields.Index} {cnt : Nat} {total : BitVec 32}

def tallyStep (m : σ) (i cnt : Nat) (total : BitVec 32) :=
  total + BitVec.ofNat 32 (if cnt = 0 then 0 else 1) +
    memLoad m (cell i 16) 32 - memLoad m (cell i 12) 32

def Tally (m : σ) (raw : Bytes) (tab : Table) (a i cnt : Nat) (total : BitVec 32)
    (chunks : List Bytes) : Prop :=
  ∀ out, project tab (Controller.owner .primeCounting).model = some (a,out) →
    Chain m raw (tab.row a).next (a+1) true 0 chunks ∧
    ∃ lo tail, Chain m raw (tab.row a).next i (cnt == 0) lo tail ∧
      total + BitVec.ofNat 32 (fragment (cnt == 0) tail).length =
        BitVec.ofNat 32 (fragment true chunks).length

theorem Tally.move (p : Tally m raw tab a i cnt total chunks)
    (le : (tab.row a).next ≤ 65537) (ch : Changed m m' P) (away : TableAway P) :
    Tally m' raw tab a i cnt total chunks := by
  intro out ok
  obtain ⟨full,lo,tail,rest,size⟩ := p out ok
  exact ⟨full.transport le ch (fun j l h => away j l (by omega)),
    lo,tail,rest.transport le ch (fun j l h => away j l (by omega)),size⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Tally.step (p : Tally m raw tab a i cnt total chunks) (small : i < (tab.row a).next)
    (limit : (tab.row a).next ≤ 65537) (top : (tab.row i).next ≤ 65537)
    (link : field32 m (cell i 4) (tab.row i).next) :
    Tally m raw tab a (tab.row i).next (cnt+1) (tallyStep m i cnt total) chunks := by
  intro out ok
  obtain ⟨full,lo,tail,rest,size⟩ := p out ok
  generalize hstop : (tab.row a).next = stop at rest small limit ⊢
  cases rest with
  | nil => omega
  | @cons _ _ _ l r j xs _ le _ lr fit next left right more =>
    have eq := (congrArg BitVec.toNat (next.symm.trans link))
    rw [u32_nat (by omega),u32_nat (by omega)] at eq
    subst j
    refine ⟨hstop ▸ full,r,xs,more,?_⟩
    unfold tallyStep
    unfold field32 at left right
    rw [left,right,show r = (r-l)+l by omega,BitVec.ofNat_add (r-l) l,← BitVec.add_assoc,
      BitVec.add_sub_cancel]
    have sl : ((raw.drop l).take (r-l)).length = r-l := by
      rw [List.length_take,List.length_drop]; omega
    rw [fragment,List.length_append,List.length_append,sl] at size
    have sep : (if (cnt == 0) = true then ([] : Bytes) else [44]).length =
        (if cnt = 0 then 0 else 1) := by simp only [beq_iff_eq]; split <;> rfl
    rw [sep,BitVec.ofNat_add,BitVec.ofNat_add] at size
    rw [show (cnt+1 == 0) = false from rfl]
    simpa only [BitVec.add_assoc] using size

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Tally.finish (p : Tally m raw tab a i cnt total chunks) (done : ¬ i < (tab.row a).next)
    (ok : project tab (Controller.owner .primeCounting).model = some (a,items)) :
    Chain m raw (tab.row a).next (a+1) true 0 chunks ∧
      total = BitVec.ofNat 32 (fragment true chunks).length := by
  obtain ⟨full,lo,tail,rest,size⟩ := p items ok
  have eq : tail = [] := Classical.byContradiction (fun h => done (rest.lt.mpr h))
  rw [eq,fragment,List.length_nil,show BitVec.ofNat 32 0 = 0#32 from rfl,BitVec.add_zero] at size
  exact ⟨full,size⟩

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
