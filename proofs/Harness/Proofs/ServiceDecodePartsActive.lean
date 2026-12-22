import Harness.Proofs.ServiceDecodeTable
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

namespace Parts
variable {mode : Bool} {obj addr : Nat} {f : Fields.Index} {expected : Bytes}
variable {tab : Table}

def forbidden (emit : Bool) : BitVec 32 := if emit then 0xfff1fdff else 0xfffdfdff
def allowEmpty (emit : Bool) : BitVec 32 := if emit then 0 else 1
def fieldsAt (s : X86.State σ) := frameAt s 144
def middle (s : X86.State σ) (j : Nat) := (stackPtr s).toNat ≤ j+264 ∧ j+72 < (stackPtr s).toNat

structure Active (s t ancestor : X86.State σ) (pc obj i : Nat) (mode : Bool) (items : List Item) : Prop
    extends At s t ancestor pc where
  index : dword t 12 = BitVec.ofNat 32 i
  base : gpr t 13 = values
  ptr : gpr t 3 = if mode then frameAt ancestor 480 else 0
  label : gpr t 14 = gpr s 6
  one : dword t 15 = 1
  masks : memLoad t.external (frameAt s 44) 32 = forbidden mode
  empties : memLoad t.external (frameAt s 48) 32 = allowEmpty mode
  stop : memLoad t.external (frameAt s 56) 64 = cell obj 4
  batch : Batch ancestor t.external items

abbrev Kept (t u : X86.State σ) := ∀ r ∈ preserved, gpr u r = gpr t r

theorem Active.later (p : Active s t ancestor pc obj i mode items) (q : Cursor partsCode t u j)
    (sp : gpr u 4 = gpr t 4) (keep : Kept t u) : Active s u ancestor j obj i mode items :=
  ⟨p.toAt.later q (keep 5 (by decide)) sp,
    by rw [dword,keep 12 (by decide)]; exact p.index,(keep 13 (by decide)).trans p.base,
    (keep 3 (by decide)).trans p.ptr,(keep 14 (by decide)).trans p.label,
    by rw [dword,keep 15 (by decide)]; exact p.one,q.mem.symm ▸ p.masks,
    q.mem.symm ▸ p.empties,q.mem.symm ▸ p.stop,q.mem.symm ▸ p.batch⟩

theorem Active.returning {next : List Item} (p : Active s t ancestor pc obj i mode items)
    (q : At s u ancestor j) (keep : Kept t u)
    (diff : Changed t.external u.external P)
    (bound : ∀ l, P l → middle s l ∨ BatchArea ancestor l)
    (batch : Batch ancestor u.external next) : Active s u ancestor j obj i mode next := by
  have := p.args.depth
  have := p.args.above
  have := p.args.parent.depth
  have := p.args.parent.localNat 480 (by decide)
  have := p.args.room.2
  have := p.args.localNat 44 (by decide)
  have := p.args.localNat 48 (by decide)
  have := p.args.localNat 56 (by decide)
  unfold middle BatchArea at bound
  refine ⟨q,by rw [dword,keep 12 (by decide)]; exact p.index,(keep 13 (by decide)).trans p.base,
    (keep 3 (by decide)).trans p.ptr,(keep 14 (by decide)).trans p.label,
    by rw [dword,keep 15 (by decide)]; exact p.one,?_,?_,?_,batch⟩
  · exact (diff.load _ _ (by omega) (fun l lo hi bad => by have := bound l bad; omega)).trans p.masks
  · exact (diff.load _ _ (by omega) (fun l lo hi bad => by have := bound l bad; omega)).trans p.empties
  · exact (diff.load _ _ (by omega) (fun l lo hi bad => by have := bound l bad; omega)).trans p.stop

theorem Active.resume (p : Active s t ancestor pc obj i mode items)
    (q : At s u ancestor j) (keep : Kept t u)
    (diff : Changed t.external u.external P) (bound : ∀ l, P l → middle s l) :
    Active s u ancestor j obj i mode items := by
  have := p.args.depth
  have := p.args.above
  have := p.args.parent.depth
  have := p.args.parent.localNat 480 (by decide)
  unfold middle at bound
  refine p.returning q keep diff (fun l h => .inl (bound l h)) (p.batch.move p.args.parent diff ?_ ?_)
  · intro l lo hi bad; have := bound l bad; omega
  · intro l atBatch bad; have := bound l bad; unfold BatchArea at atBatch; omega

theorem Args.grid (a : Args s ancestor) :
    (fieldsAt s).toNat = (stackPtr s).toNat - 152 ∧ (fieldsAt s).toNat + 80 ≤ 0x103ff0000 := by
  have := a.depth
  have := a.room.2
  have := a.localNat 144 (by decide)
  unfold fieldsAt; omega

theorem Args.gridMove (a : Args s ancestor) (grid : Fields.Grid m (fieldsAt s) f)
    (diff : Changed m m' (nested s)) : Fields.Grid m' (fieldsAt s) f := by
  have := a.grid
  have := a.depth
  exact grid.move diff a.grid.2 (by unfold nested SpanAt; intros; omega)

theorem Args.field (a : Args s ancestor) (grid : Fields.Grid m (fieldsAt s) f)
    (hk : k < 20) (eq : l+4*k = 144) : field32 m (frameAt s l) (f.get k) := by
  have := a.grid
  have := a.localNat l (by omega)
  have := a.depth
  have := Fields.slot_nat a.grid.2 hk
  have loc : frameAt s l = Fields.slot (fieldsAt s) k := BitVec.eq_of_toNat_eq (by omega)
  rw [loc]; exact grid k hk

theorem Args.batchNonzero (a : Args s ancestor) : frameAt ancestor 480 ≠ 0 := by
  have := a.parent.depth
  have := a.parent.localNat 480 (by decide)
  intro eq; have := congrArg BitVec.toNat eq; change _ = 0 at this; omega

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
