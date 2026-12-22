import Harness.Proofs.ServiceDecodeProjectTally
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

structure At (s t : X86.State σ) (pc : Nat) (tab : Table) (seen : List Bytes)
    (items : List Item) : Prop extends InReply s t pc 0 where
  rows : gpr t 12 = values
  zero : dword t 15 = 0
  table : Contains t.external tab
  names : Seen t.external seen
  batch : Batch s t.external items
  ro : Constants s.external

structure Slots (s : X86.State σ) (m : σ) (raw : Bytes) (tab : Table) (a i cnt : Nat)
    (total : BitVec 32) (chunks : List Bytes) : Prop where
  pins : Pins s m raw a
  pos : 0 < a
  live : a < tab.limit
  bound : a+1 < (tab.row a).next
  stop : memLoad m (frameAt s 144) 64 = cell a 4
  index : field32 m (frameAt s 48) i
  amount : memLoad m (frameAt s 56) 32 = total
  step : memLoad m (frameAt s 72) 64 = BitVec.ofNat 64 cnt
  tally : Tally m raw tab a i cnt total chunks

def Writes (s : X86.State σ) (j : Nat) :=
  ((stackPtr s).toNat ≤ j+2048 ∧ j+152 < (stackPtr s).toNat) ∨
  ((stackPtr s).toNat ≤ j+144 ∧ j+128 < (stackPtr s).toNat) ∨
  (0x1008a7744 ≤ j ∧ j < 0x1008a7748) ∨ (0x100de7780 ≤ j ∧ j < 0x100de79a4)

theorem Writes.away (h : ReplyArgs s) : TableAway (Writes s) := by
  have := h.depth
  unfold TableAway Writes; intros; omega

theorem Slots.move (p : Slots s m raw tab a i cnt total chunks) (args : ReplyArgs s)
    (ch : Changed m m' (Writes s)) (h : Contains m tab) :
    Slots s m' raw tab a i cnt total chunks := by
  have := args.depth
  have := args.room.2
  have := args.localNat 144 (by decide)
  have := args.localNat 48 (by decide)
  have := args.localNat 56 (by decide)
  have := args.localNat 72 (by decide)
  have := h.top a p.pos p.live
  have := h.bound
  exact ⟨p.pins.move args ch (by unfold Apart Writes; intros; omega),p.pos,p.live,p.bound,
    (ch.load _ _ (by omega) (by unfold Writes; intros; omega)).trans p.stop,
    (ch.load _ _ (by omega) (by unfold Writes; intros; omega)).trans p.index,
    (ch.load _ _ (by omega) (by unfold Writes; intros; omega)).trans p.amount,
    (ch.load _ _ (by omega) (by unfold Writes; intros; omega)).trans p.step,
    p.tally.move (by omega) ch (Writes.away args)⟩

def LocalStep (s : X86.State σ) (j : Nat) :=
  (stackPtr s).toNat ≤ j+152 ∧ j+48 < (stackPtr s).toNat

theorem At.later (p : At s t pc tab seen items) (q : Cursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3)
    (rows : gpr u 12 = gpr t 12) (zero : gpr u 15 = gpr t 15) : At s u j tab seen items :=
  ⟨p.toInReply.later q bp sp len,rows.trans p.rows,by rw [dword,zero]; exact p.zero,
    q.mem.symm ▸ p.table,q.mem.symm ▸ p.names,q.mem.symm ▸ p.batch,p.ro⟩

theorem At.store {val : BitVec n} (p : At s t pc tab seen items) (q : InReply s u j 0)
    (w : PutBlock t u j x val) (ch : Changed t.external u.external P)
    (loc : ∀ j, P j → LocalStep s j) : At s u j tab seen items := by
  have := p.args.depth
  unfold LocalStep at loc
  have save : ∀ j, 0x1008a7744 ≤ j → j < 0x100de79a4 → ¬ P j := by
    intro l lo hi bad; have := loc l bad; omega
  have away : TableAway P := fun l lo hi => save l (by omega) (by omega)
  exact ⟨q,by rw [w.regs]; exact p.rows,by rw [dword,w.regs]; exact p.zero,
    p.table.move ch away,p.names.transport ch save,p.batch.move p.args ch away
      (by intro l hl bad; have := loc l bad; unfold BatchArea at hl; omega),p.ro⟩

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
