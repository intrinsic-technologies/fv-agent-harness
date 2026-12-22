import Harness.Proofs.ServiceDecodeProjectMemset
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

structure Pins (s : X86.State σ) (m : σ) (raw : Bytes) (a : Nat) : Prop where
  out : memLoad m (frameAt s 120) 64 = batchBase
  count : memLoad m (frameAt s 104) 64 = BitVec.ofNat 64 raw.length
  source : memLoad m (frameAt s 112) 64 = rawBase
  root : memLoad m (frameAt s 64) 64 = BitVec.ofNat 64 a

def Apart (s : X86.State σ) (P : Nat → Prop) :=
  ∀ j, ((stackPtr s).toNat ≤ j+128 ∧ j+104 < (stackPtr s).toNat) ∨
    ((stackPtr s).toNat ≤ j+72 ∧ j+64 < (stackPtr s).toNat) → ¬ P j

theorem Pins.move (p : Pins s m raw a) (args : ReplyArgs s) (ch : Changed m m' P)
    (off : Apart s P) : Pins s m' raw a := by
  have := args.depth
  have := args.room.2
  have := args.localNat 120 (by decide)
  have := args.localNat 112 (by decide)
  have := args.localNat 104 (by decide)
  have := args.localNat 64 (by decide)
  exact ⟨(ch.load _ _ (by omega) (fun j lo hi => off j (by omega))).trans p.out,
    (ch.load _ _ (by omega) (fun j lo hi => off j (by omega))).trans p.count,
    (ch.load _ _ (by omega) (fun j lo hi => off j (by omega))).trans p.source,
    (ch.load _ _ (by omega) (fun j lo hi => off j (by omega))).trans p.root⟩

structure RootData (s : X86.State σ) (m : σ) (raw : Bytes) (tab : Table) (a : Nat)
    (chunks seen : List Bytes) : Prop where
  pins : Pins s m raw a
  table : Contains m tab
  names : Seen m seen
  pos : 0 < a
  live : a < tab.limit
  spans : ∀ items, project tab (Controller.owner .primeCounting).model = some (a,items) →
    Chain m raw (tab.row a).next (a+1) true 0 chunks

theorem RootData.move (p : RootData s m raw tab a chunks seen) (args : ReplyArgs s)
    (ch : Changed m m' P) (off : Apart s P)
    (save : ∀ j, 0x1008a7744 ≤ j → j < 0x100de79a4 → ¬ P j) :
    RootData s m' raw tab a chunks seen := by
  have := p.table.top a p.pos p.live
  have := p.table.bound
  exact ⟨p.pins.move args ch off,p.table.move ch (fun j lo hi => save j (by omega) (by omega)),
    p.names.transport ch save,p.pos,p.live,
    fun items h => (p.spans items h).transport (by omega) ch (fun j lo hi => save j (by omega) (by omega))⟩

variable [Separate σ]

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
