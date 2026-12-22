import Harness.Proofs.Controller.DriveTravel
import Harness.Proofs.Controller.Storage
import Harness.Proofs.Controller.Buffer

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
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

def recordSP : Word := driveSP - 64
def escapeSP : Word := driveSP - 128
def bottom : Word := driveSP - 144

structure Delta (s t : X86.State σ) (top : Nat) : Prop where
  change : Binary.Change s t usedAddr.toNat top
  middle : ∀ x : Word, bufferEnd ≤ x.toNat → x.toNat < bottom.toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

theorem Delta.still (eq : t.external = s.external) : Delta s t hi :=
  ⟨.still eq,fun _ _ _ => by rw [eq]⟩

theorem Delta.stack (ch : Binary.Change s t lo hi) (low : bottom.toNat ≤ lo) :
    Delta s t hi :=
  ⟨ch.expand (Nat.le_trans (by decide : usedAddr.toNat ≤ bottom.toNat) low) (Nat.le_refl _),
    fun x _ lt => ch.other x (.inl (Nat.lt_of_lt_of_le lt low))⟩

theorem Delta.then (a : Delta s t hi) (b : Delta t u hi) : Delta s u hi :=
  ⟨a.change.then b.change,fun x l h => (b.middle x l h).trans (a.middle x l h)⟩

theorem Delta.widen (h : Delta s t lo) (le : lo ≤ hi) : Delta s t hi :=
  ⟨h.change.expand (Nat.le_refl _) le,h.middle⟩

theorem Delta.load (h : Delta s t hi) (l : bufferEnd ≤ x.toNat)
    (r : x.toNat + n/8 ≤ bottom.toNat) :
    memLoad t.external x n = memLoad s.external x n := by
  have last := bottom.isLt
  apply memLoad_congr
  intro i lt
  unfold memByte
  rw [h.middle] <;> rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Delta.bytes (h : Delta s t hi) (mem : Resident s.external x raw)
    (l : bufferEnd ≤ x.toNat) (r : x.toNat + raw.length ≤ bottom.toNat) :
    Resident t.external x raw := by
  have last := bottom.isLt
  apply mem.kept (Nat.le_refl _)
  intro i lt
  apply h.middle <;> rw [bumpNat (by omega)] <;> omega

theorem Delta.source (h : Delta s t hi) (src : ByteSource s x raw)
    (l : bufferEnd ≤ x.toNat) (r : x.toNat + raw.length ≤ bottom.toNat) :
    ByteSource t x raw :=
  ⟨fun i lt => h.change.read (src.read i lt),h.bytes src.data l r⟩

theorem Delta.idCount (h : Delta s t hi) :
    memLoad t.external seenAddr 32 = memLoad s.external seenAddr 32 :=
  load32Below h.change (by decide) (by decide)

end Writing

end JobChannel.Controller
