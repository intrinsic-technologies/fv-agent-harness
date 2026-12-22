import Harness.Proofs.Broker.TransferLeg
import Harness.Proofs.Broker.WriteFrame
import Harness.Proofs.Transfer.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary.Mover

open _root_.JobChannel.Harness
variable [DataModel σ] {origin a b : X86.State σ} {i j k n : Nat} {x v : Word}
  {img : ByteArray} {vs : List Word} {d left raw : Bytes} {signals : List Signal}

structure Args where
  port : Word32
  ptr : Word
  data : Bytes

def Args.dir (q : Args) := q.port &&& 1
def Args.writing (q : Args) := !(q.dir == 0)
def Args.number (q : Args) : Word := if q.writing then 1 else 0
def Args.gate (q : Args) := if q.writing then 0x16e else 0x165
def Args.back (q : Args) := if q.writing then 0x170 else 0x167
def Args.off (q : Args) (n : Nat) := bump q.ptr n

variable {q : Args}

structure Input (img : ByteArray) (q : Args) (s : X86.State σ) : Prop where
  code : transferCode.found img
  pos : Position img s 0x128 3 [stackTop s]
  outside : OutsideTransfer (stackTop s)
  low : (stackTop s).toNat < memoryLimit σ
  port : dword s 7 = q.port
  addr : gpr s 6 = q.ptr
  amount : (dword s 2).toNat = q.data.length
  start : endText ≤ q.ptr.toNat
  fit : q.ptr.toNat + q.data.length ≤ 2^64
  safe : q.ptr.toNat + q.data.length ≤ floor ∨ (stackPtr s).toNat + 8 ≤ q.ptr.toNat
  resident : q.writing = true → Resident s.external q.ptr q.data

theorem Input.small (e : Input img q s) : q.data.length < 2^32 := by rw [← e.amount]; exact (dword s 2).isLt

structure Attempt where
  pc : Word
  op : Word
  fd : Word
  address : Word
  length : Word
  offered : Bytes
  deriving Repr, DecidableEq

def snapshot (s : X86.State σ) : Attempt :=
  ⟨s.RIP,gpr s 0,gpr s 7,gpr s 6,gpr s 2,
    if gpr s 0 = 1 then (List.range (gpr s 2).toNat).map fun i =>
      memByte s.external (bump (gpr s 6) i) else []⟩

def askFor (q : Args) (i : Nat) (left : Bytes) : Attempt :=
  ⟨pcAt q.gate,q.number,q.port.setWidth 64,q.off i,BitVec.ofNat 64 (count left),
    if q.writing then left.take (count left) else []⟩

def attempts (q : Args) (i : Nat) (left : Bytes) : List Signal → List Attempt
  | [] => if left.isEmpty then [] else [askFor q i left]
  | head :: rs => if left.isEmpty then [] else askFor q i left ::
      match head with
      | .park => attempts q i left rs
      | .reply v => if valid v left then
          attempts q (i+v.toInt.toNat) (left.drop v.toInt.toNat) rs else []

section
omit [Bindings]

theorem attempt_empty (q : Args) (i : Nat) (rs : List Signal) : attempts q i [] rs = [] := by
  cases rs <;> rfl

theorem dir_gate (q : Args) : GatePC (pcAt q.gate) := by
  unfold Args.gate
  split <;> simp [GatePC]

theorem nonempty_count (xs : Bytes) : (BitVec.ofNat 64 (count xs)).toNat = count xs := by
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide : chunkMax < 2^64))

theorem count_signed (xs : Bytes) :
    (BitVec.ofNat 64 (count xs)).toInt = (count xs : Int) := by
  have h : count xs ≤ 4096 := Nat.min_le_right _ _
  rw [BitVec.toInt_eq_toNat_cond,nonempty_count,ite_eq_left (by omega)]

end

end Binary.Mover

end JobChannel.Broker.Linked
