import Harness.Proofs.Controller.ParseCode
import Harness.Proofs.Controller.Storage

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
variable [DataModel σ] {cnt size calls start idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

def row (i : Nat) := itemsAddr.toNat + 16*i
def key (k : Nat) := idsAddr.toNat + 65*k
def field (i off : Nat) : Word := word (row i + off)
def idByte (k off : Nat) : Word := word (key k + off)

def entrySP : Word := driveSP - 8
def basePtr : Word := driveSP - 16
def savedSP : Word := driveSP - 56
def frameSP : Word := driveSP - 96
def textSP : Word := driveSP - 104
def scratch : Word := driveSP - 112

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem rowNext (i : Nat) : row (i+1) = row i + 16 := by unfold row; omega
theorem keyNext (k : Nat) : key (k+1) = key k + 65 := by unfold key; omega

theorem rowOrder (h : i ≤ j) : row i ≤ row j := by unfold row; omega
theorem keyOrder (h : i ≤ j) : key i ≤ key j := by unfold key; omega

theorem regions : 0x100001000 ≤ seenAddr.toNat ∧
    seenAddr.toNat + 4 = usedAddr.toNat ∧
    usedAddr.toNat + 4 ≤ requestAddr.toNat ∧
    bufferEnd = replyAddr.toNat ∧
    replyAddr.toNat + replyMax = row 0 ∧
    row 8 ≤ key 0 ∧ key 4096 = seenAddr.toNat+0x3450a0 ∧
    key 4096 ≤ scratch.toNat ∧ scratch.toNat ≤ savedSP.toNat := by decide

theorem rowNat (h : i < 8) (small : off ≤ 16) : (field i off).toNat = row i + off := by
  have high := rowOrder (i := i+1) (j := 8) h
  rw [rowNext] at high
  have end_ : row 8 < 2^64 := by decide
  exact natWord (by omega)

theorem idNat (h : k < 4096) (small : off ≤ 65) : (idByte k off).toNat = key k + off := by
  have high := keyOrder (i := k+1) (j := 4096) h
  rw [keyNext] at high
  have end_ : key 4096 < 2^64 := by decide
  exact natWord (by omega)

theorem rowField (i off : Nat) :
    word (16*i) + (itemsAddr <<< 0) + word off = field i off := by
  rw [BitVec.shiftLeft_zero,BitVec.add_comm (word _) itemsAddr]
  have e : itemsAddr = word itemsAddr.toNat := by decide
  unfold field row
  rw [word,word,word,BitVec.ofNat_add,BitVec.ofNat_add]
  exact congrArg (fun v => v + BitVec.ofNat 64 (16*i) + BitVec.ofNat 64 off) e

theorem rowZero (i : Nat) :
    word (16*i) + (itemsAddr <<< 0) + 0 = field i 0 := rowField i 0

theorem idPtr (k off : Nat) : idsAddr + word (65*k) + word off = idByte k off := by
  have e : idsAddr = word idsAddr.toNat := by decide
  unfold idByte key
  rw [word,word,word,BitVec.ofNat_add,BitVec.ofNat_add]
  exact congrArg (fun v => v + BitVec.ofNat 64 (65*k) + BitVec.ofNat 64 off) e

theorem sizeLimit (h : n ≤ replyMax) : n < 2^32 := Nat.lt_of_le_of_lt h (by decide)
theorem itemLimit (h : i ≤ 8) : i < 2^32 := by omega
theorem idLimit (h : k ≤ 4096) : k < 2^32 := by omega
end

theorem rowPort (h : Storage s) (index : i < 8) (size : off+4 ≤ 16) :
    DataWritable s (field i off) 4 := by
  obtain ⟨_,_,_,_,_,sep,top,_,_⟩ := regions
  have low : seenAddr.toNat ≤ row 0 := by decide
  have left := rowOrder (i := 0) (Nat.zero_le i)
  have right := rowOrder (i := i+1) (j := 8) index
  rw [rowNext] at right
  have ids := keyOrder (i := 0) (j := 4096) (by decide)
  refine h.write _ _ ?_ ?_ <;> rw [rowNat index (by omega)] <;> omega

theorem idPort (h : Storage s) (index : k < 4096) (size : off < 65) :
    DataReadable s (idByte k off) 1 ∧ DataWritable s (idByte k off) 1 := by
  have low : seenAddr.toNat ≤ key 0 := by decide
  have top : key 4096 = seenAddr.toNat+0x3450a0 := by decide
  have left := keyOrder (i := 0) (Nat.zero_le k)
  have right := keyOrder (i := k+1) (j := 4096) index
  rw [keyNext] at right
  apply h.data <;> rw [idNat index (by omega)] <;> omega

end Parsing

end JobChannel.Controller
