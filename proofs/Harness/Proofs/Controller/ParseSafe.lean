import Harness.Proofs.Controller.ParsePatch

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
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

structure Safe (p : Limit) : Prop where
  rowBase : row 0 ≤ p.items
  idBase : key 0 ≤ p.names

variable {p : Limit}
section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem localSafe : Safe locals := ⟨by decide,by decide⟩
theorem fieldSafe (i off : Nat) : Safe (fields i off) :=
  ⟨Nat.le_trans (rowOrder (Nat.zero_le i)) (Nat.le_add_right ..),(by decide : key 0 ≤ key 4096)⟩
theorem nameSafe (k : Nat) : Safe (names k) := ⟨(by decide : row 0 ≤ row 8),keyOrder (Nat.zero_le _)⟩
theorem arraySafe (i k : Nat) : Safe (arrays i k) :=
  ⟨rowOrder (Nat.zero_le _),keyOrder (Nat.zero_le _)⟩

theorem Safe.before (a : Safe p) (low : usedAddr.toNat ≤ n)
    (high : n < row 0) : ¬p.allows n := by
  have le := a.rowBase
  have ids := a.idBase
  have bound : row 0 ≤ key 0 := by decide
  have bound' : row 0 ≤ scratch.toNat := by decide
  unfold Limit.allows
  omega

theorem Safe.rows (a : Safe p) (low : row 0 ≤ n)
    (high : n < row 8) (before : n < p.items) : ¬p.allows n := by
  have ids := a.idBase
  have bound : row 8 ≤ key 0 := by decide
  have bound' : row 8 ≤ scratch.toNat := by decide
  have start : usedAddr.toNat ≤ row 0 := by decide
  unfold Limit.allows
  omega

theorem Safe.identifiers (_a : Safe p) (low : key 0 ≤ n)
    (high : n < key 4096) (before : n < p.names) : ¬p.allows n := by
  have bound : row 8 ≤ key 0 := by decide
  have bound' : key 4096 ≤ scratch.toNat := by decide
  have start : usedAddr.toNat ≤ key 0 := by decide
  unfold Limit.allows
  omega

theorem Safe.counter (a : Safe p) (off : p.count = false)
    (high : n < seenAddr.toNat+4) : ¬p.allows n := by
  have start : seenAddr.toNat + 4 ≤ row 0 := by decide
  have bound : row 0 ≤ key 0 := by decide
  have bound' : row 0 ≤ scratch.toNat := by decide
  have left := a.rowBase
  have right := a.idBase
  unfold Limit.allows
  simp only [off, Bool.false_eq_true, false_and, false_or]
  omega

end

theorem Patch.countKept (f : Patch s t p) (a : Safe p) (off : p.count = false) :
    memLoad t.external seenAddr 32 = memLoad s.external seenAddr 32 :=
  f.load (by decide) fun _ _ hi => a.counter off hi

theorem Patch.buffer (h : Patch s t p) (a : Safe p) (buf : Buffer s d) : Buffer t d := by
  have lo : usedAddr.toNat ≤ requestAddr.toNat := by decide
  have last : bufferEnd ≤ row 0 := by decide
  have end_ : row 0 ≤ 2^64 := by decide
  have fit : requestAddr.toNat + d.length ≤ bufferEnd := Nat.add_le_add_left buf.size _
  have first : usedAddr.toNat + 4 ≤ row 0 := by decide
  exact ⟨buf.size,h.bytes buf.bytes (by omega) (fun _ _ _ => a.before (by omega) (by omega)),
    (h.load (by decide) (fun _ _ b => a.before (by omega) (by omega))).trans buf.used,
    h.change.read buf.read,h.change.write buf.write,buf.room.move h.change⟩

theorem Patch.fieldKept (h : Patch s t p) (a : Safe p) (idx : i < 8)
    (size : off + 4 ≤ 16) (pre : row i + off + 4 ≤ p.items) :
    memLoad t.external (Parsing.field i off) 32 = memLoad s.external (Parsing.field i off) 32 := by
  have pos := rowNat (off := off) idx (by omega)
  have high := rowOrder (i := i+1) (j := 8) idx
  rw [rowNext] at high
  have low := rowOrder (Nat.zero_le i)
  have last : row 8 ≤ 2^64 := by decide
  refine h.load (by omega) ?_
  intro x l r
  exact a.rows (by omega) (by omega) (by omega)

theorem Patch.idKept (h : Patch s t p) (a : Safe p)
    (idx : k < 4096) (pre : key (k+1) ≤ p.names) :
    memLoad t.external (idByte k 0) 8 = memLoad s.external (idByte k 0) 8 := by
  have pos := idNat (off := 0) idx (by decide)
  have high := keyOrder (i := k+1) (j := 4096) idx
  rw [keyNext] at high pre
  have low := keyOrder (Nat.zero_le k)
  have last : key 4096 ≤ 2^64 := by decide
  refine h.load (by omega) ?_
  intro x l r
  exact a.identifiers (by omega) (by omega) (by omega)

end Parsing

end JobChannel.Controller
