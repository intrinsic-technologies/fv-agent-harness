import Harness.Proofs.Controller.RecordLast
import Harness.Proofs.Controller.RecordTables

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
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

def recordBP : Word := recordSP+48
def countAddr : Word := recordSP+4
def reserveFlag (mode : Bool) : BitVec 32 := if mode then 1 else 0
def Gap (mode : Bool) (out gap : Bytes) :=
  if mode then gap.length = 6 * Harness.resultMax else gap = Harness.escape out

omit [Bindings] in
theorem Gap.exists (mode : Bool) (out : Bytes) : ∃ gap, Gap mode out gap := by
  cases mode
  · exact ⟨Harness.escape out,rfl⟩
  · exact ⟨List.replicate (6 * Harness.resultMax) 0,List.length_replicate⟩

structure Output (s : X86.State σ) (mode : Bool) (out : Bytes) : Prop where
  fit : out.length ≤ Harness.resultMax
  data : mode = false → Resident s.external resultAddr out

theorem Output.move (p : Output s mode out) (m : Delta s t hi) : Output t mode out :=
  ⟨p.fit,fun render => m.bytes (p.data render) (by decide) (InData.result p.fit).below⟩

structure ResultArgs (s : X86.State σ) (mode : Bool) (out : Bytes) : Prop where
  output : Output s mode out
  bp : gpr s 5 = recordBP
  flag : dword s 13 = reserveFlag mode
  count : memLoad s.external countAddr 32 = word32 out.length

theorem keepCount (m : Delta s t (upper recordSP)) :
    memLoad t.external countAddr 32 = memLoad s.external countAddr 32 := by
  apply memLoad_congr
  intro i lt
  have bound : i < 4 := lt
  have high : countAddr.toNat + 4 ≤ 2^64 := by decide
  unfold memByte
  have lo : upper recordSP ≤ countAddr.toNat := by decide
  rw [m.change.other]
  right
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem ResultArgs.move (p : ResultArgs s mode out) (m : Delta s t (upper recordSP))
    (bp : gpr t 5 = gpr s 5) (flag : gpr t 13 = gpr s 13) : ResultArgs t mode out :=
  ⟨p.output.move m,bp.trans p.bp,by rw [dword,flag]; exact p.flag,(keepCount m).trans p.count⟩

theorem ResultArgs.keep (p : ResultArgs s mode out) (m : Delta s t (upper recordSP))
    (fixed : Fixed s t) : ResultArgs t mode out :=
  p.move m fixed.bp (fixed 13 (by decide))

end Writing

end JobChannel.Controller
