import Kernel.Proofs.Tables
import Kernel.Spec.Statement

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace BootPT

def rootLo : Table := ⟨0x1a00000,1,fun _ => 0x1a01023⟩
def ptrLo : Table := ⟨0x1a01000,1,fun j => (0x1a04000 + BitVec.ofNat 64 (4096*j)) ||| 0x23⟩
def dirLo : Table := ⟨0x1a04000,512,fun j => (0x1a10000 + BitVec.ofNat 64 (4096*j)) ||| 0x23⟩
def leafLo : Table := ⟨0x1a10000,512*512,fun i =>
  if i == 0 then 0 else BitVec.ofNat 64 (i*4096) ||| 0x63⟩
def rootHi : Table := ⟨0x1a00800,1,fun _ => 0x1a02023⟩
def ptrHi : Table := ⟨0x1a02020,252,fun j =>
  (0x2100000 + BitVec.ofNat 64 (4096*(4+j))) ||| 0x23⟩
def dirHi : Table := ⟨0x2104000,252*512,fun k =>
  (0x2200000 + BitVec.ofNat 64 (4096*k)) ||| 0x23⟩
def leafHi : Table := ⟨0x2200000,252*512*512,fun i =>
  BitVec.ofNat 64 (0x100000000 + i*4096) ||| 0x63⟩

def tables := [rootLo,ptrLo,dirLo,leafLo,rootHi,ptrHi,dirHi,leafHi]
def Ready (m : Ram) : Prop := ∀ t ∈ tables, t.Holds m
def area (p : Addr) := 0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000

theorem bounded : ∀ t ∈ tables, t.bounded := by
  simp only [tables,List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem pairwise : tables.Pairwise Table.separate := by
  decide

theorem inside (t : Table) (h : t ∈ tables) :
    0x1a00000 ≤ t.base.toNat ∧ t.base.toNat + 8*t.count ≤ 0x21a00000 := by
  simp only [tables,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

private theorem high_dir (m : Ram) :
    Nat.fold ((256-4)*512) (fun i _ r => ramWriteU64 r
      (c6iMetalLayout.pageTables.base + 0x700000#64 + BitVec.ofNat 64 (0x1000*4 + 8*i))
      ((c6iMetalLayout.pageTables.base + 0x800000#64 + BitVec.ofNat 64 (4096*i)) ||| 0x23#64)) m =
    Table.install m dirHi :=
  Table.install_offset m 0x2100000 _ 0x4000 dirHi.word (fun i => 0x1000*4 + 8*i) (fun _ => rfl)

private theorem high_ptr (m : Ram) :
    Nat.fold (256-4) (fun i _ r => ramWriteU64 r
      (c6iMetalLayout.pageTables.base + 0x2000#64 + BitVec.ofNat 64 (8*(4+i)))
      ((c6iMetalLayout.pageTables.base + 0x700000#64 + BitVec.ofNat 64 (4096*(4+i))) ||| 0x23#64)) m =
    Table.install m ptrHi :=
  Table.install_offset m 0x1a02000 _ 32 ptrHi.word (fun i => 8*(4+i)) (fun i => by omega)

theorem real (m : Ram) :
    installBootPageTables c6iMetalLayout m =
    Table.applyAll (zeroPhysRange ⟨0x1a00000,0x9000⟩ m) tables := by
  unfold installBootPageTables
  dsimp only
  simp only [Table.applyAll,tables,List.foldl_cons,List.foldl_nil]
  rw [high_dir,high_ptr,
      Table.install_one (a := c6iMetalLayout.kernelPml4),
      Table.install_one (a := c6iMetalLayout.kernelPml4 + BitVec.ofNat 64 (8 * 256))]
  simp only [Table.install,storeWords,leafHi,leafLo,dirLo,ptrLo,rootLo,rootHi]
  rfl

end BootPT
end Kernel.Proofs.Direct
