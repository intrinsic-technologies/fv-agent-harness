import X86Proofs.Step.Paging
import X86Proofs.Step.Exception

namespace Harness.Proofs.KernelSupport.Paging

open X86 X86.Machine X86.Helpers X86Proofs
open scoped X86.Runtime.Syntax

def slot (parent va : BitVec 64) (shift : Nat) : BitVec 64 :=
  Runtime.concatBits (leftSize := 12) (rightSize := 52) 0
    (Runtime.concatBits (leftSize := 40) (rightSize := 12) (parent.extractLsb' 12 40)
      (Runtime.concatBits (leftSize := 9) (rightSize := 3) (va.extractLsb' shift 9) 0))

def physical (pte va : BitVec 64) : BitVec 64 :=
  Runtime.concatBits (leftSize := 52) (rightSize := 12)
    (Runtime.concatBits (leftSize := 12) (rightSize := 40) 0 (pte.extractLsb' 12 40))
    (va.extractLsb' 0 12)

structure Path where
  pml4e : BitVec 64
  pdpte : BitVec 64
  pde : BitVec 64
  pte : BitVec 64

def EntryAt (ram : Ram) (addr value : BitVec 64) : Prop :=
  ∃ bytes : Nat → UInt8, (∀ i < 8, ram[addr + BitVec.ofNat 64 i]? = some (bytes i)) ∧
    assembleBytes 64 8 bytes = value

structure Path.InRam (p : Path) (ram : Ram) (cr3 va : BitVec 64) : Prop where
  l4 : EntryAt ram (slot cr3 va 39) p.pml4e
  l3 : EntryAt ram (slot p.pml4e va 30) p.pdpte
  l2 : EntryAt ram (slot p.pdpte va 21) p.pde
  l1 : EntryAt ram (slot p.pde va 12) p.pte

structure Path.Ready (p : Path) : Prop where
  present4 : Level_5_Or_4_Paging_PML4E_Type.P p.pml4e = 1
  present3 : Level_5_Or_4_Paging_PDPTE_PD_Type.P p.pdpte = 1
  present2 : Level_5_Or_4_Paging_PDE_Type.P p.pde = 1
  present1 : Level_5_Or_4_Paging_PTE_Type.P p.pte = 1
  small4 : Level_5_Or_4_Paging_PML4E_Type.RESERVED p.pml4e = 0
  small3 : Level_5_Or_4_Paging_PDPTE_PD_Type.PS p.pdpte = 0
  small2 : Level_5_Or_4_Paging_PDE_Type.PS p.pde = 0
  accessed4 : Level_5_Or_4_Paging_PML4E_Type.A p.pml4e = 1
  accessed3 : Level_5_Or_4_Paging_PDPTE_PD_Type.A p.pdpte = 1
  accessed2 : Level_5_Or_4_Paging_PDE_Type.A p.pde = 1
  accessed1 : Level_5_Or_4_Paging_PTE_Type.A p.pte = 1
  dirty : Level_5_Or_4_Paging_PTE_Type.D p.pte = 1
  executable4 : Level_5_Or_4_Paging_PML4E_Type.XD p.pml4e = 0
  executable3 : Level_5_Or_4_Paging_PDPTE_PD_Type.XD p.pdpte = 0
  executable2 : Level_5_Or_4_Paging_PDE_Type.XD p.pde = 0
  executable1 : Level_5_Or_4_Paging_PTE_Type.XD p.pte = 0

def Path.translation (p : Path) (l : Address_Translation) : Translation where
  linear_address := l.linear_address
  size_in_bytes := l.num_bytes
  guest_physical_address := physical p.pte l.linear_address
  physical_address := physical p.pte l.linear_address
  is_write_allowed := Level_5_Or_4_Paging_PTE_Type.RW p.pte == 0b1 and
    Level_5_Or_4_Paging_PDE_Type.RW p.pde == 0b1 and
    Level_5_Or_4_Paging_PDPTE_PD_Type.RW p.pdpte == 0b1 and
    Level_5_Or_4_Paging_PML4E_Type.RW p.pml4e == 0b1
  is_user_mode_address := Level_5_Or_4_Paging_PTE_Type.US p.pte == 0b1 and
    Level_5_Or_4_Paging_PDE_Type.US p.pde == 0b1 and
    Level_5_Or_4_Paging_PDPTE_PD_Type.US p.pdpte == 0b1 and
    Level_5_Or_4_Paging_PML4E_Type.US p.pml4e == 0b1
  is_execute_disabled := false
  is_shadow_stack_address := Level_5_Or_4_Paging_PTE_Type.RW p.pte == 0b0 and
    Level_5_Or_4_Paging_PTE_Type.D p.pte == 0b1 and
    Level_5_Or_4_Paging_PDE_Type.RW p.pde == 0b1 and
    Level_5_Or_4_Paging_PDPTE_PD_Type.RW p.pdpte == 0b1 and
    Level_5_Or_4_Paging_PML4E_Type.RW p.pml4e == 0b1
  is_guest_physical_address_valid := false
  page_pat_pcd_pwt := Runtime.concatBits (leftSize := 2) (rightSize := 1)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1)
      (p.pte.extractLsb' 7 1) (p.pte.extractLsb' 4 1)) (p.pte.extractLsb' 3 1)
  memory_type := .Memory_Type_Unknown

open scoped X86.Machine.Hardware

end Harness.Proofs.KernelSupport.Paging
