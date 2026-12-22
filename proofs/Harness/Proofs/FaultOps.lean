import Harness.Proofs.ProbeReturn
import Harness.Proofs.HybridLeafMath
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
open Pipes
variable {r : KernelRun} {k l n i : Nat} {root buf sp ret va e : Word}
variable {who : Fin 16} {mem mem' : Ram} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
variable {write : Bool} {pos : Nat}

structure SizeWord (who : Fin 16) (m : Ram) : Prop where
  read : Backed m ((num who.val <<< 3) + 0x20d0a0) 8
  size : memLoad m ((num who.val <<< 3) + 0x20d0a0) 64 = num (c6iMetalLayout.slotSize who)

theorem BulkRow.sizeWord (row : BulkRow who mem) : SizeWord who mem :=
  ⟨row.sizeRead,row.slotSize⟩

theorem SizeWord.keep (h : SizeWord who mem)
    (low : ∀ x : Word, x.toNat < 0x20d210 → mem'[x]? = mem[x]?) : SizeWord who mem' := by
  have bd : ((num who.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x20d210 := by
    revert h
    exact fun _ => (by decide : ∀ j : Fin 16,
      ((num j.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x20d210) who
  refine ⟨⟨h.read.lo,h.read.hi,?_⟩,Eq.trans ?_ h.size⟩
  · intro i lt
    rw [low _ (by rw [h.read.addr lt]; omega)]
    exact h.read.live i lt
  · apply memLoad_congr
    intro j hj
    simp only [memByte,PhysicalMemory.read]
    rw [low _ (by rw [small_add (by omega)]; omega)]

def hugeFollowing (pos : Nat) := pos / hugePageSize * hugePageSize + hugePageSize
def hugeMask (write : Bool) : BitVec 32 := if write then 0x87 else 0x85

def hugeHasPerm (mem : Ram) (who : Fin 16) (pos : Nat) (write : Bool) :=
  (memLoad mem (Hybrid.entryAddr who pos) 32 &&& hugeMask write) == hugeMask write

theorem hugeWordMove (h : hugeVa who pos) (high : High mem' mem) :
    (Backed mem (Hybrid.entryAddr who pos) 4 → Backed mem' (Hybrid.entryAddr who pos) 4) ∧
    hugeHasPerm mem' who pos write = hugeHasPerm mem who pos write := by
  obtain ⟨lo,hi⟩ := Hybrid.entryAddr_bounds (.inr h)
  have eq (j : Nat) (lt : j < 4) :
      mem'[Hybrid.entryAddr who pos + BitVec.ofNat 64 j]? =
        mem[Hybrid.entryAddr who pos + BitVec.ofNat 64 j]? :=
    high _ (.inl (by rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega))
  refine ⟨fun b => ⟨b.lo,b.hi,fun j lt => by rw [eq j lt]; exact b.live j lt⟩,?_⟩
  unfold hugeHasPerm
  congr 2
  apply memLoad_congr
  intro i lt
  simp only [memByte,PhysicalMemory.read]
  rw [eq i lt]

theorem hugeFollow (h : hugeVa who pos) (lt : hugeFollowing pos < hugeVaBase + hugeBytes who) :
    hugeVa who (hugeFollowing pos) := by
  refine ⟨Nat.le_trans h.1 ?_,lt⟩
  unfold hugeFollowing hugePageSize
  omega

inductive InvalidUserSpan (mem : Ram) (who : Fin 16) (buf : Word) (len : Nat) (write : Bool) : Prop where
  | above (hi : 0x104000000 < buf.toNat + len) (noWrap : buf.toNat + len < 2 ^ 64)
      (size : SizeWord who mem) (outside : buf.toNat < hugeVaBase ∨ hugeVaBase + hugeBytes who < buf.toNat + len)
  | below (lo : buf.toNat < 0x100000000) (hi : buf.toNat + len ≤ 0x104000000)
      (size : SizeWord who mem)
  | wrap (ovf : 2 ^ 64 ≤ buf.toNat + len)
  | badPage
      (lo : 0x100000000 ≤ buf.toNat)
      (hi : buf.toNat + len ≤ 0x104000000)
      (row : Row who mem)
      (rd1 : Backed mem (pte (homeOf who) (page buf.toNat)) 4)
      (fail :
        pteHasPerm mem who (page buf.toNat) write = false ∨
        (pteHasPerm mem who (page buf.toNat) write = true ∧
         following buf.toNat < buf.toNat + len ∧
         Backed mem (pte (homeOf who) (page (following buf.toNat))) 4 ∧
         pteHasPerm mem who (page (following buf.toNat)) write = false))

  | badHuge
      (lo : hugeVaBase ≤ buf.toNat)
      (hi : buf.toNat + len ≤ hugeVaBase + hugeBytes who)
      (row : Row who mem) (size : SizeWord who mem)
      (rd1 : Backed mem (Hybrid.entryAddr who buf.toNat) 4)
      (fail :
        hugeHasPerm mem who buf.toNat write = false ∨
        (hugeHasPerm mem who buf.toNat write = true ∧
         hugeFollowing buf.toNat < buf.toNat + len ∧
         Backed mem (Hybrid.entryAddr who (hugeFollowing buf.toNat)) 4 ∧
         hugeHasPerm mem who (hugeFollowing buf.toNat) write = false))

def checkFaultCost (mem : Ram) (who : Fin 16) (buf : Word) (len : Nat) (write : Bool) : Nat :=
  if buf.toNat < 2^32 then 23
  else if buf.toNat + len ≤ 0x104000000 then
    if pteHasPerm mem who (page buf.toNat) write then 46 else 37
  else if buf.toNat < hugeVaBase then 26
  else if hugeVaBase + hugeBytes who < buf.toNat + len then 28
  else if hugeHasPerm mem who buf.toNat write then 60 else 51

def uaccessFaultCost (mem : Ram) (who : Fin 16) (buf : Word) (len : Nat) (write : Bool) : Nat :=
  if 2^64 ≤ buf.toNat + len then 9 else 13 + checkFaultCost mem who buf len write

def copyFaultCost (mem : Ram) (who : Fin 16) (buf : Word) (len : Nat) (write : Bool) : Nat :=
  if 2^64 ≤ buf.toNat + len then 26 else 39 + checkFaultCost mem who buf len write

theorem InvalidUserSpan.preserve (h : InvalidUserSpan mem who buf n write)
    (pos : 0 < n)
    (low : ∀ x : Word, x.toNat < 0x20d210 → mem'[x]? = mem[x]?)
    (high : High mem' mem) : InvalidUserSpan mem' who buf n write := by
  cases h with
  | above hi nw size outside => exact .above hi nw (size.keep low) outside
  | below lo hi size => exact .below lo hi (size.keep low)
  | wrap ovf => exact .wrap ovf
  | badPage lo hi row rd1 fail =>
    have p1Lt : page buf.toNat < pages := by unfold page pages startVA; omega
    have perm1 : pteHasPerm mem' who (page buf.toNat) write =
        pteHasPerm mem who (page buf.toNat) write :=
      pteHasPerm_move who p1Lt high
    refine .badPage lo hi (row.preserveLow low) (pteBacked_move who p1Lt high rd1) ?_
    rcases fail with f1 | ⟨ok1, cross, rd2, f2⟩
    · exact .inl (perm1.trans f1)
    · have p2Lt : page (following buf.toNat) < pages := by
        unfold page pages startVA; omega
      exact .inr ⟨perm1.trans ok1, cross, pteBacked_move who p2Lt high rd2,
        (pteHasPerm_move who p2Lt high).trans f2⟩

  | badHuge lo hi row size rd1 fail =>
    have h : hugeVa who buf.toNat := ⟨lo,by omega⟩
    have mv := hugeWordMove (write := write) h high
    refine .badHuge lo hi (row.preserveLow low) (size.keep low) (mv.1 rd1) ?_
    rcases fail with f1 | ⟨ok1,cross,rd2,f2⟩
    · exact .inl (mv.2.trans f1)
    · have mv2 := hugeWordMove (write := write) (hugeFollow h (by omega)) high
      exact .inr ⟨mv.2.trans ok1,cross,mv2.1 rd2,mv2.2.trans f2⟩

theorem InvalidUserSpan.keep (h : InvalidUserSpan mem who buf n write)
    (pos : 0 < n) (low : Static mem' mem) (high : High mem' mem) :
    InvalidUserSpan mem' who buf n write :=
  h.preserve pos (fun x hx => low x (by omega)) high

theorem checkFaultCost_eq (pos : 0 < n) (high : High mem' mem) :
    checkFaultCost mem' who buf n write = checkFaultCost mem who buf n write := by
  unfold checkFaultCost
  split
  · rfl
  split
  · rw [pteHasPerm_move who (by unfold page pages startVA; omega) high]
  split
  · rfl
  split
  · rfl
  exact congrArg (fun b : Bool => if b then 60 else 51)
    (hugeWordMove (who := who) (pos := buf.toNat) (write := write) ⟨by omega,by omega⟩ high).2

theorem uaccessFaultCost_eq (pos : 0 < n) (high : High mem' mem) :
    uaccessFaultCost mem' who buf n write = uaccessFaultCost mem who buf n write := by
  rw [uaccessFaultCost,uaccessFaultCost,checkFaultCost_eq pos high]

theorem copyFaultCost_eq (pos : 0 < n) (high : High mem' mem) :
    copyFaultCost mem' who buf n write = copyFaultCost mem who buf n write := by
  rw [copyFaultCost,copyFaultCost,checkFaultCost_eq pos high]

end Transfer
end JobChannel.HTTPS.Agent.Low
