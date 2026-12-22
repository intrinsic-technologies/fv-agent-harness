import Harness.Proofs.TableAccess

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
variable {mem mem' : Ram} {who : Fin 16}
open Pipes (Static)

structure Row (who : Fin 16) (mem : Ram) : Prop where
  slotBase : memLoad mem ((num who.val <<< 3) + 0x20d020) 64 = c6iMetalLayout.slotBase who
  slotPml4 : memLoad mem ((num who.val <<< 3) + 0x20d120) 64 = c6iMetalLayout.slotPml4 who
  baseRead : Backed mem ((num who.val <<< 3) + 0x20d020) 8
  pml4Read : Backed mem ((num who.val <<< 3) + 0x20d120) 8

theorem layoutRead (hi : a.toNat + 8 ≤ 0x220000) (eq : ∀ x : Word, x.toNat < 0x220000 → mem'[x]? = mem[x]?) :
    memLoad mem' a 64 = memLoad mem a 64 := by
  have each : ∀ i ∈ List.range (64/8), memByte mem' (a + BitVec.ofNat 64 i) =
      memByte mem (a + BitVec.ofNat 64 i) := by
    intro j hj
    have := List.mem_range.mp hj
    change (mem'[_]?).getD 0 = (mem[_]?).getD 0
    rw [eq _ (by rw [Pipes.small_add (by omega)]; omega)]
  unfold memLoad
  generalize (0 : BitVec 64) = init
  revert each
  induction List.range (64/8) generalizing init with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,List.foldl_cons,all i List.mem_cons_self]
    exact ih _ fun j mem => all _ (List.mem_cons_of_mem _ mem)

theorem Row.preserve (s : Row who mem) (eq : ∀ x : Word, x.toNat < 0x220000 → mem'[x]? = mem[x]?) : Row who mem' := by
  have bd := (by decide : ∀ i : Fin 16,
    ((num i.val <<< 3) + 0x20d020).toNat + 8 ≤ 0x220000 ∧
    ((num i.val <<< 3) + 0x20d120).toNat + 8 ≤ 0x220000) who
  exact ⟨(layoutRead bd.1 eq).trans s.slotBase,(layoutRead bd.2 eq).trans s.slotPml4,
    s.baseRead.frame bd.1 (fun _ h => eq _ (by omega)),
    s.pml4Read.frame bd.2 (fun _ h => eq _ (by omega))⟩

theorem Row.move (s : Row who mem) (eq : Pipes.Static mem' mem) : Row who mem' :=
  s.preserve fun _ h => eq _ (by omega)

theorem recover (j : Fin 16) :
    BitVec.setWidth 64
      (BitVec.ofInt 32 ((BitVec.setWidth 32 ((Roles.procAddr j - 0x20d210) >>> 4)).toInt *
        (3089362441#32).toInt)) = num j.val := by
  revert j
  decide

structure BulkRow (who : Fin 16) (mem : Ram)  : Prop extends Row who mem where
  slotSize : memLoad mem ((num who.val <<< 3) + 0x20d0a0) 64 = num (c6iMetalLayout.slotSize who)
  sizeRead : Backed mem ((num who.val <<< 3) + 0x20d0a0) 8

theorem BulkRow.preserve (s : BulkRow who mem)
    (eq : ∀ x : Word, x.toNat < 0x220000 → mem'[x]? = mem[x]?) : BulkRow who mem' := by
  have bd := (by decide : ∀ i : Fin 16, ((num i.val <<< 3) + 0x20d0a0).toNat + 8 ≤ 0x220000) who
  exact ⟨s.toRow.preserve eq,(layoutRead bd eq).trans s.slotSize,
    s.sizeRead.frame bd (fun _ h => eq _ (by omega))⟩

theorem BulkRow.move (s : BulkRow who mem) (eq : Static mem' mem) : BulkRow who mem' :=
  s.preserve fun _ h => eq _ (by omega)

end Transfer
end JobChannel.HTTPS.Agent.Low
