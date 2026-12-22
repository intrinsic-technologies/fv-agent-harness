import Harness.Proofs.HybridCopyBridge
import Harness.Proofs.HugeMapData

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram} {d : Bool}

open VmClock (hugePde hugePhys hugePhysBounds HugeMapData HugeInstalled PhysPage)

def index (v : Nat) := (v - hugeVaBase) / hugePageSize

def physical (who : Fin 16) (v : Nat) :=
  c6iMetalLayout.slotBase who + num (userWindowSize + (v - hugeVaBase))

structure HugeLeaf (mem : Ram) (who : Fin 16) (i : Nat) : Prop where
  valid : i < Hybrid.hugePages who
  table : Backed mem (hugePde who i) 8
  entry : memLoad mem (hugePde who i) 64 = hugePhys who i ||| 0xe7
  frames : ∀ j < 512, PhysPage mem (hugePhys who i + num (4096*j))

theorem HugeLeaf.ofMap (data : HugeMapData r k root who i)
    (entry : memLoad (r.state k).cpu.external (hugePde who i) 64 = hugePhys who i ||| 0xe7) :
    HugeLeaf (r.state k).cpu.external who i :=
  ⟨data.lt,data.rd,entry,data.page⟩

private theorem hugeFlag (a : Word) :
    (a ||| 0xe7) &&& Hybrid.need true true = Hybrid.need true true := by
  have h : (a ||| 0xe7) &&& 0xe7 = 0xe7 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD j <;> cases (0xe7 : Word).getLsbD j <;> rfl
  have sub : 0xe7 &&& Hybrid.need true true = Hybrid.need true true := by decide
  have eq := congrArg (fun x => x &&& Hybrid.need true true) h
  simpa only [BitVec.and_assoc,sub] using eq

private theorem strip (a : HugeLeaf mem who i) :
    cr3PhysAddr (hugePhys who i ||| 0xe7) = hugePhys who i := by
  have b := hugePhysBounds a.valid
  have align : (hugePhys who i).toNat % hugePageSize = 0 := b.2.1.1
  have hi := b.2.2.2
  unfold hugePageSize at align hi
  apply BitVec.eq_of_toNat_eq
  rw [Hybrid.frameNat,BitVec.toNat_or]
  have div := Nat.or_div_two_pow (a := (hugePhys who i).toNat) (b := 0xe7) (n := 12)
  rw [show 0xe7 / 2^12 = 0 by decide,Nat.or_zero] at div
  change ((hugePhys who i).toNat ||| 0xe7) / 2^12 % 2^40 * 4096 = _
  rw [div]
  omega

variable {v : Nat}

theorem physical_eq (low : hugeVaBase ≤ v) (who : Fin 16) :
    physical who v = hugePhys who (index v) + num (v % hugePageSize) := by
  change _ = (c6iMetalLayout.slotBase who + num (userWindowSize + index v * hugePageSize)) + _
  rw [physical,BitVec.add_assoc,num_add]
  refine congrArg (fun x => c6iMetalLayout.slotBase who + num x) ?_
  unfold index hugeVaBase hugePageSize
  unfold hugeVaBase at low
  omega

theorem physical_add (low : hugeVaBase ≤ v) (who : Fin 16) (j : Nat) :
    physical who (v+j) = bytes (physical who v) j := by
  rw [physical,bytes,physical,BitVec.add_assoc,num_add]
  refine congrArg (fun x => c6iMetalLayout.slotBase who + num x) ?_
  omega

theorem HugeLeaf.byte (a : HugeLeaf mem who (index v)) (low : hugeVaBase ≤ v) :
    Backed mem (Hybrid.entryAddr who v) 8 ∧
    Hybrid.translate_leaf mem who v = some (physical who v) ∧
    Hybrid.writable (ramReadU64 mem (Hybrid.entryAddr who v)) = true ∧
    (mem[physical who v]?).isSome := by
  have ok : hugeVa who v := Hybrid.huge_index.mpr ⟨low,a.valid⟩
  have pde : Hybrid.entryAddr who v = hugePde who (index v) := by
    rw [Hybrid.entryAddr,ite_eq_right (Hybrid.huge_not_base ok)]
    rfl
  have perm := (Hybrid.need_iff _ true true).mp (hugeFlag (hugePhys who (index v)))
  refine ⟨pde.symm ▸ a.table,?_,?_,?_⟩
  · rw [Hybrid.translate_leaf_iff]
    dsimp only
    rw [pde,ramReadU64_eq_memLoad,a.entry,strip a]
    refine ⟨.inr ok,⟨perm.1,fun _ => perm.2.1 rfl⟩,
      (Hybrid.frameOK_huge ok _).mpr (hugePhysBounds a.valid).2.1,?_⟩
    rw [Hybrid.offset,ite_eq_right (Hybrid.huge_not_base ok)]
    exact physical_eq low who
  · rw [pde,ramReadU64_eq_memLoad,a.entry]
    exact perm.2.2 rfl
  · let u := v % hugePageSize
    have small : u < 2097152 := Nat.mod_lt _ (by decide)
    have b := (a.frames (u/4096) (by omega)).live (u%4096) (by omega)
    rw [BitVec.add_assoc,num_add,Nat.div_add_mod] at b
    rw [physical_eq low who]
    exact b

theorem Context.ofHuge (map : Direct.Mapped r k root)
    (row : BulkRow who (r.state k).cpu.external)
    (low : hugeVaBase ≤ buf.toNat)
    (pages : ∀ j < n, HugeLeaf (r.state k).cpu.external who (index (buf.toNat+j))) :
    Context r k root who buf n d (physical who buf.toNat) := by
  have byte := fun j hj => (pages j hj).byte (Nat.le_trans low (Nat.le_add_right _ _))
  refine ⟨map,row,⟨fun j hj => (byte j hj).1,?_,fun j hj _ => (byte j hj).2.2.1⟩,?_⟩
  · intro j hj
    rw [←physical_add low]
    exact (byte j hj).2.1
  · intro j hj
    rw [←physical_add low]
    exact (byte j hj).2.2.2

theorem Context.ofHugePair (map : Direct.Mapped r k root)
    (row : BulkRow who (r.state k).cpu.external)
    (low : hugeVaBase ≤ buf.toNat) (cap : n ≤ chunkMax)
    (first : HugeLeaf (r.state k).cpu.external who (index buf.toNat))
    (second : hugeFollowing buf.toNat < buf.toNat+n →
      HugeLeaf (r.state k).cpu.external who (index buf.toNat+1)) :
    Context r k root who buf n d (physical who buf.toNat) := by
  apply ofHuge map row low
  intro j hj
  have disj : index (buf.toNat+j) = index buf.toNat ∨
      (hugeFollowing buf.toNat < buf.toNat+n ∧ index (buf.toNat+j) = index buf.toNat+1) := by
    unfold index hugeFollowing hugePageSize hugeVaBase
    unfold hugeVaBase at low
    unfold chunkMax at cap
    omega
  rcases disj with same|⟨cross,next⟩
  · rw [same]
    exact first
  · rw [next]
    exact second cross

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
