import Harness.Proofs.ToolsSharedArgs
import Harness.Proofs.ToolsFrame

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}
variable {tool : Tool} {d : ObjData} {st pc : Nat} {v second value : Bool}

open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform Harness.Proofs.KernelSupport.LifterPaging

def atSlot (r : KernelRun) (k : Nat) : CPU :=
  lifted (Window.view home pages) (r.state k).cpu

def phys (x : Word) := Window.base home x.toNat

theorem phys_eq (x : Word) : phys x = KernelRamfs.userByte 1 x 0 := by
  rw [phys,Window.base,KernelRamfs.userByte,Nat.add_zero]
  unfold RingThree.word
  rw [BitVec.ofNat_add]
  rfl

theorem mapImage {v n : Nat} (lo : 0x100000000 ≤ v) (hi : v+n ≤ 0x1000af320) :
    Window.Span pages v n := by
  intro k hk
  simp only [Window.IsMapped,Window.startVA,Window.extent,pages,decide_eq_true_eq]
  omega

theorem mapCompiler : Window.Span pages (0x100047000 : Word).toNat 0x68320 :=
  mapImage (by decide) (by decide)

theorem mapArea (h : Area x n) : Window.Span pages x.toNat n := by
  intro k hk
  unfold Area at h
  simp only [Window.IsMapped,Window.startVA,Window.extent,pages,decide_eq_true_eq]
  omega

theorem inSlot (m : Mem) (sp : Window.Span pages x.toNat n) (hi : i < n) :
    PhysicalMemory.read m (bump x i) =
      PhysicalMemory.read m.ram (phys x + BitVec.ofNat 64 i) :=
  mapped_read _ (Window.reaches_byte home sp hi)

structure SlotImage (ram : Ram) : Prop where
  text : ∀ i < 0x2324, PhysicalMemory.read ram (phys 0x100000000 + BitVec.ofNat 64 i) =
    some (Kernel.Spec.Elf.baByte ToolsElf.image (0x1000+i))
  ro : ∀ i < 0x8670, PhysicalMemory.read ram (phys 0x100003000 + BitVec.ofNat 64 i) =
    some (Kernel.Spec.Elf.baByte ToolsElf.image (0x4000+i))
  compiler : ∀ i < 0x68320, PhysicalMemory.read ram (phys 0x100047000 + BitVec.ofNat 64 i) =
    some (Kernel.Spec.Elf.baByte ToolsElf.image (0xe000+i))
  present : ∀ x, Area x 1 → (PhysicalMemory.read ram (phys x)).isSome

theorem SlotImage.loaded (img : SlotImage m.ram) : Loaded m := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s eq i hi
    have base : Startup.base ToolsElf.image = 0x100000000 := ToolsElf.startup.2.2.2.2.1
    have off := (ToolsElf.info ToolsElf.byte).2.1
    rw [ToolsElf.width] at hi
    rw [base,off]
    have span : Window.Span pages (0x100000000 : Word).toNat 0x2324 :=
      mapImage (by decide) (by decide)
    refine ⟨?_,?_⟩
    · change (bump 0x100000000 i).toNat < 0x104000000
      have start : (0x100000000 : Word).toNat = 0x100000000 := rfl
      rw [bump_nat _ _ (by omega)]; omega
    rw [eq,Separate.fetch]
    exact (inSlot m span hi).trans (img.text i hi)
  · intro i hi
    exact (inSlot m (mapArea (x := 0x100003000) (n := 0x8670) (by unfold Area; decide)) hi).trans (img.ro i hi)
  · intro i hi
    exact (inSlot m mapCompiler hi).trans (img.compiler i hi)
  · intro x n ok
    refine ⟨mapArea ok,?_⟩
    intro i hi
    have point : Area (bump x i) 1 := by
      unfold Area at ok ⊢
      rw [bump_nat _ _ (by omega)]; omega
    have rd := inSlot m (mapArea point) (i := 0) (by decide)
    change PhysicalMemory.read m (bump (bump x i) 0) = PhysicalMemory.read m.ram (bump (phys (bump x i)) 0) at rd
    rw [bump_zero,bump_zero] at rd
    change (PhysicalMemory.read m (bump x i)).isSome
    rw [rd]
    exact img.present _ point

theorem commandBytes (h : KernelRamfs.UserBytes m.ram 1 0x10001c0d0 raw)
    (len : raw.length ≤ argsMax) : Resident m 0x10001c0d0 raw := by
  have area : Area 0x10001c0d0 raw.length := by
    change raw.length ≤ 65536 at len
    exact .inl (by change 0x100003000 ≤ 0x10001c0d0 ∧ 0x10001c0d0 + _ ≤ 0x100047000; omega)
  intro i hi
  rw [inSlot m (mapArea area) hi,phys_eq]
  have addr : KernelRamfs.userByte 1 0x10001c0d0 0 + BitVec.ofNat 64 i =
      KernelRamfs.userByte 1 0x10001c0d0 i := by
    rw [KernelRamfs.userByte,KernelRamfs.userByte,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr]
  exact (h i hi).2.2

end JobChannel.HTTPS.Agent.ToolsShared
