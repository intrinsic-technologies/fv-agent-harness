import Harness.Proofs.ServiceStepsEntry
import Harness.Proofs.ServiceSecurePolicy
import Harness.Proofs.ServiceMainData

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Slot
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform Harness.Proofs.KernelSupport.LifterPaging
open Secure
open Pipes (Tape)
variable {s t a b : CPU} {r : KernelRun} {k i j n l u v : Nat}
    {log : Tape} {env : Environment Mem} {p : Code.Port}
    {e : Secure.Event Mem} {es : List (Secure.Event Mem)}
open Kernel.Spec.Elf History.Machine
variable {x y : Word} {m : Ram}

structure Loads (m : Ram) : Prop where
  ro : ∀ x : Word, 0x100027000 ≤ x.toNat → x.toNat < 0x10002d498 →
    PhysicalMemory.read m (phys x) = some (baByte ServiceElf.image (0x1000 + (x.toNat-0x100000000)))
  data : ∀ x : Word, 0x10002e000 ≤ x.toNat → x.toNat < 0x10002f280 →
    PhysicalMemory.read m (phys x) = some (baByte ServiceElf.image (0x1000 + (x.toNat-0x100000000)))
  zero : ∀ x : Word, 0x10002f280 ≤ x.toNat → x.toNat < 0x1013e8520 →
    PhysicalMemory.read m (phys x) = some 0

theorem atPhys (m : Mem) (ok : Area x 1) :
    PhysicalMemory.read m x = PhysicalMemory.read m.ram (phys x) := by
  simpa only [bump_zero] using inSlot m ok (i := 0) (by decide)

theorem Loads.rodata (h : Loads s.external.ram) : Constants s.external := by
  intro i lo hi
  have eq := constantAddr hi
  have ok : Area (pcAt i) 1 := .inl (by omega)
  rw [atPhys _ ok,h.ro _ (by omega) (by omega),ServiceElf.byte,
    show (pcAt i).toNat-0x100000000 = i by omega]

theorem Loads.policy (h : Loads s.external.ram) (live : Backed s.external.ram) :
    PolicyMapped s := by
  intro i lo hi
  have eq := constantAddr hi
  exact ⟨(live.perms (.inl (by omega))).1,h.rodata i lo hi⟩

theorem Loads.blank (h : Loads s.external.ram) (low : 0x10002f280 ≤ x.toNat)
    (high : x.toNat + n / 8 ≤ 0x1013e8520) (whole : n % 8 = 0) :
    memLoad s.external x n = 0 := by
  apply memLoad_eq_of_memByte whole
  intro i hi
  have eq := History.Machine.addr x i (by omega)
  unfold bump at eq
  have ok : Area (x + BitVec.ofNat 64 i) 1 := .inl (by omega)
  rw [memByte,atPhys _ ok,h.zero _ (by omega) (by omega)]
  simp [storedByte]

def WordPin (x y : Word) := ∀ i : Fin 8,
  atOffset (0x1000 + (x.toNat-0x100000000+i.val)) = storedByte y i.val

instance (x y : Word) : Decidable (WordPin x y) := by
  unfold WordPin
  infer_instance

theorem Loads.word (h : Loads s.external.ram) (low : 0x10002e000 ≤ x.toNat)
    (high : x.toNat + 8 ≤ 0x10002f280) (pin : WordPin x y) :
    memLoad s.external x 64 = y := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  have eq := History.Machine.addr x i (by omega)
  unfold bump at eq
  have ok : Area (x + BitVec.ofNat 64 i) 1 := .inl (by omega)
  rw [memByte,atPhys _ ok,h.data _ (by omega) (by omega),ServiceElf.byte,
    show (x + BitVec.ofNat 64 i).toNat-0x100000000 = x.toNat-0x100000000+i by omega]
  rw [Option.getD_some]
  exact pin ⟨i,hi⟩

theorem Loads.tools (h : Loads s.external.ram) : Tools s.external := by
  intro t
  exact h.word (by cases t <;> decide) (by cases t <;> decide) (by cases t <;> decide +kernel)

theorem Installed.layout (h : Installed r k s) : History.Machine.Layout s.external := by
  have area : ∀ x n, Writable x n → Area x n := by
    intro x n ok; unfold Writable at ok; unfold Area; omega
  refine ⟨?_,?_,?_,?_⟩
  · intro t eq i lt
    rw [eq]; exact h.text.mapped i lt
  · intro t eq x n ok
    have a : Area x n := by unfold Readable Writable at ok; unfold Area; omega
    exact (h.live.perms a).1.of_external_eq eq
  · intro t eq x n ok
    exact (h.live.perms (area x n ok)).2.of_external_eq eq
  · intro x n ok
    exact h.live.ok (area x n ok).span

theorem Installed.initialData (h : Installed r k s) (loads : Loads s.external.ram) :
    Code.InitialData s :=
  ⟨h.layout,loads.rodata,loads.tools,
    loads.blank (by decide) (by decide) (by decide),loads.blank (by decide) (by decide) (by decide),
    loads.blank (by decide) (by decide) (by decide),loads.blank (by decide) (by decide) (by decide),
    loads.blank (by decide) (by decide) (by decide)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Slot
