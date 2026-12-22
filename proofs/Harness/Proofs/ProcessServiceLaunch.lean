import Harness.Proofs.ServiceStepsInstall
import Kernel.Spec.Guarantees.ProcessView.Images

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Slot
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.ProcessView (Launch Loaded InitialWindow Present covers Fresh
  FirstVisit User Unchanged)

namespace ProcessLaunch

private def u16 (f : Nat → UInt8) (n : Nat) := (f n).toNat + (f (n+1)).toNat*256
private def u32 (f : Nat → UInt8) (n : Nat) := u16 f n + u16 f (n+2)*65536
private def u64 (f : Nat → UInt8) (n : Nat) := u32 f n + u32 f (n+4)*4294967296

private def header (f : Nat → UInt8) (i : Nat) : Elf64Phdr :=
  let p := u64 f 32 + i*56
  ⟨u32 f p,u32 f (p+4),u64 f (p+8),u64 f (p+16),u64 f (p+24),u64 f (p+32),u64 f (p+40)⟩

private def Valid (f : Nat → UInt8) : Prop :=
  u16 f 56 = 4 ∧ u64 f 24 = 0x100000000 ∧
    header f 0 = ⟨1,5,0x1000,0x100000000,0x100000000,0x26d6b,0x26d6b⟩ ∧
    header f 1 = ⟨1,4,0x28000,0x100027000,0x100027000,0x6498,0x6498⟩ ∧
    header f 2 = ⟨1,6,0x2f000,0x10002e000,0x10002e000,0x1280,0x13ba520⟩ ∧
    (header f 3).isLoad = false

private theorem decode (b : ByteArray) (h : Valid (baByte b)) :
    elfPhCount b = 4 ∧ elfEntry b = 0x100000000 ∧
    parsePhdr b 0 = ⟨1,5,0x1000,0x100000000,0x100000000,0x26d6b,0x26d6b⟩ ∧
    parsePhdr b 1 = ⟨1,4,0x28000,0x100027000,0x100027000,0x6498,0x6498⟩ ∧
    parsePhdr b 2 = ⟨1,6,0x2f000,0x10002e000,0x10002e000,0x1280,0x13ba520⟩ ∧
    (parsePhdr b 3).isLoad = false := h

theorem headers :
    elfPhCount ServiceElf.image = 4 ∧ elfEntry ServiceElf.image = 0x100000000 ∧
    parsePhdr ServiceElf.image 0 = ⟨1,5,0x1000,0x100000000,0x100000000,0x26d6b,0x26d6b⟩ ∧
    parsePhdr ServiceElf.image 1 = ⟨1,4,0x28000,0x100027000,0x100027000,0x6498,0x6498⟩ ∧
    parsePhdr ServiceElf.image 2 =
      ⟨1,6,0x2f000,0x10002e000,0x10002e000,0x1280,0x13ba520⟩ ∧
    (parsePhdr ServiceElf.image 3).isLoad = false := by
  apply decode
  rw [funext ServiceElf.byte]
  unfold Valid
  decide +kernel

theorem userByteAddress_unique {m : Ram} {i : Fin 16} {va : Nat} {w w' : Bool}
    {pa pa' : BitVec 64} (h : userByteAddress m i va w pa)
    (h' : userByteAddress m i va w' pa') : pa = pa' := by
  unfold userByteAddress at h h'
  split at h
  next base wr eq =>
    simp only [eq] at h'
    exact h.2.2.2.2.trans h'.2.2.2.2.symm
  next base wr eq =>
    simp only [eq] at h'
    exact h.2.2.2.trans h'.2.2.2.symm
  next => exact h.elim

private theorem base_add (a : Window.Home) (v : Nat) :
    Window.base a v = Window.base a Window.startVA + BitVec.ofNat 64 (v - Window.startVA) := by
  unfold Window.base RingThree.word
  rw [Nat.sub_self, Nat.add_zero, ← BitVec.ofNat_add]

theorem phys_eq (x : Word) :
    phys x = c6iMetalLayout.slotBase 0 + BitVec.ofNat 64 (x.toNat - USER_VA_BASE) := by
  have h := base_add home x.toNat
  have e : Window.base home Window.startVA = c6iMetalLayout.slotBase 0 := phys_base
  rw [e] at h
  exact h

variable {m : Ram} {elf : ByteArray}

theorem loadedRead (win : InitialWindow m 0 elf) (ld : Loaded m 0 elf)
    {n : Nat} (hn : n < elfPhCount elf) {v : Nat} (cov : covers (parsePhdr elf n) v)
    (last : ∀ j, n < j → j < elfPhCount elf → ¬ covers (parsePhdr elf j) v)
    (lo : USER_VA_BASE ≤ v) (hi : v < USER_VA_BASE + 0x4000000) :
    PhysicalMemory.read m (c6iMetalLayout.slotBase 0 + BitVec.ofNat 64 (v - USER_VA_BASE)) =
      some (if v - (parsePhdr elf n).pVaddr < (parsePhdr elf n).pFilesz
        then baByte elf ((parsePhdr elf n).pOffset + (v - (parsePhdr elf n).pVaddr)) else 0) := by
  obtain ⟨w,pa,addr,read⟩ := ld n hn v cov last
  have present : Present elf ((v - USER_VA_BASE) / 4096) := .inr ⟨n,hn,v,cov,rfl⟩
  obtain ⟨res,-⟩ := win.resident (v - USER_VA_BASE) (by show _ < 0x4000000; omega) present
  rw [Nat.add_sub_cancel' lo] at res
  rw [← userByteAddress_unique addr res]
  exact read

theorem presentBacked (win : InitialWindow m 0 elf) {j : Nat} (hj : j < 0x4000000)
    (present : Present elf (j / 4096)) :
    (PhysicalMemory.read m (c6iMetalLayout.slotBase 0 + BitVec.ofNat 64 j)).isSome := by
  obtain ⟨-,ok⟩ := win.resident j hj present
  exact ok

private theorem count : elfPhCount ServiceElf.image = 4 := headers.1

private theorem covers0 {v : Nat} (lo : 0x100000000 ≤ v) (hi : v < 0x100026d6b) :
    covers (parsePhdr ServiceElf.image 0) v := by
  rw [headers.2.2.1]
  exact ⟨rfl,lo,hi⟩

private theorem covers1 {v : Nat} (lo : 0x100027000 ≤ v) (hi : v < 0x10002d498) :
    covers (parsePhdr ServiceElf.image 1) v := by
  rw [headers.2.2.2.1]
  exact ⟨rfl,lo,hi⟩

private theorem covers2 {v : Nat} (lo : 0x10002e000 ≤ v) (hi : v < 0x1013e8520) :
    covers (parsePhdr ServiceElf.image 2) v := by
  rw [headers.2.2.2.2.1]
  exact ⟨rfl,lo,hi⟩

private theorem not3 (v : Nat) : ¬ covers (parsePhdr ServiceElf.image 3) v := by
  intro h
  have load := h.1
  rw [headers.2.2.2.2.2] at load
  exact Bool.false_ne_true load

private theorem not2 {v : Nat} (hi : v < 0x10002e000) :
    ¬ covers (parsePhdr ServiceElf.image 2) v := by
  rw [headers.2.2.2.2.1]
  intro h
  have := h.2.1
  change 0x10002e000 ≤ v at this
  omega

private theorem not1 {v : Nat} (hi : v < 0x100027000) :
    ¬ covers (parsePhdr ServiceElf.image 1) v := by
  rw [headers.2.2.2.1]
  intro h
  have := h.2.1
  change 0x100027000 ≤ v at this
  omega

theorem text (win : InitialWindow m 0 ServiceElf.image) (ld : Loaded m 0 ServiceElf.image) :
    Text m := by
  intro i hi
  have cov := covers0 (v := 0x100000000 + i) (by omega) (by omega)
  have eq := loadedRead win ld (n := 0) (by rw [count]; decide) cov (by
      intro j lo up
      rw [count] at up
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl|rfl|rfl
      · exact not1 (by omega)
      · exact not2 (by omega)
      · exact not3 _)
    (by unfold USER_VA_BASE; omega) (by unfold USER_VA_BASE; omega)
  rw [headers.2.2.1] at eq
  have off : 0x100000000 + i - USER_VA_BASE = i := by unfold USER_VA_BASE; omega
  rw [off] at eq
  simp only [Nat.add_sub_cancel_left, hi, ↓reduceIte] at eq
  rw [phys_base]
  exact eq

theorem loads (win : InitialWindow m 0 ServiceElf.image) (ld : Loaded m 0 ServiceElf.image) :
    Loads m := by
  refine ⟨?_,?_,?_⟩
  · intro x lo hi
    have cov := covers1 (v := x.toNat) lo hi
    have eq := loadedRead win ld (n := 1) (by rw [count]; decide) cov (by
        intro j lo' up
        rw [count] at up
        have : j = 2 ∨ j = 3 := by omega
        rcases this with rfl|rfl
        · exact not2 (by omega)
        · exact not3 _)
      (by unfold USER_VA_BASE; omega) (by unfold USER_VA_BASE; omega)
    rw [headers.2.2.2.1] at eq
    have small : x.toNat - 0x100027000 < 0x6498 := by omega
    simp only [small, ↓reduceIte] at eq
    have off : 0x28000 + (x.toNat - 0x100027000) = 0x1000 + (x.toNat - 0x100000000) := by
      omega
    rw [off] at eq
    rw [phys_eq]
    exact eq
  · intro x lo hi
    have cov := covers2 (v := x.toNat) (by omega) (by omega)
    have eq := loadedRead win ld (n := 2) (by rw [count]; decide) cov (by
        intro j lo' up
        rw [count] at up
        have : j = 3 := by omega
        subst this
        exact not3 _)
      (by unfold USER_VA_BASE; omega) (by unfold USER_VA_BASE; omega)
    rw [headers.2.2.2.2.1] at eq
    have small : x.toNat - 0x10002e000 < 0x1280 := by omega
    simp only [small, ↓reduceIte] at eq
    have off : 0x2f000 + (x.toNat - 0x10002e000) = 0x1000 + (x.toNat - 0x100000000) := by
      omega
    rw [off] at eq
    rw [phys_eq]
    exact eq
  · intro x lo hi
    have cov := covers2 (v := x.toNat) (by omega) hi
    have eq := loadedRead win ld (n := 2) (by rw [count]; decide) cov (by
        intro j lo' up
        rw [count] at up
        have : j = 3 := by omega
        subst this
        exact not3 _)
      (by unfold USER_VA_BASE; omega) (by unfold USER_VA_BASE; omega)
    rw [headers.2.2.2.2.1] at eq
    have big : ¬ x.toNat - 0x10002e000 < 0x1280 := by omega
    simp only [big, ↓reduceIte] at eq
    rw [phys_eq]
    exact eq

theorem present {p : Nat} (h : pages p = true) : Present ServiceElf.image p := by
  unfold pages at h
  have h' := of_decide_eq_true h
  by_cases stack : 0x3ef0 ≤ p ∧ p < 0x3ff0
  · exact .inl stack
  refine .inr ?_
  have lt : p < 0x13e9 := by omega
  rw [count]
  have back : (USER_VA_BASE + p*4096 - USER_VA_BASE) / 4096 = p := by
    unfold USER_VA_BASE; omega
  by_cases a : p < 0x27
  · exact ⟨0,by decide,USER_VA_BASE + p*4096,
      covers0 (by unfold USER_VA_BASE; omega) (by unfold USER_VA_BASE; omega),back⟩
  by_cases b : p < 0x2e
  · exact ⟨1,by decide,USER_VA_BASE + p*4096,
      covers1 (by unfold USER_VA_BASE; omega) (by unfold USER_VA_BASE; omega),back⟩
  · exact ⟨2,by decide,USER_VA_BASE + p*4096,
      covers2 (by unfold USER_VA_BASE; omega) (by unfold USER_VA_BASE; omega),back⟩

theorem backed (win : InitialWindow m 0 ServiceElf.image) : Backed m := by
  intro x mapped
  obtain ⟨lo,hi,live⟩ := mapped
  change 4294967296 ≤ x.toNat at lo
  change x.toNat < 4294967296 + 67108864 at hi
  have e : x.toNat - Window.startVA = x.toNat - USER_VA_BASE := rfl
  rw [e] at live
  rw [phys_eq]
  exact presentBacked win (by unfold USER_VA_BASE; omega) (present live)

variable {r : KernelRun} {k stop : Nat}

structure Begin (r : KernelRun) (k : Nat) : Prop where
  text : Text (r.state k).cpu.external
  data : Loads (r.state k).cpu.external
  live : Backed (r.state k).cpu.external
  start : (r.state k).cpu.RIP = pcAt 0
  sp : stackPtr (cpu r k) = 0x103feffc0

end ProcessLaunch
end JobChannel.HTTPS.Agent.ServiceElf.Slot
