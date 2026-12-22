import Kernel.Proofs.RegistryUnmap
import Kernel.Proofs.UserRunMemory
import Kernel.Proofs.SlotModelBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def exceptionBytes (p : Addr) : Prop :=
  (DescriptorTables c6iMetalLayout).contains p ∨ Window 0x121ffd0 48 p

structure Exceptions (m : Ram) : Prop where
  installed : UserFault.Installed m
  ist : ∀ p, Window 0x121ffd0 48 p → (peek m p).isSome

structure BootMemory (m : Ram) : Prop extends SlotMemory m where
  exceptions : Exceptions m

def bootBytes (p : Addr) : Prop := slotBytes p ∨ Window 0x121ffd0 48 p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {m n : Ram} {p : Addr} {i : Fin 16} {j k : Nat}
  {rs : Regs}

omit [Kernel.Proofs.NetworkConfig] in
theorem exception_bounds (hp : exceptionBytes p) :
    (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069) ∨
    (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) := hp

omit [Kernel.Proofs.NetworkConfig] in
theorem exception_fixed (hw : valid w) (hp : exceptionBytes p) : nicFixed w p := by
  have := exception_bounds hp
  have outside : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold DeviceSafe
    omega
  refine ⟨⟨?_,fun hit => outside (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩,
    outside,by unfold Window; omega,by unfold Window; omega⟩
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Exceptions.frame (h : Exceptions m) (hf : Frame exceptionBytes m n) : Exceptions n := by
  refine ⟨h.installed.frame (hf.mono fun _ => Or.inl),fun p hp => ?_⟩
  rw [hf p (.inr hp)]
  exact h.ist p hp

theorem Exceptions.cold (hb : Booted pin w e b) (atC : ColdPhase.At w e sig b k c) :
    Exceptions c.cpu.external := by
  have start : Exceptions b.cpu.external :=
    ⟨UserFault.boot hb,fun p hp => UserRun.TrapBacked.boot hb p (.inr hp)⟩
  apply start.frame
  apply (RunCold.retained hb atC.path).mono
  intro p hp
  have := exception_bounds hp
  unfold RunMac.LocalStore Workspace
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Exceptions.trap (h : Exceptions m) (pres : Present m) : UserRun.TrapBacked m := by
  rintro p (rsp | ist)
  · change 0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000 at rsp
    exact pres p (.inr (.inl (.inr (by omega))))
  · exact h.ist p ist

omit [Kernel.Proofs.NetworkConfig] in
theorem BootMemory.memory (h : BootMemory m) (pres : Present m) (nmi : InterruptFrame.Backed m) :
    UserRun.UserMemory m :=
  ⟨h.holes,h.exceptions.installed,h.exceptions.trap pres,nmi,h.backed⟩

theorem BootMemory.slot (h : BootMemory c.cpu.external) (r : SlotModel.Boundary w e c) :
    UserRun.UserMemory c.cpu.external :=
  h.memory r.present r.backed

theorem BootMemory.cold (hb : Booted pin w e b) (exit : Paging.Exit w e sig b j)
    (atC : ColdPhase.At w e sig b k c)
    (keep : Frame BootPT.area (traceWith e sig b j).cpu.external c.cpu.external) :
    BootMemory c.cpu.external :=
  ⟨.cold hb exit atC keep,.cold hb atC⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem boot_bounds (hp : bootBytes p) :
    (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1220000) ∨ 0x1a00000 ≤ p.toNat := by
  rcases hp with slot | ist
  · have := slot_bounds slot
    omega
  · unfold Window at ist
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem boot_exception (hp : exceptionBytes p) : bootBytes p := by
  rcases hp with desc | ist
  · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at desc
    exact .inl (.inl (.inr (by unfold Descriptors.Area; omega)))
  · exact .inr ist

omit [Kernel.Proofs.NetworkConfig] in
theorem BootMemory.frame (h : BootMemory m) (f : Frame bootBytes m n) : BootMemory n :=
  ⟨h.toSlotMemory.frame (f.mono fun _ => Or.inl),
    h.exceptions.frame (f.mono fun _ => boot_exception)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BootMemory.replace (h : BootMemory m) (tree : UserState.Tree n i)
    (backing : UserRun.SlotBacked n i)
    (keep : Frame (fun p => outsideSlot i p ∨ Window 0x121ffd0 48 p) m n) : BootMemory n := by
  refine ⟨h.toSlotMemory.replace tree backing (keep.mono fun _ => Or.inl),
    h.exceptions.frame (keep.mono ?_)⟩
  intro p hp
  rcases hp with desc | ist
  · have area : UserState.Protected p := by
      change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at desc
      exact .inr (by unfold Descriptors.Area; omega)
    refine .inl ⟨.inl area,?_,fun hit => area.off_write i (.inl hit)⟩
    intro hit
    have leaf : SlotModel.Leaf p := ⟨i,leaf_bounds hit⟩
    have := leaf.bounds
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at desc
    omega
  · exact .inr ist

omit [Kernel.Proofs.NetworkConfig] in
theorem BootMemory.nic_init (h : BootMemory m) (hw : valid w) (f : Frame (nicFixed w) m n) :
    BootMemory n :=
  ⟨h.toSlotMemory.nic_init hw f,h.exceptions.frame (f.mono fun _ => exception_fixed hw)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BootMemory.stable (h : BootMemory m) (hw : valid w) (f : Frame (Resume.StableByte w) m n) :
    BootMemory n :=
  ⟨h.toSlotMemory.stable hw f,h.exceptions.frame (f.mono fun _ hp => (exception_fixed hw hp).1)⟩

end Kernel.Proofs.Registry
