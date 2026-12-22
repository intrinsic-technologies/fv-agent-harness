import Kernel.Proofs.RoleLoaderEndpoints
import Kernel.Proofs.RoleLoaderContext
import Kernel.Proofs.FsRunBootPipes
import Kernel.Proofs.RegistryEmpty
import Kernel.Proofs.UserMapRunSmall
import Kernel.Proofs.ScheduleRunCr3

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure PipeTables (count : Nat) (m : Ram) : Prop where
  descriptors : Descriptors m (2*count)
  files : FsRun.BootPipes count m

variable {m t : Ram} {n : Nat} {s : TraceStates} {k : Nat}

theorem descriptor_files {a : Addr} (h : DescriptorArea a) : Registry.fileBytes a := by
  obtain ⟨i,d,w⟩ := h
  unfold Window at w
  rw [fd_nat] at w
  exact .inl ⟨i,by unfold Window; omega⟩

theorem descriptor_separate {a : Addr} (h : DescriptorArea a) (i : Fin 16) :
    ¬ IdentityRange i a ∧ ¬ ContextRegion i a := by
  obtain ⟨j,d,w⟩ := h
  unfold Window at w
  rw [fd_nat] at w
  have := proc_nat i
  unfold IdentityRange ContextRegion SavedRegion Window
  by_cases eq : i.val = j.val <;> omega

theorem PipeTables.start (empty : Registry.EmptyFiles m) (files : FsRun.BootPipes 0 m) :
    PipeTables 0 m := by
  exact ⟨Descriptors.empty fun i d => (empty.fd_value i d).ram rfl,files⟩

theorem PipeTables.frame (h : PipeTables n m) (f : Frame Registry.fileBytes m t) :
    PipeTables n t :=
  ⟨h.descriptors.frame (f.mono fun _ => descriptor_files),
   h.files.frame (f.mono fun _ hp => .inr hp)⟩

theorem PipeTables.install (p : Fin 4) (h : PipeTables p.val m)
    (old : Frame DescriptorArea m t) (allocated : FsRun.BootPipes (p.val+1) t) :
    PipeTables (p.val+1) (installEnds t p) := by
  refine ⟨Descriptors.install (p := p) (h.descriptors.frame old),
    allocated.frame ((installEnds_frame _ _).mono ?_)⟩
  intro a ha hit
  exact (Nat.not_lt.mpr ha.1) (descriptor_off hit).2

theorem PipeTables.topology (tables : PipeTables 4 (s k).cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser s k)
    (roles : ∀ i : Fin 16, i.val < 3 → Fields (s k).cpu.external i)
    (free : ∀ i : Fin 16, 3 ≤ i.val → field (s k).cpu.external i 688 = 0)
    (root : (s k).cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (current : memLoad (s k).cpu.external 0x20d1f0 32 = 0)
    (page : UserMap.Mapped (s k).cpu.external 0 0x103ef0000)
    (tree : SlotMap.Holds (s k).cpu.external 0) :
    Transport.initialTopology KernelLinkMap.pinned s k := by
  have active : Transport.active (s k) 0 := by
    unfold Transport.active
    rw [root,Schedule.active_slot]
  have slot : ramReadU32 (s k).cpu.external 0x20d1f0 = 0 := by
    let u : Uart.Bus := ⟨(s k).cpu.external,0,[],[]⟩
    apply UInt32.toBitVec_inj.mp
    exact (BusMemory.load_dword u 0x20d1f0 (by decide)).symm.trans
      ((BusMemory.load_ram u 0x20d1f0 32 (by decide)).trans current)
  refine ⟨⟨(roles 0 (by decide)).original first (by decide),active,slot⟩,
    page.service tree,?_,tables.descriptors.final,tables.files.final⟩
  intro i
  split
  · rename_i small
    exact ⟨(roles i small).original first small,(roles i small).state⟩
  · exact free i (by omega)

end Kernel.Proofs.Direct.RoleLoader
