import Kernel.Proofs.RegistryBootFd
import Kernel.Proofs.RegistryUser
import Kernel.Proofs.FsRunBootEnds
import Kernel.Proofs.ScheduleRunStart
import Kernel.Proofs.ScheduleRunFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Direct KernelObjects.FdPipe
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure ServiceInput (m : Ram) : Prop where
  files : BootFiles 4 m
  memory : BootMemory m
  page : UserMap.Mapped m 0 0x103ef0000

def serviceBytes (p : Addr) : Prop := bootBytes p ∨ roleBytes p ∨ fileBytes p

structure FirstState (s : TraceStates) (k : Nat) : Prop where
  topology : Transport.initialTopology FsRun.lm s k
  roles : ProcessRun.Roles s k
  channels : FsRun.Channels s k (fun _ => false)
  tables : FdTables (s k).cpu.external
  balanced : FsRun.Balanced (s k).cpu.external
  ends : FsRun.Ends (s k).cpu.external
  memory : UserRun.UserMemory (s k).cpu.external
  unused : FreeSlots (s k).cpu.external

variable {m n : Ram} {x y : View} {p ret : Addr} {i : Fin 16}
  {s : TraceStates} {j k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem BootFiles.ends (h : BootFiles j m) : FsRun.Ends m :=
  h.pipes.files.ends h.unused.readers h.unused.writers

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.frame (h : ServiceInput m) (f : Frame serviceBytes m n) : ServiceInput n :=
  ⟨h.files.frame (f.mono fun _ => Or.inr),h.memory.frame (f.mono fun _ => Or.inl),
    h.page.frame (by unfold UserMap.Small; decide) (f.mono fun a ha =>
      .inl (.inl (.inl (.inl (UserState.pages_area 0 a ha)))))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem service_stack (hp : serviceBytes p) : ¬ Window 0x1220000 0x20000 p := by
  unfold Window
  rcases hp with mem | cells
  · have := boot_bounds mem
    omega
  · have := loading_bounds (p := p) (cells.elim Or.inl (fun hf => .inr (.inl hf)))
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.stack (h : ServiceInput m)
    (f : Frame (fun a => ¬ Window 0x1220000 0x20000 a) m n) : ServiceInput n :=
  h.frame (f.mono fun _ => service_stack)

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.start (h : ServiceInput x.ram) (pc : x.pc = 0x20815d)
    (sp : x.regs[4] = 0x123ffd0) :
    Cert 7 x (fun y => Schedule.First x y ∧ ServiceInput y.ram) := by
  apply (Schedule.start pc sp).weaken
  intro y first
  refine ⟨first,?_⟩
  rw [first.ram]
  apply h.stack
  refine (Schedule.firstStack_frame x).mono ?_
  unfold Window
  intros
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.call_pick (h : ServiceInput x.ram) (pc : x.pc = 0x201f30)
    (sp : x.regs[4] = 0x123ff48) (tf : x.regs[7] = 0x123ff50) :
    Cert 8 x (fun y => Schedule.Pick x y ∧ ServiceInput y.ram) := by
  apply (Schedule.call_pick pc sp tf).weaken
  intro y call
  refine ⟨call,?_⟩
  rw [call.ram]
  apply h.stack
  refine (Schedule.pickStack_frame x).mono ?_
  unfold Window
  intros
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.first_user (h : ServiceInput (s k).cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser s k)
    (unreplaced : ∀ i : Fin 16, i.val < 3 → Transport.notReplaced FsRun.lm s k i)
    (root : (s k).cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (current : memLoad (s k).cpu.external 0x20d1f0 32 = 0)
    (pres : Present (s k).cpu.external) (nmi : InterruptFrame.Backed (s k).cpu.external) :
    FirstState s k := by
  obtain ⟨topo,roles,channels⟩ := h.files.toBootTables.first first unreplaced root current h.page
    (h.memory.toSlotMemory.tree 0).holds
  obtain ⟨tables,balanced⟩ := h.files.finish pres
  exact ⟨topo,roles,channels,tables,balanced,h.files.ends,h.memory.memory pres nmi,
    h.files.toBootTables.roles.free⟩

end Kernel.Proofs.Registry
