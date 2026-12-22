import Kernel.Proofs.RoleLoaderEnd
import Kernel.Proofs.FsRunWorkLoader

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Three (w : InitialWorld) (x u : View) : Prop where
  pc : u.pc = 0x2080a4
  sp : u.regs[4] = 0x123ffd0
  bp : u.regs[5] = x.regs[5]
  data : RoleData w 3 u.ram
  ready : ∀ r, ReadyRole w r u.ram
  frame : Frame SharedRole x.ram u.ram

variable {w : InitialWorld} {r : Role} {i : Fin 16} {x y z u v t : View} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadyRole.other (a : ReadyRole w r m) (f : Frame (AcrossRole i) m n)
    (ne : r.slot ≠ i) : ReadyRole w r n :=
  ⟨a.context.frame (f.mono fun _ => AcrossRole.context ne),
    a.brk.frame (f.mono fun _ => AcrossRole.brk ne),
    a.pages.frame (f.mono fun _ => AcrossRole.pages ne)⟩

theorem RoleInstalled.shared (a : RoleInstalled w r x y) : Frame SharedRole x.ram y.ram :=
  a.frame.mono fun _ => Or.inl

theorem three_roles (s : RoleInstalled w .service x y) (b : RoleInstalled w .tools y z)
    (c : RoleInstalled w .core z u) : Three w x u := by
  refine ⟨c.pc,c.sp,c.bp.trans (b.bp.trans s.bp),c.data,?_,
    s.shared.trans (b.shared.trans c.shared)⟩
  intro r
  cases r with
  | service => exact (s.toReadyRole.other b.frame (by decide)).other c.frame (by decide)
  | tools => exact b.toReadyRole.other c.frame (by decide)
  | core => exact c.toReadyRole

theorem Three.mapped (h : Three w x u) : UserMap.Mapped u.ram 0 0x103ef0000 :=
  (h.ready .service).pages.done 0 (by decide)

theorem Three.directory (h : Three w x u) (dir : FsRun.WorkDir x.ram) : FsRun.WorkDir u.ram :=
  dir.common (h.frame.mono fun _ => Or.inl)

omit [Kernel.Proofs.NetworkConfig] in
theorem ReadyRole.handoff (a : ReadyRole w r u.ram) (d : Directory u v) (b : Handoff v t) :
    ReadyRole w r t.ram :=
  ⟨b.context (d.context a.context),b.brk (d.brk a.brk),
    a.pages.frame (d.pages.trans (b.frame.mono PipeKeep.pages))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Directory.memory (d : Directory u v) (old : Registry.BootMemory u.ram) :
    Registry.BootMemory v.ram := by
  refine old.frame (d.frame.mono ?_)
  intro p hp
  have := Registry.boot_bounds hp
  unfold DirectoryKeep Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Directory.counters (d : Directory u v) {pid : BitVec 32} (old : Counters u.ram pid) :
    Counters v.ram pid := by
  refine old.frame (d.frame.mono ?_)
  intro p hp
  unfold Controls at hp
  unfold DirectoryKeep Window
  omega

def ConsoleKeep (p : Addr) :=
  Console.Staging p ∨ Window 0x123ffd0 16 p ∨ Window 0x62a9c0 48 p

theorem Three.console_frame (h : Three w x u) (d : Directory u v) (b : Handoff v t) :
    Frame ConsoleKeep x.ram t.ram := by
  have before : Frame ConsoleKeep x.ram u.ram := h.frame.mono fun _ => Or.inr
  refine before.trans ((d.frame.mono ?_).trans (b.frame.mono ?_))
  · intro p hp
    unfold DirectoryKeep Window
    rcases hp with stage | mem
    · have := Console.Staging.bounds stage
      omega
    · unfold Window at mem; omega
  · intro p hp
    rcases hp with stage | mem
    · have := Console.Staging.bounds stage
      apply PipeKeep.high (by omega)
      unfold Window
      omega
    · unfold Window at mem
      apply PipeKeep.high (by omega)
      unfold Window
      omega

structure ConsoleReady (w : InitialWorld) (x t : View) : Prop where
  call : ∃ v, Handoff v t ∧ Frame Console.Staging x.ram v.ram
  bp : t.regs[5] = x.regs[5]
  ready : ∀ r, ReadyRole w r t.ram
  counters : Counters t.ram 4
  service : Registry.ServiceInput t.ram
  tables : FsRun.RuntimeTables w t.ram
  present : Present t.ram
  frame : Frame ConsoleKeep x.ram t.ram

end Kernel.Proofs.Direct.RoleLoader
