import Kernel.Proofs.RoleLoaderStackJournal
import Kernel.Proofs.LoaderBoundarySegments
import Kernel.Proofs.RoleLoaderInitial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Elf
open LoaderBoundary (Joined KeepsDirection)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

def ProgramKeep (i : Fin 16) (p : Addr) := SlotInit.pages i p ∨ ProgramData i p

variable {w : InitialWorld} {x a y z u q t : View} {i : Fin 16} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem program_frame (tables : Frame (SlotInit.pages i) m n)
    (bytes : Frame (ProgramData i) m n) : Frame (ProgramKeep i) m n :=
  fun p h => h.elim (tables p) (bytes p)

omit [Kernel.Proofs.NetworkConfig] in
theorem ProgramData.stable (hw : valid w) (p : Addr) (hp : ProgramData i p) :
    Resume.StableByte w p := by
  have sizes : ∀ j : Fin 16, 0x2000007 ≤ c6iMetalLayout.slotSize j := by decide
  have enough := sizes i
  refine (Registry.slot_fixed hw (.inr ⟨i,hp.1,?_⟩)).1
  change p.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
  unfold ProgramData Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem StackJournal.keep {J : Addr → UInt8 → Prop} (p : Addr) (hp : ProgramData i p) :
    ¬ Workspace p ∧ ∀ v, ¬ StackJournal i J p v :=
  ⟨hp.high,fun _ log => log.2 hp⟩

theorem StackJournal.joined {e : PlatformEnv} {b c : PlatformState} {Q : View → Prop}
    (h : Joined w e b (fun y => KeepsDirection a
      (fun z => Q z ∧ Frame (SlotInit.pages i) a.ram z.ram) y ∧
      Frame (ProgramData i) a.ram y.ram) c) :
    Joined w e b (KeepsDirection a
      (fun y => Q y ∧ Frame (ProgramKeep i) a.ram y.ram)) c := by
  obtain ⟨linked,mods,y,⟨⟨⟨out,tables⟩,df⟩,bytes⟩,mt,fr⟩ := h
  exact ⟨linked,mods,y,⟨⟨out,program_frame tables bytes⟩,df⟩,mt,fr⟩

theorem service_fetch (hw : valid w) (mapped : MappedRole w .service x a)
    (keep : Frame (ProgramKeep 0) a.ram y.ram)
    (tools : RoleInstalled w .tools y z) (core : RoleInstalled w .core z u)
    (d : Directory u q) (b : Handoff q t) (off : Nat) (len : off < 7) (value : UInt8) :
    userMappedByte t.ram (elfEntry w.elfService + off) value 0 ↔
      userMappedByte a.ram (elfEntry w.elfService + off) value 0 := by
  have kept : Frame ServiceCode a.ram y.ram := keep
  have bounds : 0x100000000 ≤ elfEntry w.elfService ∧ elfEntry w.elfService < 0x102000000 :=
    Role.entry_bounds .service hw
  exact service_code (mapped.data.memory.toSlotMemory.tree 0)
    (kept.trans (service_roles tools core d b)) (by omega) (by omega)

end Kernel.Proofs.Direct.RoleLoader
