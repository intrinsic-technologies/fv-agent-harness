import Kernel.Proofs.RoleLoaderFetch
import Kernel.Proofs.ProcRecoveryLoadStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Elf
open ProcRecovery
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

def FromElf (w : InitialWorld) (x l t : View) : Prop :=
  ∃ z a, Load.BootPost 0 0x123fef0 0x123ff50 l z ∧ Load.AfterStack w .service x z a ∧
    ∀ off : Nat, off < 7 → ∀ v : UInt8,
      userMappedByte t.ram (elfEntry w.elfService + off) v 0 ↔
        userMappedByte z.ram (elfEntry w.elfService + off) v 0

variable {w : InitialWorld} {x l a y z u q t c : View}

theorem fetch_of_stack (hw : valid w) (out : Load.BootPost 0 0x123fef0 0x123ff50 l z)
    (post : Load.AfterStack w .service x z a)
    (keep : Frame (ProgramKeep 0) a.ram y.ram)
    (tools : RoleInstalled w .tools y c) (core : RoleInstalled w .core c u)
    (d : Directory u q) (b : Handoff q t) (off : Nat) (len : off < 7) (value : UInt8) :
    userMappedByte t.ram (elfEntry w.elfService + off) value 0 ↔
      userMappedByte z.ram (elfEntry w.elfService + off) value 0 :=
  service_loaded hw out.space.tree post.mapped post.kept.fetch post.kept.pteFrame
    keep tools core d b off len value

theorem from_elf (hw : valid w) (kept : Load.KeptRole w .service x l a)
    (keep : Frame (ProgramKeep 0) a.ram y.ram)
    (tools : RoleInstalled w .tools y c) (core : RoleInstalled w .core c u)
    (d : Directory u q) (b : Handoff q t) : FromElf w x l t := by
  obtain ⟨z,out,post⟩ := kept
  exact ⟨z,a,out,post,fetch_of_stack hw out post keep tools core d b⟩

end Kernel.Proofs.Direct.RoleLoader
