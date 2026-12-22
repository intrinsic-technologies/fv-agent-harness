import Kernel.Proofs.DmaRunSafeAdmin
import Kernel.Proofs.RunServiceProgrammed

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Proofs.Checked.Ena
open DmaRun
open scoped Service
openEnaInternals
set_option autoImplicit false

theorem Allowed.safeCommand {cmd : ByteArray} (legal : Allowed cmd) : SafeCommand cmd := by
  rcases legal with ⟨_,fid⟩ | ⟨op,_⟩ | ⟨op,_⟩
  · exact ⟨fun _ h => absurd (fid.symm.trans h) (by decide),
           fun _ h => absurd (fid.symm.trans h) (by decide)⟩
  all_goals
    exact ⟨fun h _ => absurd (op.symm.trans h) (by decide),
           fun h _ => absurd (op.symm.trans h) (by decide)⟩

theorem Programmed.safeAdmin {cfg : Config} {d : Device} {m : Ram}
    (p : Programmed cfg d m) : SafeAdmin d m := by
  intro tail hit
  have atHead := p.command tail hit
  obtain ⟨cmd,rd,legal⟩ := atHead.entry
  exact ⟨atHead.next,cmd,rd,legal.safeCommand⟩

end Kernel.Proofs.Direct.RunService
