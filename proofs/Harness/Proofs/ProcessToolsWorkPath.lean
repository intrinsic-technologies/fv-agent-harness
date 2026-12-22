import Kernel.Proofs.ProcessFilesPaths
import Harness.Spec.Tools.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.Direct.ProcessFiles (nameUnique)
open Harness.Spec.Headline
open _root_.JobChannel.Harness

theorem unique_path {m : Ram} {path other : Files.Path} {u : Inode}
    (h : AtPath m path u) (g : AtPath m other u) : path = other := by
  induction h generalizing other with
  | root =>
    cases g with
    | root => rfl
    | child _ _ ne => exact (ne rfl).elim
  | @child xs p u a prev _ ne _ _ up name ih =>
    cases g with
    | root => exact (ne rfl).elim
    | @child ys q _ b prev' _ _ _ _ up' name' =>
      have eq : p = q := Fin.ext (up.symm.trans up')
      subst q
      rw [ih prev',nameUnique name name']

theorem authorized_path {x : PlatformState} {p : Fin 16} {v : Nat}
    {parts : Workspace.Name}
    (workDir : AtPath x.cpu.external [literal "work"] KernelRamfs.INO_WORK)
    (ok : parts.all Tools.partOK = true)
    (atName : PathAt x p v (literal "work" :: parts)) :
    ToolIO.WorkPath x p v (literal "work" :: parts) :=
  ⟨atName,workDir,⟨parts,rfl,ok⟩,fun _ here _ there => ⟨parts,unique_path there here⟩⟩

end JobChannel.HTTPS.Agent.ProcessTools
