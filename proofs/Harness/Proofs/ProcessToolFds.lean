import Harness.Proofs.ProcessToolFiles

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent

variable {x : PlatformState} {p : Fin 16} {fd : Nat} {o : Files.Description}
  {r : KernelRun} {j : Nat}

theorem pipe_fd {f : Fin 32} (num : fd = f.val) (desc : descriptor x p f o)
    (kind : ramReadU32 x.cpu.external (Transport.openFileAddr link o.val + 4) ∈ ([3,4] : List UInt32)) :
    PipeFd x p fd := by
  refine ⟨f,o,num,desc,?_⟩
  unfold KernelRamfs.kind
  change (ramReadU32 x.cpu.external (Transport.openFileAddr link o.val + 4)).toNat ∈ [3,4]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with left | right
  · rw [left]
    decide
  · rw [right]
    decide

theorem endpoint_pipe {q : Rings.Pipe} {write : Bool}
    (endpoint : Endpoint r.state p j q write) :
    PipeFd (r.state j) p (r.state j).cpu.GPR[7].toNat := by
  obtain ⟨_, f, d, num, desc, kind, _⟩ := endpoint
  apply pipe_fd num.symm desc
  rw [kind]
  cases write <;> decide

theorem file_not_pipe {u : Files.Inode} (file : Files.File x p fd o u) :
    ¬ PipeFd x p fd := by
  rintro ⟨f,d,num,desc,pipe⟩
  obtain ⟨⟨g,hg,matchFd⟩,kind,_⟩ := file
  have same : f = g := Fin.ext (num.symm.trans hg.symm)
  subst g
  have agree : d = o := Fin.ext (Nat.add_right_cancel (desc.1.symm.trans matchFd.1))
  subst d
  change (ramReadU32 x.cpu.external (Transport.openFileAddr link o.val + 4)).toNat ∈ [3,4] at pipe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with left | right
  · rw [left] at pipe
    exact (by decide : ¬ (1 : UInt32).toNat ∈ [3,4]) pipe
  · rw [right] at pipe
    exact (by decide : ¬ (2 : UInt32).toNat ∈ [3,4]) pipe

theorem scalar_read_number {u : Files.Inode}
    (read : x.cpu.GPR[0] = 0) (file : Files.File x p x.cpu.GPR[7].toNat o u) :
    FileNumber x p := by
  refine .inr (.inr (.inl ⟨?_,file_not_pipe file⟩))
  rw [read]
  decide

end Harness.Proofs.ProcessToolFiles
