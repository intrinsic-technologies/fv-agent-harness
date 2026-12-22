import Harness.Proofs.ProcessToolReads
import Harness.Proofs.ProcessToolOrigins

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent JobChannel.Harness

variable {r : KernelRun} {k n : Nat}

theorem read_origins
    (first : (r.state k).cpu.CPL = 3)
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (history : ByteHistory r k (k+n))
    (commands : ∀ j p o u, k ≤ j → j < k+n → Transport.entered Spec.Runtime.large r.state j p →
      (r.state j).cpu.GPR[0] = 0 → Files.File (r.state j) p (r.state j).cpu.GPR[7].toNat o u →
      ReadCommand r k j p u) :
    ReadOrigins r k n := by
  intro j p o u lo hi entry read file
  refine ⟨commands j p o u lo hi entry read file, ?_⟩
  intro t bound applied nonneg d ret
  have number : Files.Number (r.state j) p := by
    refine .inr ⟨?_, o, u, file⟩
    rw [read]
    decide
  have result := (files.applied p j t lo bound entry number applied).result.resolve_left
    (Int.not_lt.mpr nonneg)
  unfold Files.Success at result
  rw [read] at result
  obtain ⟨o', u', file', _, _, _, count, _⟩ := result
  obtain ⟨rfl, rfl⟩ := file_unique file file'
  have within := Nat.lt_of_lt_of_le ret (Nat.le_trans (Nat.le_of_eq count) (Nat.min_le_right _ _))
  have pos : Files.offset (fsRam r j) o + d < Files.size (fsRam r j) u := by
    change d < Files.size (fsRam r j) u - Files.offset (fsRam r j) o at within
    omega
  exact byte_source history first lo (Nat.le_of_lt hi) entry.1 pos

theorem workspace_calls
    (files : Files.History Spec.Runtime.large r.state k (k+n))
    (reads : ReadOrigins r k n)
    (net : ∀ j p, k ≤ j → j < k+n → Transport.entered Spec.Runtime.large r.state j p →
      ToolsImage r k j p → NoNetwork (r.state j) p)
    (s : Workspace.Scenario)
    (initial : s.files = Harness.Spec.ToolsEffects.manifest.map Harness.Spec.ToolsEffects.Entry.file)
    (sequence : ∀ (idx : Nat) j p, (fileCalls r k n)[idx]? = some (j,p) →
      ∃ q a, ((Workspace.program s (frames r k n)).filter ModelCall)[idx]? = some q ∧
        q.attempt = some a ∧ Issued r k j p q ∧ DescriptorOrigin r k j p a.op ∧
        Reported r j (k+n) a) :
    WorkspaceCalls r k n := by
  refine ⟨reads, net, s, initial, ?_⟩
  intro model idx j p chosen
  obtain ⟨lo, _, entry, _⟩ := mem_fileCalls.mp (List.mem_of_getElem? chosen)
  obtain ⟨q,a,matchCall,request,issued,opened,reported⟩ := sequence idx j p chosen
  exact ⟨q,a,matchCall,request,issued,opened,outcome files lo entry issued reported⟩

theorem workspace_zero (r : KernelRun) (k : Nat) : WorkspaceCalls r k 0 := by
  refine ⟨?_, ?_, { files := Harness.Spec.ToolsEffects.manifest.map Harness.Spec.ToolsEffects.Entry.file }, rfl, ?_⟩
  · intro j p o u lo hi
    omega
  · intro j p lo hi
    omega
  · intro model idx j p hit
    simp [fileCalls] at hit

theorem commands_before_user (early : (r.state k).cpu.CPL ≠ 3) :
    CommandsAccepted r k 0 := by
  intro j lo hi user
  have eq : k = j := by omega
  subst j
  exact False.elim (early user.1)

end Harness.Proofs.ProcessToolFiles
