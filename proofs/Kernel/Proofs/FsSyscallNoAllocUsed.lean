import Kernel.Proofs.FsSyscallNoAlloc
import Kernel.Proofs.FsRecoverySysCloseChannels

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes Channels Owners number fileKind object
  KeepsPipe SkipsExec marked channels_of_rights slot_read pipe_nat active_pipe linked_pipe)
open Kernel.Proofs.Direct.ProcessRun (Roles RoleBytes role_eq live_before)
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n r : Ram} {w : InitialWorld} {t : TraceStates} {j k l p : Nat}
  {i q : Fin 16} {d : Fin 32} {owner : Owners} {U : Fin 4 → Prop}

def UsedAt (m : Ram) (q : Fin 4) : Prop := ramReadU32 m (pipeAddr lm q.val) = 1

def NoAllocationOn (U : Fin 4 → Prop) (m n : Ram) : Prop :=
  ∀ q, U q → UsedAt n q → UsedAt m q

theorem NoAllocation.on (h : NoAllocation m n) (U : Fin 4 → Prop) : NoAllocationOn U m n :=
  fun q _ used => h q used

theorem continuousOn (small : p < 4) (inU : U ⟨p,small⟩)
    (steps : ∀ a, k ≤ a → a < l → NoAllocationOn U (t a).cpu.external (t (a+1)).cpu.external)
    (used : ramReadU32 (t l).cpu.external (pipeAddr lm p) = 1) : KeepsPipe t k l p := by
  intro a lo hi
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases eq : a = l+1
    · rw [eq]; exact used
    have prior := steps l (by omega) (by omega) ⟨p,small⟩ inU used
    exact ih (fun b low up => steps b low (by omega)) prior (by omega)

theorem Retains.channelsUsed (h : Retains (t k).cpu.external (t l).cpu.external)
    (rt : RuntimeTables w (t l).cpu.external) (old : Channels t k owner)
    (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (prior : ∀ q, live lm (t l) q → live lm (t k) q) (roles : Roles t l)
    (skip : ∀ q d, number (t l).cpu.external q d ≠ 0 →
      marked (ramReadU32 (t l).cpu.external (fdAddr lm q d)) → SkipsExec t k l q)
    (steps : ∀ a, k ≤ a → a < l →
      NoAllocationOn (UsedAt (t l).cpu.external) (t a).cpu.external (t (a+1)).cpu.external) :
    Channels t l owner := by
  apply channels_of_rights rt.balanced
  · intro q d
    have bound := rt.files.slots q d
    rw [slot_read] at bound
    exact bound
  intro q d alive
  dsimp only
  intro nz pipe
  obtain ⟨lo,word⟩ := h.slot q d nz
  have eq : number (t k).cpu.external q d = number (t l).cpu.external q d :=
    congrArg UInt16.toNat lo.symm
  obtain ⟨kind,obj⟩ := h.description rt nz
  have right := old.right (prior q alive) eq nz kind obj pipe
  rw [← word] at right
  rcases right with ⟨boot,orig,unreplaced,bit,idx,src⟩ | ⟨later,own⟩
  · have keep := continuousOn boot.1 (active_used rt nz pipe) steps (active_used rt nz pipe)
    exact .inl ⟨Direct.FsRun.boot_after boot le keep,(roles.boot q alive orig.1).1,
      Direct.FsRun.exec_after unreplaced (skip q d nz bit),bit,idx,src⟩
  exact .inr ⟨fun now => later (Direct.FsRun.boot_prior seen le now),own⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
