import Kernel.Proofs.SysCallDup2HandlerRetention
import Kernel.Proofs.FsSyscallNoAllocUsed

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes Channels Owners number fileKind object
  KeepsPipe SkipsExec marked channels_of_rights slot_read pipe_nat active_pipe linked_pipe)
open Kernel.Proofs.Direct.ProcessRun (Roles RoleBytes role_eq live_before)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Survivors UsedAt NoAllocationOn continuousOn
  file_index file_fields active_used)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {w : InitialWorld} {t : TraceStates} {k l : Nat} {owner : Owners}
  {i q : Fin 16} {d f old : Fin 32}

theorem describe (files : Survivors m n) (rt : RuntimeTables w n) (nz : number n q f ≠ 0) :
    fileKind m (number n q f) = fileKind n (number n q f) ∧
    object m (number n q f) = object n (number n q f) := by
  obtain ⟨j,idx'⟩ := file_index rt nz
  have live := Kernel.Proofs.Direct.FsRun.active_refs rt.balanced (i := q) (fd := f) (j := j)
    (by rw [slot_read]; exact idx')
  obtain ⟨_,kind,obj⟩ := files j live
  obtain ⟨a,b⟩ := file_fields m j idx'
  obtain ⟨c,e⟩ := file_fields n j idx'
  exact ⟨a.symm.trans (kind.symm.trans c),b.symm.trans (obj.symm.trans e)⟩

theorem dup2Channels (h : RetainsExcept i d (t k).cpu.external (t l).cpu.external)
    (newSlot : ramReadU16 (t l).cpu.external (fdAddr lm i d) =
      ramReadU16 (t k).cpu.external (fdAddr lm i old))
    (newBit : marked (ramReadU32 (t k).cpu.external (fdAddr lm i old)) →
      marked (ramReadU32 (t l).cpu.external (fdAddr lm i d)))
    (rt : RuntimeTables w (t l).cpu.external) (ch : Channels t k owner)
    (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (prior : ∀ q, live lm (t l) q → live lm (t k) q) (roles : Kernel.Proofs.Direct.ProcessRun.Roles t l)
    (skip : ∀ q d, number (t l).cpu.external q d ≠ 0 →
      marked (ramReadU32 (t l).cpu.external (fdAddr lm q d)) → SkipsExec t k l q)
    (steps : ∀ a, k ≤ a → a < l →
      NoAllocationOn (UsedAt (t l).cpu.external) (t a).cpu.external (t (a+1)).cpu.external) :
    Channels t l owner := by
  apply channels_of_rights rt.balanced
  · intro q f
    have bound := rt.files.slots q f
    rw [slot_read] at bound
    exact bound
  intro q f alive
  dsimp only
  intro nz pipe
  obtain ⟨kind,obj⟩ := describe h.files rt nz
  by_cases e : (q,f) = (i,d)
  · rw [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have eq : number (t k).cpu.external q old = number (t l).cpu.external q f :=
      congrArg UInt16.toNat newSlot.symm
    have right := ch.right (prior q alive) eq nz kind obj pipe
    rcases right with ⟨boot,orig,unreplaced,bit,idx,src⟩ | ⟨later,own⟩
    · have keep := continuousOn boot.1 (active_used rt nz pipe) steps (active_used rt nz pipe)
      have bit' := newBit bit
      exact .inl ⟨Direct.FsRun.boot_after boot le keep,(roles.boot q alive orig.1).1,
        Direct.FsRun.exec_after unreplaced (skip q f nz bit'),bit',idx,src⟩
    exact .inr ⟨fun now => later (Direct.FsRun.boot_prior seen le now),own⟩
  obtain ⟨lo,word⟩ := h.slot q f e nz
  have eq : number (t k).cpu.external q f = number (t l).cpu.external q f :=
    congrArg UInt16.toNat lo.symm
  have right := ch.right (prior q alive) eq nz kind obj pipe
  rw [← word] at right
  rcases right with ⟨boot,orig,unreplaced,bit,idx,src⟩ | ⟨later,own⟩
  · have keep := continuousOn boot.1 (active_used rt nz pipe) steps (active_used rt nz pipe)
    exact .inl ⟨Direct.FsRun.boot_after boot le keep,(roles.boot q alive orig.1).1,
      Direct.FsRun.exec_after unreplaced (skip q f nz bit),bit,idx,src⟩
  exact .inr ⟨fun now => later (Direct.FsRun.boot_prior seen le now),own⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
