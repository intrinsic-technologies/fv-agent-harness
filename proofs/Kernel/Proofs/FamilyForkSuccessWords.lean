import Kernel.Proofs.FamilyForkSuccessChannels
import Kernel.Proofs.FsRecoveryForkRead
import Kernel.Proofs.FsRunHistory
import Kernel.Proofs.FsRunTables

namespace Kernel.Proofs.Direct.FsRecovery
open X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192

variable {m r : Ram} {p c : Fin 16} {d : Fin 32}

theorem inheritedWords (eq : entry r c d = inherited (entry m p d))
    (nz : (ramReadU16 r (fdAddr KernelLinkMap.pinned c d)).toNat ≠ 0) :
    ramReadU32 r (fdAddr KernelLinkMap.pinned c d) = ramReadU32 m (fdAddr KernelLinkMap.pinned p d) ∧
    ramReadU32 m (fdAddr KernelLinkMap.pinned p d) &&& 0x20000 = 0 := by
  unfold inherited at eq
  split at eq
  next unmarked =>
    obtain ⟨_,full⟩ := same_entry eq
    refine ⟨full,?_⟩
    have mask (v : BitVec 32) (h : v.extractLsb' 16 8 &&& 2 = 0) :
        v &&& 0x20000 = 0 := by bv_kernel
    apply UInt32.toBitVec_inj.mp
    rw [UInt32.toBitVec_and,← (descriptor_reads m p d).2]
    exact mask _ unmarked
  next =>
    rw [← entry_number,eq] at nz
    exact (nz rfl).elim

end Kernel.Proofs.Direct.FsRecovery

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : TraceStates} {k l : Nat} {owner : Owners} {w : InitialWorld} {i c : Fin 16}

theorem forkChannels2 (ch : Channels s k owner) (user : (s k).cpu.CPL = 3)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3) (le : k ≤ l)
    (used : ∀ t, k ≤ t → t < l → ∀ q : Fin 4,
      ramReadU32 (s (t+1)).cpu.external (pipeAddr lm q.val) =
        ramReadU32 (s t).cpu.external (pipeAddr lm q.val))
    (skip : ∀ t, k < t → t < l → (s t).cpu.RIP ≠ lm.execCloexecPc)
    (roles : ProcessRun.Roles s l) (rt : RuntimeTables w (s l).cpu.external)
    (parent : i ≠ 0) (child : c ≠ 0) (liveI : live lm (s k) i)
    (prior : ∀ q, q ≠ c → live lm (s l) q → live lm (s k) q)
    (others : ∀ q fd, q ≠ c → ramReadU32 (s l).cpu.external (fdAddr lm q fd) =
      ramReadU32 (s k).cpu.external (fdAddr lm q fd))
    (copied : ∀ fd, number (s l).cpu.external c fd ≠ 0 →
      ramReadU32 (s l).cpu.external (fdAddr lm c fd) =
        ramReadU32 (s k).cpu.external (fdAddr lm i fd) ∧
      ¬ marked (ramReadU32 (s k).cpu.external (fdAddr lm i fd)))
    (files : ∀ n, n ≠ 0 → n ≤ 128 → fileKind (s l).cpu.external n = fileKind (s k).cpu.external n ∧
      object (s l).cpu.external n = object (s k).cpu.external n) :
    Channels s l owner := by
  have skips : ∀ q, SkipsExec s k l q := fun q t lo hi cpl hit => by
    by_cases eq : t = k
    · subst eq
      rw [user] at cpl
      exact absurd cpl (by decide)
    · exact (skip t (by omega) hi hit).elim
  apply channels_of_rights rt.balanced
  · intro q f
    have bound := rt.files.slots q f
    rw [slot_read] at bound
    exact bound
  intro q f alive
  dsimp only
  intro nz pipe
  have bound : number (s l).cpu.external q f ≤ 128 := by
    have b0 := rt.files.slots q f
    rw [slot_read] at b0
    exact b0
  obtain ⟨kind,obj⟩ := files (number (s l).cpu.external q f) nz bound
  by_cases e : q = c
  · subst e
    obtain ⟨word,clean⟩ := copied f nz
    have eq : number (s k).cpu.external i f = number (s l).cpu.external q f := by
      unfold number
      rw [fd_low,fd_low,word]
    have right := ch.right liveI eq nz kind.symm obj.symm pipe
    exact right.fork user le parent child clean
  have word := others q f e
  have eq : number (s k).cpu.external q f = number (s l).cpu.external q f := by
    unfold number
    rw [fd_low,fd_low,word]
  have right := ch.right (prior q e alive) eq nz kind.symm obj.symm pipe
  rw [← word] at right
  rcases right with ⟨boot,orig,unreplaced,bit,idx,src⟩ | ⟨later,own⟩
  · exact .inl ⟨boot_after boot le (keepsFrom used boot),(roles.boot q alive orig.1).1,
      exec_after unreplaced (skips q),bit,idx,src⟩
  · exact .inr ⟨fun now => later (boot_prior seen le now),own⟩

end Kernel.Proofs.Direct.FsRun
