import Kernel.Proofs.FsRunFrame

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {s : TraceStates} {k l : Nat} {owner : Owners} {i : Fin 16}
  {word : UInt32} {n kind p : Nat}

theorem boot_prior (seen : ∃ u ≤ k, (s u).cpu.CPL = 3) (le : k ≤ l)
    (h : bootPipe lm s l p) : bootPipe lm s k p := by
  obtain ⟨u,prior,user⟩ := seen
  obtain ⟨small,start,_,first,continuous⟩ := h
  have start_le : start ≤ u := Nat.le_of_not_lt fun lt => first.2 u lt user
  exact ⟨small,start,Nat.le_trans start_le prior,first,fun t lo hi => continuous t lo (Nat.le_trans hi le)⟩

theorem PipeRight.retain (h : PipeRight s k owner i word n kind p)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3) (le : k ≤ l)
    (skip : SkipsExec s k l i)
    (keep : bootPipe lm s k p → KeepsPipe s k l p)
    (identity : original lm s k i → original lm s l i) :
    PipeRight s l owner i word n kind p := by
  rcases h with ⟨boot,orig,old,bit,idx,src⟩ | ⟨other,own⟩
  · exact .inl ⟨boot_after boot le (keep boot),identity orig,exec_after old skip,bit,idx,src⟩
  · exact .inr ⟨fun b => other (boot_prior seen le b),own⟩

theorem Channels.frame_span (h : Channels s k owner)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3) (le : k ≤ l)
    (skip : ∀ i, SkipsExec s k l i)
    (keep : ∀ p, bootPipe lm s k p → KeepsPipe s k l p)
    (same : SameChannels (s k).cpu.external (s l).cpu.external)
    (prior : ∀ i, live lm (s l) i → live lm (s k) i)
    (identity : ∀ i, live lm (s l) i → original lm s k i → original lm s l i) :
    Channels s l owner := by
  intro i f alive
  have old := h i f (prior i alive)
  unfold Descriptor at old ⊢
  dsimp only at old ⊢
  have low : ramReadU16 (s k).cpu.external (fdAddr lm i f) =
      ramReadU16 (s l).cpu.external (fdAddr lm i f) := by
    rw [fd_low,fd_low,same.fd]
  rw [← low,← same.fd]
  intro nz
  obtain ⟨bound,refs,pipe⟩ := old nz
  let j : Fin 128 := ⟨(ramReadU16 (s k).cpu.external (fdAddr lm i f)).toNat-1,by omega⟩
  rw [← same.refs j,← same.kind j,← same.obj j]
  exact ⟨bound,refs,fun tag => (pipe tag).retain seen le (skip i) (keep _) (identity i alive)⟩

theorem Channels.frame_after (h : Channels s k owner)
    (seen : ∃ u ≤ k, (s u).cpu.CPL = 3)
    (skip : (s k).cpu.CPL = 0 → (s k).cpu.RIP ≠ lm.execCloexecPc)
    (same : SameChannels (s k).cpu.external (s (k+1)).cpu.external)
    (prior : ∀ i, live lm (s (k+1)) i → live lm (s k) i)
    (identity : ∀ i, live lm (s (k+1)) i → original lm s k i → original lm s (k+1) i) :
    Channels s (k+1) owner := by
  refine h.frame_span seen (by omega) ?_ ?_ same prior identity
  · intro i t lo hi
    rw [show t = k by omega]
    exact fun kernel eq => False.elim (skip kernel eq)
  · intro p boot t lo hi
    rw [show t = k+1 by omega,← same.used ⟨p,boot.1⟩]
    obtain ⟨_,_,start,_,continuous⟩ := boot
    exact continuous k start (Nat.le_refl _)

end Kernel.Proofs.Direct.FsRun
