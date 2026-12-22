import Kernel.Proofs.FsRunTransfer

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

structure SameChannels (m r : Ram) : Prop where
  fd : ∀ i f, ramReadU32 m (fdAddr lm i f) = ramReadU32 r (fdAddr lm i f)
  refs : ∀ j : Fin 128,
    ramReadU32 m (openFileAddr lm j.val) = ramReadU32 r (openFileAddr lm j.val)
  kind : ∀ j : Fin 128,
    ramReadU32 m (openFileAddr lm j.val+4) = ramReadU32 r (openFileAddr lm j.val+4)
  obj : ∀ j : Fin 128,
    ramReadU32 m (openFileAddr lm j.val+8) = ramReadU32 r (openFileAddr lm j.val+8)
  used : ∀ p : Fin 4,
    ramReadU32 m (pipeAddr lm p.val) = ramReadU32 r (pipeAddr lm p.val)

variable {s : TraceStates} {k : Nat} {owner : Owners} {i : Fin 16}
  {word : UInt32} {n kind p : Nat}

theorem PipeRight.frame (h : PipeRight s k owner i word n kind p)
    (user : (s k).cpu.CPL = 3)
    (used : p < 4 → ramReadU32 (s k).cpu.external (pipeAddr lm p) =
      ramReadU32 (s (k+1)).cpu.external (pipeAddr lm p))
    (identity : original lm s k i → original lm s (k+1) i) :
    PipeRight s (k+1) owner i word n kind p := by
  rcases h with ⟨boot,orig,old,bit,idx,src⟩ | ⟨other,own⟩
  · refine .inl ⟨boot_after boot (by omega) ?_,identity orig,exec_after old ?_,bit,idx,src⟩
    · intro t lo hi
      rw [show t = k+1 by omega,← used boot.1]
      obtain ⟨_,_,start,_,continuous⟩ := boot
      exact continuous k start (Nat.le_refl _)
    · intro t lo hi kernel
      rw [show t = k by omega,user] at kernel
      contradiction
  · exact .inr ⟨fun b => other (boot_before user (by omega) b),own⟩

theorem Channels.frame (h : Channels s k owner) (user : (s k).cpu.CPL = 3)
    (same : SameChannels (s k).cpu.external (s (k+1)).cpu.external)
    (prior : ∀ i, live lm (s (k+1)) i → live lm (s k) i)
    (identity : ∀ i, live lm (s (k+1)) i → original lm s k i → original lm s (k+1) i) :
    Channels s (k+1) owner := by
  intro i f alive
  have old := h i f (prior i alive)
  unfold Descriptor at old ⊢
  dsimp only at old ⊢
  have low : ramReadU16 (s k).cpu.external (fdAddr lm i f) =
      ramReadU16 (s (k+1)).cpu.external (fdAddr lm i f) := by
    rw [fd_low,fd_low,same.fd]
  rw [← low,← same.fd]
  intro nz
  obtain ⟨bound,refs,pipe⟩ := old nz
  let j : Fin 128 := ⟨(ramReadU16 (s k).cpu.external (fdAddr lm i f)).toNat-1,by omega⟩
  rw [← same.refs j,← same.kind j,← same.obj j]
  exact ⟨bound,refs,fun tag => (pipe tag).frame user (fun small => same.used ⟨_,small⟩)
    (identity i alive)⟩

end Kernel.Proofs.Direct.FsRun
