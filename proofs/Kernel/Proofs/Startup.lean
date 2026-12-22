import Kernel.Proofs.BootFrames
import Kernel.Proofs.Initial
import Kernel.Proofs.Words

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Elf Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def InitialArg (p : Addr) :=
  (0x801000 ≤ p.toNat ∧ p.toNat < 0x801028) ∨ (0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000)

structure Startup (e : PlatformEnv) (m : Ram) : Prop where
  seed : ∀ i < 32, peek m (0x801000#64 + BitVec.ofNat 64 i) = some (baByte e.bootSeed i)
  epoch : WordAt m 0x801020#64 e.bootEpochSec.toBitVec
  stack : ∀ p : Addr, 0x1220000 ≤ p.toNat → p.toNat < 0x123fff8 → peek m p = some 0
  ret : WordAt m 0x123fff8#64 Kernel.Spec.PinnedKernel.pinnedKernel.bootHaltRip

variable {m r : Ram} {e : PlatformEnv} {w : InitialWorld} {b : PlatformState}

theorem Startup.frame (hf : Frame InitialArg m r) (h : Startup e m) : Startup e r := by
  have inc (a i : Nat) (h : a+i < 2^64) :
      (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = a+i := by
    rw [← BitVec.ofNat_add, addr_nat h]
  refine ⟨?_,h.epoch.frame hf ?_,?_,h.ret.frame hf ?_⟩
  · exact fun i hi => (hf _ (.inl (by rw [inc 0x801000 i (by omega)]; omega))).trans (h.seed i hi)
  · intro i hi
    exact .inl (by rw [inc 0x801020 i (by omega)]; omega)
  · exact fun p lo hi => (hf p (.inr (by omega))).trans (h.stack p lo hi)
  · intro i hi
    exact .inr (by rw [inc 0x123fff8 i (by omega)]; omega)

theorem Startup.create (e : PlatformEnv) (m : Ram) :
    let r := ramWriteU64 (ramWriteZeros m 0x1220000#64 0x20000) 0x123fff8#64 Kernel.Spec.PinnedKernel.pinnedKernel.bootHaltRip
    let r := zeroPhysRange ⟨0x20d210#64,0x1200000-0x20d210⟩ r
    let r := put r 0x801000 32 (fun i => baByte e.bootSeed i)
    Startup e (ramWriteU64 r 0x801020#64 e.bootEpochSec.toBitVec) := by
  let z := ramWriteZeros m 0x1220000#64 0x20000
  let x := ramWriteU64 z 0x123fff8#64 Kernel.Spec.PinnedKernel.pinnedKernel.bootHaltRip
  let y := zeroPhysRange ⟨0x20d210#64,0x1200000-0x20d210⟩ x
  let u := put y 0x801000 32 (fun i => baByte e.bootSeed i)
  let v := ramWriteU64 u 0x801020#64 e.bootEpochSec.toBitVec
  have he : Frame (Outside 0x801020 0x801028) u v :=
    Frame.u64 _ _ (outside_apart (by decide) (by decide) (by decide))
  have hs : Frame (fun p => 0x1220000 ≤ p.toNat) x v := by
    refine Frame.trans (m' := y) (Frame.zero_range _ _ ?_) ?_
    · refine ⟨by decide,?_⟩
      exact fun _ hp => .inr (Nat.le_trans (by decide) hp)
    refine Frame.trans (m' := u) (Frame.block _ _ _ _ (by decide) ?_) ?_
    · exact fun p hp => .inr (by omega)
    exact he.mono (fun p hp => .inr (by omega))
  refine ⟨?_,written_word _ _ _,?_,(written_word _ _ _).frame hs ?_⟩
  · intro i hi
    have heq := addr_sum 0x801000#64 i (by simp only [BitVec.reduceToNat]; omega)
    simp only [BitVec.reduceToNat] at heq
    exact (he _ (.inl (by omega))).trans (by
      unfold u
      rw [peek_put _ _ _ _ _ (by decide),ite_eq_left (by omega),heq,Nat.add_sub_cancel_left])
  · intro p hp hp'
    have hz : Frame (Outside 0x123fff8 0x1240000) z x :=
      Frame.u64 _ _ (outside_apart (by decide) (by decide) (by decide))
    exact (hs p hp).trans ((hz p (.inl hp')).trans (by
      unfold z
      rw [writeZeros_eq,peek_put _ _ _ _ _ (by decide)]
      exact ite_eq_left (by change 0x1220000 ≤ p.toNat ∧ p.toNat < 0x1240000; omega)))
  · intro i hi
    have h := addr_sum 0x123fff8#64 i (by simp only [BitVec.reduceToNat]; omega)
    simp only [BitVec.reduceToNat] at h
    omega

theorem arg_apart {a : Addr} {n : Nat}
    (h : a.toNat+n ≤ 0x801000 ∨ (0x801028 ≤ a.toNat ∧ a.toNat+n ≤ 0x1220000)) :
    Apart InitialArg a n := by
  refine ⟨by omega,?_⟩
  intro p hp
  unfold InitialArg at hp
  omega

theorem module_args (hw : valid w) (k : Nat) (m : Ram) :
    Frame InitialArg m (installBootModules w 0x802000#64 k m).1 := by
  have hc := hw.1.controllerElfValid.2.1
  have data : Apart InitialArg 0xd00000#64 w.elfController.size :=
    arg_apart (.inr ⟨by decide,show 0xd00000+w.elfController.size ≤ 0x1220000 by omega⟩)
  unfold installBootModules
  dsimp only
  apply Frame.addZeros
  · exact arg_apart (by decide)
  apply Frame.add32
  · exact arg_apart (by decide)
  apply Frame.add32
  · exact arg_apart (by decide)
  apply Frame.addBytes data
  apply Frame.add32
  · exact arg_apart (by decide)
  exact Frame.zeros _ (arg_apart (by decide))

theorem init_args [NetworkConfig] (hw : valid w) (e : PlatformEnv) (k : Nat) (m : Ram) :
    Startup e (installBootTablesAndModules pin w e k m).1 := by
  have hs := hw.1.serviceElfValid.2.1
  have ht := hw.1.toolsElfValid.2.1
  have s : Apart InitialArg 0x900000#64 w.elfService.size :=
    arg_apart (.inr ⟨by decide,show 0x900000+w.elfService.size ≤ 0x1220000 by omega⟩)
  have t : Apart InitialArg 0xb00000#64 w.elfTools.size :=
    arg_apart (.inr ⟨by decide,show 0xb00000+w.elfTools.size ≤ 0x1220000 by omega⟩)
  change Startup e (installBootTablesAndModules Kernel.Spec.PinnedKernel.pinnedKernel w e k m).1
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  iterate 6
    refine Startup.frame (Frame.u32 _ _ (arg_apart (by decide))) ?_
  refine Startup.frame (module_args hw k _) ?_
  iterate 4
    refine Startup.frame (Frame.u32 _ _ (arg_apart (by decide))) ?_
  refine Startup.frame (Frame.bytes _ _ t) (Startup.frame (Frame.bytes _ _ s) ?_)
  exact Startup.create e _

theorem boot_args [NetworkConfig] (hb : Booted pin w e b) : Startup e b.cpu.external := by
  obtain ⟨_,_,_,hr⟩ := (entry hb).memory
  rw [hr,installed,hb.1.1.layoutIsC6iMetal]
  exact Startup.frame ((payload_frame hb.1 _).mono (by intro p hp; unfold InitialArg at hp; omega))
    (Startup.frame ((paging_frame _).mono (by
      intro p hp
      unfold InitialArg at hp
      unfold OutPT Outside
      omega)) (init_args hb.1 e _ _))

end Kernel.Proofs.Direct
