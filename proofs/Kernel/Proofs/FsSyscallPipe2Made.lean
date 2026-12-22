import Kernel.Proofs.FsSyscallPipe2Runtime

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (openFile pipeHeader procAddr slotAddr)
open Kernel.Proofs.Direct.FsRun (TableBytes Records)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

structure Made (i : Fin 16) (s r : Ram) : Prop where
  out : ∃ (q : Fin 16) (f0 f1 : Fin 32) (j1 j2 : Fin 128),
    Installed s r i f0 f1 j1 j2 ∧ InstalledEnds s r q j1 j2 ∧
    (∀ k d, ¬ (k = i ∧ (d = f0 ∨ d = f1)) →
      memLoad r (fdAddr lm k d) 32 = memLoad s (fdAddr lm k d) 32) ∧
    j1 ≠ j2 ∧ f0 ≠ f1 ∧ memLoad s (pipeAddr lm q.val) 32 = 0 ∧
    (openFile s j1).refs = 0 ∧ (openFile s j2).refs = 0 ∧
    memLoad s (fdAddr lm i f0) 16 = 0#16 ∧ memLoad s (fdAddr lm i f1) 16 = 0#16

theorem below_fd4 (k : Fin 16) (d : Fin 32) : Inside Below (fdAddr lm k d) 4 := by
  have e := fd_nat' k d
  have hk := k.isLt
  have hd := d.isLt
  unfold Inside Below
  rw [e]
  exact ⟨by omega,by omega,fun _ _ u => by omega⟩

variable {a : Ram} {i : Fin 16} {f0 f1 : Nat}

theorem installed_word (A0 A1 : BitVec 16) (F0 F1 : BitVec 8) (hf0 : f0 < 32) (hf1 : f1 < 32)
    (k : Fin 16) (d : Fin 32) (ne : ¬ (k = i ∧ (d.val = f0 ∨ d.val = f1))) :
    memLoad (installed a i f0 f1 A0 A1 F0 F1) (fdAddr lm k d) 32 = memLoad a (fdAddr lm k d) 32 := by
  have s0 := Fcntl.slot_nat i (fd_small hf0)
  have s1 := Fcntl.slot_nat i (fd_small hf1)
  have g0 := Fcntl.flag_nat i (fd_small hf0)
  have g1 := Fcntl.flag_nat i (fd_small hf1)
  rw [ofNat64 hf0] at s0
  rw [ofNat64 hf1] at s1
  have c := fd_nat' k d
  have hi := i.isLt
  have hk := k.isLt
  have hd := d.isLt
  have n : k.val ≠ i.val ∨ (d.val ≠ f0 ∧ d.val ≠ f1) := by
    by_cases ek : k = i
    · exact .inr ⟨fun h => ne ⟨ek,.inl h⟩,fun h => ne ⟨ek,.inr h⟩⟩
    · exact .inl fun h => ek (Fin.ext h)
  unfold installed
  rw [read_past _ _ _ _ _ (by unfold Separate; omega),read_past _ _ _ _ _ (by unfold Separate; omega),
    read_past _ _ _ _ _ (by unfold Separate; omega),read_past _ _ _ _ _ (by unfold Separate; omega)]

section
variable {s m0 r0 r : Ram} {q : Fin 16} {f0 f1 : Fin 32} {j1 j2 : Fin 128}
  {A0 A1 : BitVec 16} {F0 F1 : BitVec 8} {V0 V1 : BitVec 32}

theorem final_word (pre : Frame TableBytes s m0)
    (eq : r0 = memStore (memStore (installed (allocRam m0 q.val j1.val j2.val) i f0.val f1.val
      A0 A1 F0 F1) 0x123fed8 V0) 0x123fedc V1)
    (post : Frame TableBytes r0 r) (k : Fin 16) (d : Fin 32) (ne : ¬ (k = i ∧ (d = f0 ∨ d = f1))) :
    memLoad r (fdAddr lm k d) 32 = memLoad s (fdAddr lm k d) 32 := by
  have c := fd_nat' k d
  have hk := k.isLt
  have hd := d.isLt
  have st0 : (0x123fed8 : Addr).toNat = 0x123fed8 := rfl
  have st1 : (0x123fedc : Addr).toNat = 0x123fedc := rfl
  rw [post.load (n := 32) (TableBytes.fd k d),eq,read_past _ _ _ _ _ (by unfold Separate; omega),
    read_past _ _ _ _ _ (by unfold Separate; omega),
    installed_word A0 A1 F0 F1 f0.isLt f1.isLt k d
      (fun h => ne ⟨h.1,h.2.imp (fun e => Fin.ext e) (fun e => Fin.ext e)⟩),
    (alloc_below q.isLt j1.isLt j2.isLt).load (n := 32) (below_fd4 k d),
    pre.load (n := 32) (TableBytes.fd k d)]

theorem made_of (pre : Frame TableBytes s m0)
    (eq : r0 = memStore (memStore (installed (allocRam m0 q.val j1.val j2.val) i f0.val f1.val
      A0 A1 F0 F1) 0x123fed8 V0) 0x123fedc V1)
    (post : Frame TableBytes r0 r) (a0 : A0.toNat = j1.val+1) (a1 : A1.toNat = j2.val+1)
    (ne : j1 ≠ j2) (fne : f0 ≠ f1)
    (zero1 : memLoad s (openFileAddr lm j1.val) 32 = 0#32)
    (zero2 : memLoad s (openFileAddr lm j2.val) 32 = 0#32)
    (free : memLoad s (pipeAddr lm q.val) 32 = 0)
    (free0 : memLoad s (fdAddr lm i f0) 16 = 0#16) (free1 : memLoad s (fdAddr lm i f1) 16 = 0#16) :
    Made i s r :=
  ⟨q,f0,f1,j1,j2,final_installed pre eq post a0 a1 ne fne,final_ends pre eq post ne,
    final_word pre eq post,ne,fne,free,start_refs zero1,start_refs zero2,free0,free1⟩
end

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
