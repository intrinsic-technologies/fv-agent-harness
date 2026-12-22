import Kernel.Proofs.ProcessPipeCallStore
import Kernel.Proofs.ProcessRingsEdge

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessRings (Quiet Cells)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {s : TraceStates} {t n i : Nat} {p : Fin 16} {q : ProcessView.Rings.Pipe}
  {m r : Ram} {a : Addr}

def AwayFromWrite (a : Addr) (n : Nat) (b : Addr) : Prop :=
  FsRun.Records b ∧ ¬ Window a.toNat n b

theorem singleStore {bits : Nat} {v : BitVec bits}
    (pre : Frame FsRun.Records m (s t).cpu.external)
    (post : Frame FsRun.Records (memStore m a v) (s (t+1)).cpu.external)
    (bound : a.toNat + bits/8 ≤ 2^64) :
    Frame (AwayFromWrite a (bits/8)) (s t).cpu.external (s (t+1)).cpu.external :=
  Frame.trans (Frame.afterWrite m a v (P := AwayFromWrite a (bits/8))
    (fun f hf => (pre f hf.1).symm) bound (fun _ hf lo hi => hf.2 ⟨lo,hi⟩))
    (post.mono fun _ hp => hp.1)

theorem headOutside (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (miss : a.toNat + n ≤ (Pipe.headAddr (row q)).toNat ∨
      (Pipe.headAddr (row q)).toNat + 4 ≤ a.toNat) :
    ProcessRings.head s (t+1) q = ProcessRings.head s t q := by
  have := Pipe.head_nat (row q)
  unfold ProcessRings.head
  rw [headEq,headEq]
  apply congrArg BitVec.toNat
  refine fr.load (a := Pipe.headAddr (row q)) (n := 32) ⟨by omega,by omega,?_⟩
  intro b lo hi
  unfold AwayFromWrite FsRun.Records Window
  omega

theorem countOutside (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (miss : a.toNat + n ≤ (Pipe.countAddr (row q)).toNat ∨
      (Pipe.countAddr (row q)).toNat + 4 ≤ a.toNat) :
    ProcessView.Rings.count s (t+1) q = ProcessView.Rings.count s t q := by
  have := Pipe.count_nat (row q)
  rw [countEq,countEq]
  apply congrArg BitVec.toNat
  refine fr.load (a := Pipe.countAddr (row q)) (n := 32) ⟨by omega,by omega,?_⟩
  intro b lo hi
  unfold AwayFromWrite FsRun.Records Window
  omega

theorem cellOutside (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (hi : i < ProcessView.Rings.capacity)
    (miss : a.toNat + n ≤ (Pipe.dataAddr (row q)).toNat + i ∨
      (Pipe.dataAddr (row q)).toNat + i < a.toNat) :
    ProcessView.Rings.cell s (t+1) q i = ProcessView.Rings.cell s t q i := by
  have eq : ((0 : BitVec 32).toNat + i) % 4096 = i := by
    change (0+i)%4096 = i
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
  rw [← eq,cellEq,cellEq]
  apply ProcessRings.readByte_frame fr
  have := Pipe.data_nat (row q)
  change i < 4096 at hi
  unfold AwayFromWrite FsRun.Records Window
  rw [Pipe.ring_nat,eq]
  omega

theorem writeOther (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (lo : (Pipe.countAddr p).toNat ≤ a.toNat)
    (hi : a.toNat + n ≤ (Pipe.dataAddr p).toNat + 4096)
    (ne : row q ≠ p) : Quiet s t q := by
  have diff : (row q).val ≠ p.val := fun bad => ne (Fin.ext bad)
  have := Pipe.count_nat p
  have := Pipe.data_nat p
  have := Pipe.head_nat (row q)
  have := Pipe.count_nat (row q)
  have := Pipe.data_nat (row q)
  refine ⟨countOutside fr (by omega),headOutside fr (by omega),?_⟩
  intro j hj
  change j < 4096 at hj
  exact cellOutside fr hj (by omega)

theorem loopHeader (written : Pipe.WriteBytes p m i r) :
    Pipe.head r p = Pipe.head m p ∧ Pipe.count r p = Pipe.count m p := by
  have data := Pipe.data_nat p
  have hd := Pipe.head_nat p
  have cnt := Pipe.count_nat p
  constructor
  · refine (Pipe.Transfer.frame written).load (a := Pipe.headAddr p) (n := 32)
      ⟨by omega,by omega,?_⟩
    rintro _ _ lt _ _ rfl
    rw [Pipe.ring_nat] at lt
    omega
  refine (Pipe.Transfer.frame written).load (a := Pipe.countAddr p) (n := 32)
    ⟨by omega,by omega,?_⟩
  rintro _ _ lt _ _ rfl
  rw [Pipe.ring_nat] at lt
  omega

end Kernel.Proofs.Direct.ProcessPipeCall
