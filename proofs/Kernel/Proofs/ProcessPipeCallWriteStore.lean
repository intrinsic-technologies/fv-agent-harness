import Kernel.Proofs.ProcessPipeCallWriteFrame

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessRings (Put Raise)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {s : TraceStates} {t i n : Nat} {p : ProcessView.Rings.Pipe}
  {m r : Ram} {v : BitVec 8}

abbrev tailAt (m : Ram) (p : Fin 16) (i : Nat) :=
  Pipe.ring p (Pipe.head m p + Pipe.count m p) i

theorem tailHeader (written : Pipe.WriteBytes (row p) m i r)
    (pre : Frame FsRun.Records r (s t).cpu.external) :
    ProcessRings.head s t p = (Pipe.head m (row p)).toNat ∧
    ProcessView.Rings.count s t p = (Pipe.count m (row p)).toNat := by
  obtain ⟨hd,cnt⟩ := loopHeader written
  unfold ProcessRings.head
  rw [headEq,countEq,headKeep pre,countKeep pre,hd,cnt]
  exact ⟨rfl,rfl⟩

theorem putOfStore (written : Pipe.WriteBytes (row p) m i r)
    (room : (Pipe.count m (row p)).toNat + i < 4096)
    (pre : Frame FsRun.Records r (s t).cpu.external)
    (post : Frame FsRun.Records (memStore r (tailAt m (row p) i) v)
      (s (t+1)).cpu.external) : Put s t p := by
  have addr := Pipe.ring_nat (row p) (Pipe.head m (row p) + Pipe.count m (row p)) i
  have data := Pipe.data_nat (row p)
  have cnt := Pipe.count_nat (row p)
  have hd := Pipe.head_nat (row p)
  unfold tailAt at post
  have fr := singleStore pre post (by omega)
  obtain ⟨oldHead,oldCount⟩ := tailHeader written pre
  refine ⟨countOutside fr (by omega),headOutside fr (by omega),i,?_,?_⟩
  · rw [oldCount]
    exact room
  intro j hj away
  rw [oldHead,oldCount] at away
  unfold ProcessView.Rings.capacity at away
  apply cellOutside fr hj
  rw [addr,BitVec.toNat_add]
  omega

theorem writeCount (post : Frame FsRun.Records (Pipe.writeRam (row p) n m r)
      (s (t+1)).cpu.external) (room : (Pipe.count m (row p)).toNat + n ≤ 4096) :
    ProcessView.Rings.count s (t+1) p = (Pipe.count m (row p)).toNat + n := by
  have stored : Pipe.count (Pipe.writeRam (row p) n m r) (row p) =
      Pipe.count m (row p) + BitVec.ofNat 32 n :=
    read_back _ _ _ (by decide) (by decide)
  rw [countEq,countKeep post,stored,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem raiseOfStore (written : Pipe.WriteBytes (row p) m n r)
    (room : (Pipe.count m (row p)).toNat + n ≤ 4096)
    (pre : Frame FsRun.Records r (s t).cpu.external)
    (post : Frame FsRun.Records (Pipe.writeRam (row p) n m r)
      (s (t+1)).cpu.external) : Raise s t p := by
  have cnt := Pipe.count_nat (row p)
  have hd := Pipe.head_nat (row p)
  have data := Pipe.data_nat (row p)
  have after := writeCount post room
  have before := (tailHeader written pre).2
  unfold Pipe.writeRam at post
  have fr := singleStore pre post (by omega)
  refine ⟨headOutside fr (by omega),?_,by omega,?_⟩
  · intro j hj
    exact cellOutside fr hj (by omega)
  rw [after]
  exact room

end Kernel.Proofs.Direct.ProcessPipeCall
