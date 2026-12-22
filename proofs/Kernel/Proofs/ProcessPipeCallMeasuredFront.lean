import Kernel.Proofs.ProcessPipeCallMeasure
import Kernel.Proofs.ProcessPipeCallTaken

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.PrepCopy hiding Copied
open Kernel.Proofs.Direct.ProcessRings
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {s : TraceStates} {j k d t n : Nat} {p : Rings.Pipe} {m : Ram}
  {i : Fin 16} {x : View} {o : StepObs}

theorem closedAfterRead (tick : Tick s k d p)
    (dec : Rings.count s (k+d+1) p < Rings.count s (k+d) p) :
    Closed s k p (d+1) := by
  intro u e active
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ active.1) with lt | rfl
  · exact (Nat.ne_of_lt dec) (active.2.2.2 d lt (Nat.lt_succ_self d)).cnt
  obtain ⟨_,_,adv⟩ := tick.notHead active.2.1
  exact (Nat.ne_of_lt dec) adv.cnt

theorem Measured.front (h : Measured (row p) n m (k+d) (s (k+d)) (s (k+d+1)) o)
    (tick : Tick s k d p) (inv : Inv s k (d+1) p) (live : Rings.live s k p (d+1))
    (changed : Rings.count s (k+d+1) p ≠ Rings.count s (k+d) p)
    (enough : n ≤ (Pipe.count m (row p)).toNat) (cap : n ≤ 4096) :
    Rings.count s (k+d) p = (Pipe.count m (row p)).toNat ∧
    Rings.front s k p d = (Pipe.head m (row p)).toNat % 4096 ∧
    Lower s (k+d) p n := by
  obtain same | ⟨cnt,hd,low⟩ := h s rfl rfl p rfl
  · exact (changed same).elim
  refine ⟨cnt,?_,low⟩
  have cnt' := low.cnt
  have closed := closedAfterRead tick (by omega)
  obtain ⟨_,lag⟩ | ⟨u,e,active,_⟩ := (inv live).2
  · have after := lag.eq live
    have delta : Rings.count s (k+d) p - Rings.count s (k+d+1) p = n := by omega
    rw [front_succ,← Nat.add_assoc,low.hd,hd,delta] at after
    have mask := congrArg BitVec.toNat (Pipe.mask (Pipe.head m (row p)) n)
    rw [BitVec.toNat_setWidth,bump,addr_nat (by omega)] at mask
    change (Pipe.newHead (row p) n m).toNat % 2^64 = _ at mask
    rw [Nat.mod_eq_of_lt (by have := (Pipe.newHead (row p) n m).isLt; omega)] at mask
    have eq : ((Pipe.head m (row p)).toNat + n) % 4096 =
        (Rings.front s k p d + n) % 4096 := mask.symm.trans after
    have bound : Rings.front s k p d < 4096 := front_lt s k p d
    omega
  exact (closed u e active).elim

theorem readAtMod (h : ReadBytes i (row p) x n (s t).cpu.external)
    (front : Rings.front s k p d = (Pipe.head x.ram (row p)).toNat % 4096)
    (ring : Frame (Window (Pipe.dataAddr (row p)).toNat 4096)
      x.ram (s (k+d)).cpu.external)
    (va : x.regs[2] = (s j).cpu.GPR[6])
    (tree : UserState.Tree x.ram i)
    (tables : Frame (c6iMetalLayout.slotTables i).contains x.ram (s t).cpu.external) :
    BytesAt (s t) i (s j).cpu.GPR[6].toNat (popped s k d p n) := by
  intro a ha
  simp only [popped,List.length_ofFn] at ha
  obtain ⟨q,map,data⟩ := h a ha
  rw [va] at map
  refine ⟨true,q,(addressKeep tree tables).mp map,?_⟩
  simp only [popped,List.getElem_ofFn,front,Rings.capacity,Nat.mod_add_mod,cellEq]
  have same := ring (Pipe.ring (row p) (Pipe.head x.ram (row p)) a) (by
    unfold Window
    rw [Pipe.ring_nat]
    omega)
  unfold ramReadByte
  rw [show PhysicalMemory.read (s (k+d)).cpu.external _ = _ from same]
  exact data

end Kernel.Proofs.Direct.ProcessPipeCall
