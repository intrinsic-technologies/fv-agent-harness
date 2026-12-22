import Kernel.Proofs.ProcessPipeCallWriteRows
import Kernel.Proofs.ProcessPipeCallOnce

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable Kernel.Spec.Layout
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.PrepCopy hiding Copied
open Kernel.Proofs.Direct.SlotModel.SysTransition (WriteEffect)
open Kernel.Proofs.Direct.SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {k d j l n t : Nat} {p : Rings.Pipe} {i : Fin 16}
  {x y : View} {m : Ram} {sp ret ptr : Addr} {o : StepObs}

theorem measuredWrite (h : WriteEffect (row p) n m t (s t) (s (t+1)) o)
    (room : (Pipe.count m (row p)).toNat + n ≤ 4096)
    (change : Rings.count s (t+1) p ≠ Rings.count s t p) :
    ProcessRings.head s t p = (Pipe.head m (row p)).toNat ∧
    Rings.count s t p = (Pipe.count m (row p)).toNat ∧
    Rings.count s (t+1) p = (Pipe.count m (row p)).toNat + n ∧
    ∃ r, Pipe.WriteBytes (row p) m n r ∧
      Frame FsRun.Records (Pipe.writeRam (row p) n m r) (s (t+1)).cpu.external := by
  cases h with
  | still quiet => exact (change (quiet s rfl rfl p).1.cnt).elim
  | put _ _ lt written pre post =>
    exact (change (putOfStore (s := s) (t := t) written (by omega) pre post).cnt).elim
  | raise _ _ _ written pre post =>
    obtain ⟨hd,cnt⟩ := tailHeader (s := s) (t := t) written pre
    exact ⟨hd,cnt,writeCount post room,_,written,post⟩

private theorem bytesAtStore {r : Ram} (stage : Write.Staged x i sp ret ptr true y)
    (input : Write.Input i sp ret x)
    (written : Pipe.WriteBytes (row p) y.ram (Write.count x.regs[1]) r)
    (fr : Frame FsRun.Records (Pipe.writeRam (row p) (Write.count x.regs[1]) y.ram r) m) :
    Write.RingBytes x i (row p) m := by
  refine Write.RingBytes.transfer ?_ fr
  obtain ⟨hd,cnt⟩ := stage.header input.area (row p)
  intro a ha
  obtain ⟨q,map,read⟩ := stage.bytes a ha
  refine ⟨q,map,?_⟩
  change peek y.ram (Pipe.scratch a) = peek x.ram q at read
  rw [← hd,← cnt,written.copied a ha,read]
  have present := input.backing q (userByteAddress_in_slot map)
  cases eq : peek x.ram q with
  | none => rw [eq] at present; contradiction
  | some b => rfl

private theorem headAtRaise (tick : ProcessRings.Tick s k d p)
    (inv : ProcessRings.Inv s k d p) (live : Rings.live s k p d)
    (gt : Rings.count s (k+d) p < Rings.count s (k+d+1) p) :
    Rings.front s k p d = ProcessRings.head s (k+d) p := by
  cases tick with
  | quiet _ h => exact (Nat.ne_of_lt gt h.cnt.symm).elim
  | put _ _ h => exact (Nat.ne_of_lt gt h.cnt.symm).elim
  | advance _ _ h => exact (Nat.ne_of_lt gt h.cnt.symm).elim
  | lower _ _ h => have := h.cnt; omega
  | raise _ closed _ =>
    rcases (inv live).2 with ⟨_,lag⟩ | ⟨u,b,opening,_⟩
    · exact (lag.eq live).symm
    exact (closed u b opening).elim

theorem writeAtStore (stage : Write.Staged x i sp ret ptr true y)
    (input : Write.Input i sp ret x)
    (effect : WriteEffect (row p) (Write.count x.regs[1]) y.ram (k+d)
      (s (k+d)) (s (k+d+1)) o)
    (room : (Pipe.count y.ram (row p)).toNat + Write.count x.regs[1] ≤ 4096)
    (live : Rings.live s k p (d+1))
    (change : Rings.count s (k+d+1) p ≠ Rings.count s (k+d) p)
    (tick : ProcessRings.Tick s k d p) (inv : ProcessRings.Inv s k d p)
    (len : x.regs[1] = (s j).cpu.GPR[2]) (va : x.regs[2] = (s j).cpu.GPR[6])
    (tree : UserState.Tree (s j).cpu.external i)
    (back : UserRun.SlotBacked (s j).cpu.external i)
    (tables : Frame (c6iMetalLayout.slotTables i).contains (s j).cpu.external x.ram)
    (slot : Frame (c6iMetalLayout.slotRange i).contains (s j).cpu.external x.ram) :
    Commit s k (k+d) p true (pushed s k d p (Write.count x.regs[1])) ∧
      Copied s i j (k+d) p true (pushed s k d p (Write.count x.regs[1])) := by
  obtain ⟨hd,cnt,after,r,written,fr⟩ := measuredWrite effect room change
  obtain ⟨h0,c0⟩ := stage.header input.area (row p)
  have front := headAtRaise tick inv live.1 (by omega)
  refine ⟨pushCommit live (by omega) ?_,writeBytes (bytesAtStore stage input written fr)
    ?_ ?_ len va tree back tables slot⟩
  · rw [← Nat.add_assoc,after,cnt]
  · rw [front,hd,h0]
  rw [cnt,c0]

end Kernel.Proofs.Direct.ProcessPipeCall
