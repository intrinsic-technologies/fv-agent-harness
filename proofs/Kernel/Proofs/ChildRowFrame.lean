import Kernel.Proofs.ChildRowBody
import Kernel.Proofs.ChildRowStep
import Kernel.Proofs.ProcessPipeCallWriteFrame

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (AwayFromWrite headKeep countKeep)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (read_dword)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {p q : Fin 16} {a : Addr} {t n i : Nat}

theorem countEq (s : TraceStates) (p : Fin 16) (t : Nat) :
    word s p t 16 = (Pipe.count (s t).cpu.external p).toNat :=
  (read_dword _ (Pipe.countAddr p) (by rw [Pipe.count_nat]; omega)).symm

theorem headEq (s : TraceStates) (p : Fin 16) (t : Nat) :
    word s p t 12 = (Pipe.head (s t).cpu.external p).toNat :=
  (read_dword _ (Pipe.headAddr p) (by rw [Pipe.head_nat]; omega)).symm

theorem cellEq (s : TraceStates) (p : Fin 16) (t : Nat) (start : BitVec 32) (i : Nat) :
    cell s p t ((start.toNat+i)%4096) =
      ramReadByte (s t).cpu.external (Pipe.ring p start i) := by
  rw [cell,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem quietOfFrame
    (fr : Frame (Body p) (s t).cpu.external (s (t+1)).cpu.external) : Quiet s p t := by
  have cnt := Pipe.count_nat p
  have hd := Pipe.head_nat p
  have data := Pipe.data_nat p
  constructor
  · rw [countEq,countEq]
    apply congrArg BitVec.toNat
    refine fr.load (a := Pipe.countAddr p) (n := 32) ⟨by omega,by omega,?_⟩
    intro a lo hi
    unfold Body Window
    omega
  · rw [headEq,headEq]
    apply congrArg BitVec.toNat
    refine fr.load (a := Pipe.headAddr p) (n := 32) ⟨by omega,by omega,?_⟩
    intro a lo hi
    unfold Body Window
    omega
  intro i hi
  have eq : ((0 : BitVec 32).toNat+i)%4096 = i := by
    change (0+i)%4096 = i
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
  rw [← eq,cellEq,cellEq]
  apply ProcessRings.readByte_frame fr
  unfold Body Window
  rw [Pipe.ring_nat]
  omega

theorem recordsQuiet
    (fr : Frame FsRun.Records (s t).cpu.external (s (t+1)).cpu.external) : Quiet s p t := by
  apply quietOfFrame
  refine fr.mono ?_
  intro a ha
  unfold Body Window at ha
  unfold FsRun.Records
  have := p.isLt
  omega

theorem headOutside (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (miss : a.toNat + n ≤ (Pipe.headAddr q).toNat ∨
      (Pipe.headAddr q).toNat + 4 ≤ a.toNat) :
    word s q (t+1) 12 = word s q t 12 := by
  have := Pipe.head_nat q
  rw [headEq,headEq]
  apply congrArg BitVec.toNat
  refine fr.load (a := Pipe.headAddr q) (n := 32) ⟨by omega,by omega,?_⟩
  intro b lo hi
  unfold AwayFromWrite FsRun.Records Window
  omega

theorem countOutside (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (miss : a.toNat + n ≤ (Pipe.countAddr q).toNat ∨
      (Pipe.countAddr q).toNat + 4 ≤ a.toNat) :
    word s q (t+1) 16 = word s q t 16 := by
  have := Pipe.count_nat q
  rw [countEq,countEq]
  apply congrArg BitVec.toNat
  refine fr.load (a := Pipe.countAddr q) (n := 32) ⟨by omega,by omega,?_⟩
  intro b lo hi
  unfold AwayFromWrite FsRun.Records Window
  omega

theorem cellOutside (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (hi : i < 4096)
    (miss : a.toNat + n ≤ (Pipe.dataAddr q).toNat + i ∨
      (Pipe.dataAddr q).toNat + i < a.toNat) :
    cell s q (t+1) i = cell s q t i := by
  have eq : ((0 : BitVec 32).toNat + i) % 4096 = i := by
    change (0+i)%4096 = i
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
  rw [← eq,cellEq,cellEq]
  apply ProcessRings.readByte_frame fr
  have := Pipe.data_nat q
  unfold AwayFromWrite FsRun.Records Window
  rw [Pipe.ring_nat,eq]
  omega

theorem other (fr : Frame (AwayFromWrite a n) (s t).cpu.external (s (t+1)).cpu.external)
    (lo : (Pipe.headAddr p).toNat ≤ a.toNat)
    (hi : a.toNat + n ≤ (Pipe.dataAddr p).toNat + 4096)
    (ne : q ≠ p) : Quiet s q t := by
  have diff : q.val ≠ p.val := fun bad => ne (Fin.ext bad)
  have := Pipe.head_nat p
  have := Pipe.data_nat p
  have := Pipe.head_nat q
  have := Pipe.count_nat q
  have := Pipe.data_nat q
  refine ⟨countOutside fr (by omega),headOutside fr (by omega),?_⟩
  intro j hj
  exact cellOutside fr hj (by omega)

end Kernel.Proofs.Direct.ChildRow
