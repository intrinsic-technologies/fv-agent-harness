import Kernel.Proofs.ProcessPipeCallWriteSplit
import Kernel.Proofs.ProcessPipeCallWriteLoop
import Kernel.Proofs.FamilyWait4Code
import Kernel.Proofs.FamilyWait4RxCheckCode

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open DwordCompare.Write (Source SplitWrite WriteTrack RawPost count fits pipeCountEq)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {K L : Addr → Prop} {i : Fin 16} {s ret : Addr} {x : View}
  {P : View → Prop} {T U : WriteTrack} {J : Addr → UInt8 → Prop}

def WriteCases (full rest : Check) : Check := fun t a c o =>
  full t a c o ∨ (rest t a c o ∧ ∃ p, WriteRows p t a c o)

omit [Kernel.Proofs.NetworkConfig] in
private theorem assemble (src : Source w i s ret x) (split : SplitWrite T w x i s ret)
    (lift : ∀ {n y Q}, T n y Q → U n y Q)
    (stop : ∀ {y Q}, U 0 y Q → Q y)
    (bind : ∀ {n m y Q R}, U n y Q → (∀ z, Q z → U m z R) → U (n+m) y R)
    (loop : ∀ {p : Fin 16} {n : Nat} {y : View},
      0 < n → (Pipe.count y.ram p).toNat + n ≤ 4096 → y.pc = 0x202872 →
      y.regs[3] = bump n → y.regs[14] = Pipe.delta p →
      U (6+(7*n+3)) y (Pipe.WritePost p n y)) :
    ∃ n, 0 < n ∧ U n x (RawPost w x i s ret) := by
  rcases split with ⟨n,full⟩ | ⟨p,n,_,_,pos,room,_,pre,post⟩
  · cases n with
    | zero => exact (RawPost.not_entry src (stop (lift full))).elim
    | succ n => exact ⟨_,Nat.succ_pos _,lift full⟩
  refine ⟨n+((6+(7*count x.regs[1]+3))+4),by omega,bind (lift pre) ?_⟩
  intro y h
  have enough : (Pipe.count y.ram p).toNat + count x.regs[1] ≤ 4096 := by
    unfold fits at room
    rw [pipeCountEq] at room
    rw [(h.header src.area p).2]
    exact room
  exact bind (loop pos enough h.pc h.bx h.ptr) fun z q => lift (post y z h q)

private theorem basicWriteCode {kc : Check} {n : Nat} {Q : View → Prop}
    (h : TrapCodeX (fun _ => False) J w e sig kc n x Q) :
    TrapCode (fun _ => False) J w e sig kc n x Q := by
  induction h with
  | done q => exact .done q
  | step site pub skip _ kc ip g _ ih => exact .step site pub skip kc ip g ih

abbrev WriteBasic (C : Prop) (K L : Addr → Prop) (e : PlatformEnv) (sig : SignalSchedule) :=
  WriteCases (TameKcR C K e sig) (TameKcR C L e sig)

abbrev WriteSlots (w : InitialWorld) (C : Prop) (K L : Addr → Prop)
    (e : PlatformEnv) (sig : SignalSchedule) :=
  WriteCases (TameKcS C K (fun _ => False) (HighCopy.PoolLog w) w e sig)
    (TameKcS C L (fun _ => False) (HighCopy.PoolLog w) w e sig)

theorem assembleWriteP (src : Source w i s ret x) (avoid : ∀ p, WriteAvoid L p)
    (split : SplitWrite (HighCert.ATrackTP w C K (fun _ => False) (HighCopy.PoolLog w))
      w x i s ret) :
    ∃ n, 0 < n ∧ TrapCode (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WriteBasic C K L e sig) n x (RawPost w x i s ret) := by
  refine assemble (U := TrapCode (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WriteBasic C K L e sig)) src split (fun h => (ATrackTP.trapCodeR h).mono (fun step => .inl step))
    (by intro y Q h; cases h with | done q => exact q)
    (fun h next => h.bind next) ?_
  intro p n y pos room ip len reg
  have code := Pipe.writeRowsCode (w := w) (C := C) (D := fun _ => False)
    (J := HighCopy.PoolLog w) (e := e) (sig := sig) (avoid p) pos (by omega) ip len reg
  exact basicWriteCode ((WriteCode.asX code).mono fun step => .inr ⟨step.1.1,p,step.2.rows room⟩)

theorem assembleWriteX (src : Source w i s ret x) (avoid : ∀ p, WriteAvoid L p)
    (split : SplitWrite (HighCert.ATrackX w C K (fun _ => False) (HighCopy.PoolLog w))
      w x i s ret) :
    ∃ n, 0 < n ∧ TrapCodeX (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WriteBasic C K L e sig) n x (RawPost w x i s ret) := by
  refine assemble (U := TrapCodeX (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WriteBasic C K L e sig)) src split (fun h => (ATrackX.trapCodeX h).mono (fun step => .inl step))
    (by intro y Q h; cases h with | done q => exact q)
    (fun h next => h.bind next) ?_
  intro p n y pos room ip len reg
  have code := Pipe.writeRowsCode (w := w) (C := C) (D := fun _ => False)
    (J := HighCopy.PoolLog w) (e := e) (sig := sig) (avoid p) pos (by omega) ip len reg
  exact (WriteCode.asX code).mono fun step => .inr ⟨step.1.1,p,step.2.rows room⟩

theorem assembleWriteS (src : Source w i s ret x) (avoid : ∀ p, WriteAvoid L p)
    (split : SplitWrite (HighCert.ATrackS w C K (fun _ => False) (HighCopy.PoolLog w))
      w x i s ret) :
    ∃ n, 0 < n ∧ TrapCodeX (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WriteSlots w C K L e sig) n x (RawPost w x i s ret) := by
  refine assemble (U := TrapCodeX (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WriteSlots w C K L e sig)) src split (fun h => (ATrackS.trapCodeS h).mono (fun step => .inl step))
    (by intro y Q h; cases h with | done q => exact q)
    (fun h next => h.bind next) ?_
  intro p n y pos room ip len reg
  have code := Pipe.writeRowsCode (w := w) (C := C) (D := fun _ => False)
    (J := HighCopy.PoolLog w) (e := e) (sig := sig) (avoid p) pos (by omega) ip len reg
  exact (WriteCode.asX code).mono fun step => .inr ⟨step.1,p,step.2.rows room⟩

theorem assembleWriteU (src : Source w i s ret x) (avoid : ∀ p, WriteAvoid L p)
    (split : SplitWrite (HighCert.ATrackUS P w C K (fun _ => False) (HighCopy.PoolLog w))
      w x i s ret) :
    ∃ n, 0 < n ∧ TrapCodeU P (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WriteSlots w C K L e sig) n x (RawPost w x i s ret) := by
  refine assemble (U := TrapCodeU P (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WriteSlots w C K L e sig)) src split (fun h => (ATrackUS.trapCodeS h).mono (fun step => .inl step))
    (by intro y Q h; cases h with | done q => exact q)
    (fun h next => h.bind next) ?_
  intro p n y pos room ip len reg
  have code := Pipe.writeRowsCode (w := w) (C := C) (D := fun _ => False)
    (J := HighCopy.PoolLog w) (e := e) (sig := sig) (avoid p) pos (by omega) ip len reg
  exact (WriteCode.asU P code).mono fun step => .inr ⟨step.1,p,step.2.rows room⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
