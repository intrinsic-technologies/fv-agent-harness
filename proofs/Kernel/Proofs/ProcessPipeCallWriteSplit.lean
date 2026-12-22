import Kernel.Proofs.NicAdminMacWritePos

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.Direct.FsRun.Create (delta)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep park_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

abbrev WriteTrack := Nat → View → (View → Prop) → Prop

def SplitWrite (T : WriteTrack) (w : InitialWorld) (x : View) (i : Fin 16) (s ret : Addr) : Prop :=
  (∃ n, T n x (RawPost w x i s ret)) ∨
  ∃ (p : Fin 16) (n : Nat), PipePath i (s+80) ret x p ∧
    readers x.ram p ≠ 0 ∧ 0 < count x.regs[1] ∧ fits x p ∧ result x i = 0 ∧
    T n x (Staged x i s ret (delta p.val) true) ∧
    ∀ y z, Staged x i s ret (delta p.val) true y →
      PrepCopy.Pipe.WritePost p (count x.regs[1]) y z → T 4 z (RawPost w x i s ret)

variable {w : InitialWorld} {C : Prop} {i p : Fin 16} {s ret : Addr} {x : View}

theorem splitLowP (_src : Source w i s ret x)
    (run : ∃ n, TameW w C n x (LowReturn x i s ret)) :
    SplitWrite (TameW w C) w x i s ret := by
  obtain ⟨n,proof⟩ := run
  have raw : TameW w C n x (RawPost w x i s ret) := proof.weaken fun _ q => .inl q
  exact .inl ⟨n,raw⟩

theorem PipePath.splitP (path : PipePath i (s+80) ret x p)
    (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x) :
    SplitWrite (TameW w C) w x i s ret := by
  by_cases no : readers x.ram p = 0
  · exact splitLowP src (lowStopP (.inr (.inl rfl))
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.noReaders path no))
  by_cases zero : x.regs[1] = 0
  · exact splitLowP src (lowStopP (.inr (.inr (.inl rfl)))
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.zero path no zero))
  by_cases room : fits x p
  · rcases stageP (C := C) hw Ci src.toInput
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.transfer path no zero room)
      with ⟨bad,m,run⟩ | ⟨ok,m,run⟩
    · exact splitLowP src ⟨m,run.weaken fun _ q => .fail bad q⟩
    refine .inr ⟨p,m,path,no,countPos zero,room,ok,run,?_⟩
    intro y z r q
    refine (HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.Staged.pipeReturn
        r src.toInput room q) park_kstack).weaken ?_
    exact fun _ out => .inl (.pipe p path no (countPos zero) room ok out)
  exact splitLowP src (lowStopP (.inr (.inr (.inr rfl)))
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.blocked path no zero room))

theorem sys_writeSplitP (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x)
    (calls : FileCallsTameP w C x i s ret) :
    SplitWrite (TameW w C) w x i s ret := by
  by_cases high : 32 ≤ x.regs[6].toNat
  · exact splitLowP src (lowStopP (.inl rfl)
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.aboveLimit src.call high))
  let d : Fin 32 := ⟨x.regs[6].toNat,by omega⟩
  have fd : x.regs[6] = bump d.val := by simp [bump,d]
  by_cases ok : 0 < slotNumber x.ram i d ∧ slotNumber x.ram i d ≤ 128
  · let k : Fin 128 := ⟨slotNumber x.ram i d - 1,by omega⟩
    have slot : slotNumber x.ram i d = k.val+1 := (Nat.sub_add_cancel ok.1).symm
    by_cases file : ofKind x.ram k.val = 1
    · rcases chooseFileP (C := C) hw Ci src.toInput src.tables fd slot file with low | ⟨r,reg,n,run⟩
      · exact splitLowP src low
      obtain ⟨m,v,call⟩ := calls r reg
      refine .inl ⟨n+(m+(checkCost v+4)),run.bind fun y e => (call y e).bind fun _ q =>
        (e.finishExitP src reg q).weaken fun _ q => .inr ⟨r,v,q⟩⟩
    by_cases pipe : ofKind x.ram k.val = 4
    · obtain ⟨p,obj,fit⟩ := activePipe src.tables.files src.tables.balanced src.tables.ends slot pipe
      have path : PipePath i (s+80) ret x p := ⟨src.call,⟨d,k,fd,slot,pipe,obj⟩,fit⟩
      exact path.splitP hw Ci src
    exact splitLowP src (lowStopP (.inl rfl)
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.wrongKind src.call fd slot file pipe))
  exact splitLowP src (lowStopP (.inl rfl)
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.invalidSlot src.call fd ok))

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
