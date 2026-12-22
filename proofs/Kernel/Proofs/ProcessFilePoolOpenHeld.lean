import Kernel.Proofs.ProcessFilePoolPipeFrame
import Kernel.Proofs.ProcessFilePoolWalk
import Kernel.Proofs.ProcessOutOpenFollow

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open Kernel.Proofs.Checked.Execution
open SlotModel.FsRun.Pipe2.Pool (Used)
open ProcessFilePool (Headers)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000

variable {e : PlatformEnv} {sig : SignalSchedule} {k l t : Nat} {x y z : PlatformState}
  {fd : Nat} {o : Description} {u : Inode}

theorem transfer (fr : Frame (Used x.cpu.external) x.cpu.external y.cpu.external)
    (held : File x 1 fd o u) :
    File y 1 fd o u := by
  obtain ⟨⟨f,eq,idx,busy⟩,kind,obj⟩ := held
  have filled : memLoad x.cpu.external (Transport.fdAddr link 1 f) 16 ≠ 0 := by
    rw [(FsRecovery.descriptor_reads _ _ _).1]
    intro zero
    have z : ramReadU16 x.cpu.external (Transport.fdAddr link 1 f) = 0 :=
      UInt16.toBitVec_inj.mp zero
    rw [z] at idx
    change 0 = o.val + 1 at idx
    omega
  have cell : Inside (Used x.cpu.external) (Transport.fdAddr link 1 f) 2 := by
    unfold Inside
    rw [FsRecovery.descriptor_nat,show (1 : Fin 16).val = 1 from rfl]
    exact ⟨by omega,by omega,fun _ lo hi => .inl ⟨f,filled,lo,hi⟩⟩
  have same : ramReadU16 y.cpu.external (Transport.fdAddr link 1 f) =
      ramReadU16 x.cpu.external (Transport.fdAddr link 1 f) := by
    apply UInt16.toBitVec_inj.mp
    rw [← (FsRecovery.descriptor_reads _ _ _).1,← (FsRecovery.descriptor_reads _ _ _).1]
    exact fr.load cell
  have active : FsRun.Create.refs x.cpu.external o.val ≠ 0 := by
    have := FsRun.file_nat o.isLt
    unfold FsRun.Create.refs
    rw [PrepMap.load32 _ (a := Transport.openFileAddr FsRun.lm o.val) (by omega)]
    exact fun zero => busy (UInt32.toBitVec_inj.mp zero)
  have row : Inside (Used x.cpu.external) (Transport.openFileAddr link o.val) 12 := by
    unfold Inside
    rw [FsRun.file_nat o.isLt]
    exact ⟨by omega,by omega,fun _ lo hi => .inr ⟨o,active,lo,hi⟩⟩
  have r := LoaderSpan.word32 fr (Transport.openFileAddr link o.val) (fun j h => row.byte j (by omega))
  have k := LoaderSpan.word32 fr _ ((row.sub 4 4 (by decide)).byte)
  have p := LoaderSpan.word32 fr _ ((row.sub 8 4 (by decide)).byte)
  exact ⟨⟨f,eq,(congrArg UInt16.toNat same).trans idx,fun zero => busy (r.symm.trans zero)⟩,
    k.symm ▸ kind,(congrArg UInt32.toNat p).trans obj⟩

def Held (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (x : PlatformState)
    (l : Nat) (y : PlatformState) : Prop :=
  ∀ {fd o u}, File x 1 fd o u → Span e sig (fun _ _ d _ => File d 1 fd o u) k x l y

theorem Held.last (h : Held e sig k x l y) (f : File x 1 fd o u) : File y 1 fd o u :=
  (h f).fold (fun _ a => File a 1 fd o u) f fun _ _ _ _ _ _ hit => hit

theorem Held.trans (first : Held e sig k x l y) (last : Held e sig l y t z) :
    Held e sig k x t z :=
  by intro _ _ _ f; exact (first f).trans (last (first.last f))

theorem Held.used {P : Check} (path : Span e sig P k x l y)
    (each : ∀ {i a d r}, P i a d r → Frame (Used x.cpu.external) a.cpu.external d.cpu.external) :
    Held e sig k x l y := by
  intro f j v held
  have full := path.fold (fun i d =>
    Frame (Used x.cpu.external) x.cpu.external d.cpu.external ∧
      Span e sig (fun _ _ a _ => File a 1 f j v) k x i d)
    ⟨.refl _,.zero _ _⟩ (by
      intro i a d r prev edge hit
      have fr := prev.1.trans (each hit)
      exact ⟨fr,prev.2.snoc edge (transfer (y := d) fr held)⟩)
  exact full.2

theorem Held.headers {P : Check} (path : Span e sig P k x l y)
    (each : ∀ {i a d r}, P i a d r → Frame Headers a.cpu.external d.cpu.external) :
    Held e sig k x l y :=
  Held.used path fun hit => (each hit).mono fun _ h => h.headers

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
