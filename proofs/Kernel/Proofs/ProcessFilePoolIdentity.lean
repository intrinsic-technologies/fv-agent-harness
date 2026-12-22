import Kernel.Proofs.ProcessFilePoolRelease
import Kernel.Proofs.LoaderSpanRelocate

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxHeartbeats 450000

def IdentityByte (p : Addr) : Prop :=
  (∃ i : Nat, i < 256 ∧ Window (inodeAddr i).toNat 8 p) ∨
  (∃ o : Fin 128, Window (0x211d60 + 24 * o.val) 12 p) ∨
  Window (0x20d210 + 912 + 776) 128 p

namespace IdentityByte
variable {m n : Ram} {x y : PlatformState} {o : Description} {u : Inode} {fd : Nat}

theorem bounds {p : Addr} (hp : IdentityByte p) :
    (0x222ae0 ≤ p.toNat ∧ p.toNat < 0x4292e0) ∨
    (0x20d210 ≤ p.toNat ∧ p.toNat < 0x212960) := by
  rcases hp with ⟨i,hi,h⟩ | ⟨o,h⟩ | h
  · have := inodeAddr_bounds hi
    unfold Window at h
    exact .inl ⟨by omega,by omega⟩
  · have := o.isLt
    unfold Window at h
    exact .inr ⟨by omega,by omega⟩
  unfold Window at h
  exact .inr ⟨by omega,by omega⟩

theorem ofFileKeep {p : Addr} (hp : IdentityByte p) : ProcessFiles.FileKeep p := by
  rcases hp with ⟨i,hi,h⟩ | rest
  · have := inodeAddr_bounds hi
    unfold Window at h
    exact .inl ⟨by omega,by omega⟩
  exact .inr rest

theorem cell (f : Fin 32) : Inside IdentityByte (Transport.fdAddr link 1 f) 2 := by
  unfold Inside
  rw [FsRecovery.descriptor_nat,show (1 : Fin 16).val = 1 from rfl]
  refine ⟨by omega,by omega,?_⟩
  intro p lo hi
  exact .inr (.inr ⟨by omega,by omega⟩)

theorem description (o : Description) :
    Inside IdentityByte (Transport.openFileAddr link o.val) 12 := by
  unfold Inside
  rw [FsRun.file_nat o.isLt]
  exact ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨o,lo,hi⟩)⟩

theorem index (fr : Frame IdentityByte m n) (f : Fin 32) :
    ramReadU16 n (Transport.fdAddr link 1 f) = ramReadU16 m (Transport.fdAddr link 1 f) := by
  let a := Transport.fdAddr link 1 f
  have byte (j : Nat) (hj : j < 2) :
      ramReadByte n (a + BitVec.ofNat 64 j) = ramReadByte m (a + BitVec.ofNat 64 j) :=
    congrArg (fun v : Option UInt8 => v.getD 0) (fr _ ((cell f).byte j hj))
  have z := byte 0 (by decide)
  rw [BitVec.add_zero] at z
  change ramReadU16 n a = ramReadU16 m a
  unfold ramReadU16
  rw [z,show ramReadByte n (a+1) = ramReadByte m (a+1) from byte 1 (by decide)]

theorem file (fr : Frame IdentityByte x.cpu.external y.cpu.external)
    (held : File x 1 fd o u) : File y 1 fd o u := by
  obtain ⟨⟨f,eq,idx,refs⟩,kind,obj⟩ := held
  have slot := description o
  have r := LoaderSpan.word32 fr (Transport.openFileAddr link o.val) (fun j h => slot.byte j (by omega))
  have k := LoaderSpan.word32 fr _ ((slot.sub 4 4 (by decide)).byte)
  have p := LoaderSpan.word32 fr _ ((slot.sub 8 4 (by decide)).byte)
  exact ⟨⟨f,eq,(congrArg UInt16.toNat (index fr f)).trans idx,
    fun zero => refs (r.symm.trans zero)⟩,k.symm ▸ kind,(congrArg UInt32.toNat p).trans obj⟩

theorem transfer (fr : Frame IdentityByte x.cpu.external y.cpu.external)
    (held : File x 1 fd o u) :
    File y 1 fd o u ∧ generation y.cpu.external u = generation x.cpu.external u := by
  refine ⟨file fr held,?_⟩
  rw [ProcessFiles.generation_read,ProcessFiles.generation_read]
  have := inodeAddr_bounds u.isLt
  exact fr.load (a := inodeAddr u.val) (n := 64)
    ⟨by omega,by omega,fun _ lo hi => .inl ⟨u.val,u.isLt,lo,hi⟩⟩

theorem keeps {s : TraceStates} {i j : Nat}
    (frames : ∀ t, i ≤ t → t < j → Frame IdentityByte (s t).cpu.external (s (t+1)).cpu.external) :
    Keeps s i j := by
  intro fd o u held l lo hi
  induction lo with
  | refl => exact ⟨held,rfl⟩
  | @step l lt ih =>
    have prev := ih (by omega)
    obtain ⟨cur,gen⟩ := transfer (y := s (l+1)) (frames l lt hi) prev.1
    exact ⟨cur,gen.trans prev.2⟩

end IdentityByte
end Kernel.Proofs.Direct.ProcessFilePool
