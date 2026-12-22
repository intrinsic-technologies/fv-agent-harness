import Kernel.Proofs.RoleLoaderPipes

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Ends where
  reader : Fin 16
  rd : Fin 32
  writer : Fin 16
  wr : Fin 32

def ends (p : Fin 4) : Ends :=
  match p.val with
  | 0 => ⟨0,0,2,1⟩
  | 1 => ⟨2,0,0,1⟩
  | 2 => ⟨1,0,2,3⟩
  | _ => ⟨2,2,1,1⟩

def installEnds (m : Ram) (p : Fin 4) : Ram :=
  let e := ends p
  putFD (putFD m (fd e.reader e.rd) (2*p.val)) (fd e.writer e.wr) (2*p.val+1)

theorem reader_id (p : Fin 4) :
    Transport.endpoint (ends p).reader.val (ends p).rd.val = 2*p.val+1 := by
  revert p
  decide

theorem writer_id (p : Fin 4) :
    Transport.endpoint (ends p).writer.val (ends p).wr.val = 2*p.val+2 := by
  revert p
  decide

theorem Descriptors.install {m : Ram} {p : Fin 4} (h : Descriptors m (2*p.val)) :
    Descriptors (installEnds m p) (2*(p.val+1)) := by
  rw [Nat.mul_add,Nat.mul_one]
  exact (h.put (by omega) (reader_id p)).put (by omega) (writer_id p)

theorem installEnds_frame (m : Ram) (p : Fin 4) :
    Frame (fun a => ¬ DescriptorArea a) m (installEnds m p) := by
  have one (m : Ram) (i : Fin 16) (d : Fin 32) (n : Nat) :
      Frame (fun a => ¬ DescriptorArea a) m (putFD m (fd i d) n) := by
    have := fd_nat i d
    exact (putFD_frame m n (a := fd i d) (by omega)).mono
      fun _ outside inside => outside ⟨i,d,inside⟩
  exact (one _ _ _ _).trans (one _ _ _ _)

theorem descriptor_off {a : Addr} (h : DescriptorArea a) :
    0x20d210 ≤ a.toNat ∧ a.toNat < 0x211d60 := by
  obtain ⟨i,d,w⟩ := h
  unfold Window at w
  rw [fd_nat] at w
  omega

end Kernel.Proofs.Direct.RoleLoader
