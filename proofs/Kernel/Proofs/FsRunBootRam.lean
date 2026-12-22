import Kernel.Proofs.FsRunCreateStack
import Kernel.Proofs.FsRunRows

namespace Kernel.Proofs.Direct.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def withReader (m : Ram) (p : Nat) : Ram :=
  let m := writeHeader m (pipeAddr lm p)
  let m := writeEnd m (openFileAddr lm (2*p)) p false
  memStore m 0x123ff98 (BitVec.ofNat 32 (2*p))

def installed (m : Ram) (p : Nat) : Ram :=
  let m := writeEnd (withReader m p) (openFileAddr lm (2*p+1)) p true
  memStore m 0x123ff9c (BitVec.ofNat 32 (2*p+1))

def bootRam (x : View) (p : Nat) := installed (saved 0x123ff68 x) p

def Untouched (p : Nat) (a : Addr) :=
  ¬ Window (0x212960+4120*p) 20 a ∧
  ¬ Window (0x211d60+24*(2*p)) 48 a ∧ ¬ Window 0x123ff98 8 a

def Unused (n : Nat) (a : Addr) :=
  (0x211d60+24*(2*n) ≤ a.toNat ∧ a.toNat < 0x212960) ∨
  (0x212960+4120*n ≤ a.toNat ∧ a.toNat < 0x222ae0)

variable {p : Nat} {x : View} {m : Ram}

theorem boot_stack : Inside Workspace 0x123ff68 40 := by
  have base : (0x123ff68 : Addr).toNat = 0x123ff68 := rfl
  exact ⟨by decide,by decide,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem saved_files (h : BootPipes p x.ram) : BootPipes p (saved 0x123ff68 x) := by
  refine h.frame ((saved_frame boot_stack x).mono ?_)
  intro b file overlap
  unfold PipeArea at file
  unfold Window at overlap
  have base : (0x123ff68 : Addr).toNat = 0x123ff68 := rfl
  omega

theorem reader_files (h : BootPipes p m) (small : p < 4) :
    Rows (p+1) (2*p+1) (withReader m p) := by
  have r := (h.rows.header (by omega)).endpoint (by omega) p false rfl
  apply r.frame
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro b file l _
  unfold PipeArea at file
  have dst : (0x123ff98 : Addr).toNat = 0x123ff98 := rfl
  omega

theorem installed_frame (m : Ram) (small : p < 4) :
    Frame (Untouched p) m (installed m p) := by
  have hp := pipe_nat (show p < 16 by omega)
  have hr := file_nat (show 2*p < 128 by omega)
  have hw := file_nat (show 2*p+1 < 128 by omega)
  unfold installed withReader
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  · refine Frame.trans ?_ ((writeEnd_frame _ p true (a := openFileAddr lm (2*p+1)) (by omega)).mono ?_)
    · refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
      · refine Frame.trans ?_ ((writeEnd_frame _ p false (a := openFileAddr lm (2*p)) (by omega)).mono ?_)
        · refine (writeHeader_frame _ (a := pipeAddr lm p) (by omega)).mono ?_
          intro b h
          rw [hp]
          exact h.1
        · intro b h inside
          exact h.2.1 ⟨by unfold Window at inside; omega,by unfold Window at inside; omega⟩
      · intro b h lo hi
        have dst : (0x123ff98 : Addr).toNat = 0x123ff98 := rfl
        exact h.2.2 ⟨by omega,by omega⟩
    · intro b h inside
      unfold Window at inside
      exact h.2.1 ⟨by omega,by omega⟩
  · intro b h lo hi
    have dst : (0x123ff9c : Addr).toNat = 0x123ff9c := rfl
    exact h.2.2 ⟨by omega,by omega⟩

theorem boot_frame (x : View) (small : p < 4) :
    Frame (fun a => ¬ PipeArea a ∧ ¬ Window 0x123ff68 32 a ∧ ¬ Window 0x123ff98 8 a)
      x.ram (bootRam x p) := by
  refine Frame.trans ((saved_frame boot_stack x).mono (fun _ h => h.2.1))
    ((installed_frame _ small).mono ?_)
  intro a h
  unfold PipeArea Window at h
  unfold Untouched Window
  omega

theorem boot_unused (x : View) (small : p < 4) :
    Frame (Unused (p+1)) x.ram (bootRam x p) := by
  refine Frame.trans ((saved_frame boot_stack x).mono ?_) ((installed_frame _ small).mono ?_)
  · intro a h
    unfold Unused at h
    unfold Window
    have base : (0x123ff68 : Addr).toNat = 0x123ff68 := rfl
    omega
  · intro a h
    unfold Unused at h
    unfold Untouched Window
    omega

theorem installed_words (x : View) (small : p < 4)
    (ret : memLoad x.ram 0x123ff88 64 = 0x208217) :
    Words 0x123ff68 0x208217 x (bootRam x p) := by
  have prior := saved_words (x := x) (ret := 0x208217) boot_stack ret
  refine prior.frame boot_stack ((installed_frame _ small).mono ?_)
  intro a h
  unfold Window at h
  unfold Untouched Window
  have base : (0x123ff68 : Addr).toNat = 0x123ff68 := rfl
  omega

theorem outputs (m : Ram) (small : p < 4) :
    memLoad (installed m p) 0x123ff98 32 = BitVec.ofNat 32 (2*p) ∧
    memLoad (installed m p) 0x123ff9c 32 = BitVec.ofNat 32 (2*p+1) := by
  constructor
  · have hw := file_nat (show 2*p+1 < 128 by omega)
    have fr := writeEnd_frame (withReader m p) p true (a := openFileAddr lm (2*p+1)) (by omega)
    have dst : (0x123ff98 : Addr).toNat = 0x123ff98 := rfl
    have area : Inside (fun a => ¬ Window (openFileAddr lm (2*p+1)).toNat 24 a)
        0x123ff98 4 :=
      ⟨by decide,by decide,fun _ l _ w => by unfold Window at w; omega⟩
    unfold installed
    rw [read_past _ _ _ _ _ (by decide),fr.load (n := 32) area]
    exact read_back _ _ _ rfl (by decide)
  · exact read_back _ _ _ rfl (by decide)

end Kernel.Proofs.Direct.FsRun.Create
