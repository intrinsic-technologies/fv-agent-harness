import Kernel.Proofs.FsRecoveryForkEffects
import Kernel.Proofs.FsRunEnds

namespace Kernel.Proofs.Direct.FsRecovery.Fork
open X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe FsRun

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {m : Ram} {p c : Fin 16} {d : Fin 32}

theorem step_zero (bal : Balanced m) (c : Fin 16) (bound : number (entry m p d) ≤ 128)
    (j : Fin 128) :
    (openFile (forkStep m p c d) j).refs = 0 ↔ (openFile m j).refs = 0 := by
  rw [file_refs,file_refs,forkStep_refs bal c bound j]
  constructor
  · intro h
    omega
  · intro h
    rw [h,Nat.zero_add,points,← entry_number,forkStep_entry _ _ _ _ _ _ bound,
      ite_eq_left (show c = c ∧ d = d from ⟨rfl,rfl⟩)]
    apply ite_eq_right
    intro eq
    have copied : inherited (entry m p d) = entry m p d := by
      unfold inherited at eq ⊢
      split
      · rfl
      next hx =>
        rw [ite_eq_right hx] at eq
        change 0 = j.val + 1 at eq
        omega
    rw [copied,entry_number] at eq
    exact bal.holds p d j eq (UInt32.toNat_inj.mp h)

theorem prefix_zero (diff : p ≠ c) (bound : Bounded m p)
    (empty : ∀ f, (ramReadU16 m (fdAddr lm c f)).toNat = 0)
    (bal : Balanced m) (j : Fin 128) (n : Nat) (hn : n ≤ 32) :
    (openFile (forkPrefix m p c n) j).refs = 0 ↔ (openFile m j).refs = 0 := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    have lt : n < 32 := by omega
    have b := (fork_inputs diff bound empty ⟨n,lt⟩).2
    have h := fork_balanced diff bound empty bal n (by omega)
    rw [forkPrefix,dite_eq_left lt]
    exact (step_zero h c b j).trans (ih (by omega))

theorem output_files (diff : p ≠ c) (bound : Bounded m p)
    (empty : ∀ f, (ramReadU16 m (fdAddr lm c f)).toNat = 0)
    (bal : Balanced m) (bp : Addr) (j : Fin 128) :
    ((openFile (output m bp p c) j).refs = 0 ↔ (openFile m j).refs = 0) ∧
    (openFile (output m bp p c) j).kind = (openFile m j).kind ∧
    (openFile (output m bp p c) j).obj = (openFile m j).obj := by
  have field (off : Nat) (lo : 4 ≤ off) (hi : off + 4 ≤ 24) :
      memLoad (output m bp p c) (Linked.fileField j off) 32 =
        memLoad m (Linked.fileField j off) 32 := by
    apply (output_frame diff bound bp).load
    unfold Inside
    rw [Linked.fileField_toNat (by omega)]
    refine ⟨by omega,by omega,fun x hx hy => ?_⟩
    exact ⟨⟨.inr (by omega),fun k _ => by omega⟩,.inl (by omega)⟩
  refine ⟨?_,congrArg BitVec.toNat (field 4 (by decide) (by decide)),
    congrArg BitVec.toNat (field 8 (by decide) (by decide))⟩
  apply (prefix_zero diff (stack_bound bound bp) (stack_empty empty bp)
    (stack_balanced bal bp) j 32 (by decide)).trans
  have old : (openFile (stack m bp) j).refs = (openFile m j).refs := by
    rw [file_refs,file_refs,← reference_count,← reference_count]
    apply congrArg BitVec.toNat
    apply read_past
    rw [Separate, reference_nat j.isLt]
    change 0x123fee0 + 8 ≤ 2^64 ∧ _ ∧ (0x123fee0 + 8 ≤ _ ∨ _ ≤ 0x123fee0)
    omega
  rw [old]

theorem output_pipe (diff : p ≠ c) (bound : Bounded m p) (bp : Addr) (q : Fin 16) :
    pipeHeader (output m bp p c) q = pipeHeader m q := by
  have field (off : Nat) (hi : off ≤ 16) :
      memLoad (output m bp p c) (Linked.pipeField q off) 32 =
        memLoad m (Linked.pipeField q off) 32 := by
    apply (output_frame diff bound bp).load
    unfold Inside
    rw [Linked.pipeField_toNat (by omega)]
    refine ⟨by omega,by omega,fun x hx hy => ?_⟩
    exact ⟨fixed_high _ (by omega),.inl (by omega)⟩
  rw [Linked.pipeHeader_eq,Linked.pipeHeader_eq,field 0 (by decide),field 4 (by decide),
    field 8 (by decide),field 12 (by decide),field 16 (by decide)]

theorem output_ends (diff : p ≠ c) (bound : Bounded m p)
    (empty : ∀ f, (ramReadU16 m (fdAddr lm c f)).toNat = 0)
    (bal : Balanced m) (ends : Ends m) (bp : Addr) : Ends (output m bp p c) := by
  apply ends.keep (output_files diff bound empty bal bp)
  intro q
  rw [output_pipe diff bound bp q]
  exact ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.FsRecovery.Fork
