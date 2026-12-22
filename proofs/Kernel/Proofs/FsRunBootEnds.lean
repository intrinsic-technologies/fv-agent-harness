import Kernel.Proofs.FsRunEnds
import Kernel.Proofs.FsRunBootPipes

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {m : Ram} {n : Nat}

private theorem zero_vector (m : Ram) : ∃ r : Ram, Registry.EmptyFiles r := by
  refine ⟨put m 0x20d210 (0x222ae0-0x20d210) (fun _ => 0),?_⟩
  intro a h
  rw [peek_put _ _ _ _ _ (by decide),ite_eq_left (Registry.file_bounds h)]

theorem total_unique (p : Fin 16) (d : Fin 2) (j : Fin 128)
    (unique : ∀ k, k ≠ j → contributes m p (3+d.val) k = 0) :
    total m p (3+d.val) = contributes m p (3+d.val) j := by
  obtain ⟨r,clear⟩ := zero_vector m
  have zero (k : Fin 128) : contributes r p (3+d.val) k = 0 := by
    have eq : (openFile r k).refs = 0 := by
      rw [file_read]
      exact congrArg BitVec.toNat ((clear.refs_value k).ram rfl)
    exact ite_eq_right (fun active => active.1 eq)
  have empty : total r p (3+d.val) = 0 := by
    have field (off : Nat) (fit : off+4 ≤ 4120) :
        (memLoad r (Linked.pipeField p.val off) 32).toNat = 0 := by
      rw [linked_pipe]
      exact congrArg BitVec.toNat
        ((clear.value (width := 32) ((Registry.pipe_inside p).sub off 4 fit)).ram rfl)
    have e := Ends.empty clear
    rcases show d.val = 0 ∨ d.val = 1 by omega with i | i
    · rw [i,show 3+0 = 3 by decide,← e.readers]
      exact field 4 (by decide)
    · rw [i,show 3+1 = 4 by decide,← e.writers]
      exact field 8 (by decide)
  have eq := total_replace (m := m) (r := r) (p := p) (kind := 3+d.val) j
    (fun k ne => (unique k ne).trans (zero k).symm)
  rw [empty,zero] at eq
  omega

theorem BootPipes.contribution (h : BootPipes n m) (p : Fin 16) (d : Fin 2) (j : Fin 128) :
    contributes m p (3+d.val) j =
      if p.val < n ∧ j.val = 2*p.val+d.val then 1 else 0 := by
  unfold contributes
  rw [file_read]
  by_cases busy : j.val < 2*n
  · obtain ⟨refs,kind,obj,_⟩ := h.files _ busy
    dsimp only
    rw [refs,kind,obj]
    have a : (BitVec.ofNat 32 (3+j.val%2)).toNat = 3+j.val%2 :=
      Nat.mod_eq_of_lt (by omega)
    have b : (BitVec.ofNat 32 (j.val/2)).toNat = j.val/2 :=
      Nat.mod_eq_of_lt (by omega)
    rw [a,b]
    have one : (1 : BitVec 32).toNat = 1 := rfl
    rw [one]
    split <;> split <;> omega
  · have zero := h.free j.val (by omega) j.isLt
    dsimp only
    rw [zero,ite_eq_right (show ¬ (p.val < n ∧ j.val = 2*p.val+d.val) by omega)]
    exact ite_eq_right (fun active => active.1 rfl)

theorem BootPipes.total (h : BootPipes n m) (p : Fin 16) (d : Fin 2) :
    FsRun.total m p (3+d.val) = if p.val < n then 1 else 0 := by
  let j : Fin 128 := ⟨2*p.val+d.val,by omega⟩
  rw [total_unique p d j,h.contribution]
  · simp [j]
  · intro k ne
    rw [h.contribution]
    exact ite_eq_right (fun eq => ne (Fin.ext eq.2))

theorem BootPipes.ends (h : BootPipes n m)
    (readers : ∀ i : Fin 16, n ≤ i.val → memLoad m (pipeAddr lm i.val+4) 32 = 0)
    (writers : ∀ i : Fin 16, n ≤ i.val → memLoad m (pipeAddr lm i.val+8) 32 = 0) :
    Ends m := by
  have counts (i : Fin 16) :
      let expected := if i.val < n then 1 else 0
      (pipeHeader m i).used = expected ∧ (pipeHeader m i).readers = expected ∧
      (pipeHeader m i).writers = expected := by
    rw [Linked.pipeHeader_eq,linked_pipe,linked_pipe,linked_pipe,BitVec.add_zero]
    dsimp only
    by_cases active : i.val < n
    · obtain ⟨u,r,w,_⟩ := h.pipes _ active
      rw [ite_eq_left active]
      exact ⟨congrArg BitVec.toNat u,congrArg BitVec.toNat r,congrArg BitVec.toNat w⟩
    · have idle := Nat.le_of_not_lt active
      rw [ite_eq_right active]
      exact ⟨congrArg BitVec.toNat (h.unused _ idle i.isLt),
        congrArg BitVec.toNat (readers i idle),congrArg BitVec.toNat (writers i idle)⟩
  have rd (i : Fin 16) : FsRun.total m i 3 = if i.val < n then 1 else 0 := h.total i 0
  have wr (i : Fin 16) : FsRun.total m i 4 = if i.val < n then 1 else 0 := h.total i 1
  refine ⟨fun i => (counts i).2.1.trans (rd i).symm,
    fun i => (counts i).2.2.trans (wr i).symm,?_⟩
  intro i
  rw [rd,wr,(counts i).1]
  split <;> decide

end Kernel.Proofs.Direct.FsRun
