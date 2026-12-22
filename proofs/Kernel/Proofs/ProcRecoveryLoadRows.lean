import Kernel.Proofs.ProcRecoveryLoadOne

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def rowsCost (i : Fin 16) (m : Ram) : Nat → Nat → Ram → Nat
  | 0, _, _ => 0
  | k+1, j, table => oneCost i m j table + rowsCost i m k (j+1) (nextTable i m j table)

def finalTable (i : Fin 16) (m : Ram) : Nat → Nat → Ram → Ram
  | 0, _, table => table
  | k+1, j, table => finalTable i m k (j+1) (nextTable i m j table)

structure RowsExit (i : Fin 16) (s : Addr) (m table : Ram) (z : View) : Prop where
  pc : z.pc = 0x206506
  sp : z.regs[4] = s-112
  delta : Delta i s m table z.ram

variable {i : Fin 16} {s src info : Addr} {x y z : View}
  {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {j k n : Nat} {a m t : Ram}

theorem Caller.scratch (h : Caller i s src info x) (f : Frame (outside i s) m t) :
    Frame ProcRecovery.scratch m t := by
  refine f.mono ?_
  intro p hp
  unfold ProcRecovery.scratch Window at hp
  exact h.belowStack (by omega) (by omega)

theorem Caller.rows (h : Caller i s src info x) (f : Frame (outside i s) m t)
    (v : ValidatedPhdrs m n (elfSrcSize m src)) : ValidatedPhdrs t n (elfSrcSize t src) := by
  rw [size_frame (h.descriptorFrame f) h.srcRange.2.1 h.srcRange.1]
  exact table_frame (h.scratch f) v

theorem iterateRows (hw : valid w) (h : Caller i s src info x)
    (p : RowInput w r i s src info a y.ram) (head : Head i s info j y)
    (rows : ValidatedPhdrs x.ram n (elfSrcSize x.ram src))
    (count : memLoad x.ram (info+16) 32 = BitVec.ofNat 32 n)
    (fr : Frame (outside i s) x.ram y.ram) (hi : j < n)
    (k : Nat) (eq : j+k = n) :
    HighCert.PublicTrack w D (journal i) (rowsCost i x.ram k j a) y
      (RowsExit i s y.ram (finalTable i x.ram k j a)) := by
  induction k generalizing j a y with
  | zero => omega
  | succ k ih =>
    rw [rowsCost,finalTable]
    have line := one_frame (h.scratch fr) (Nat.lt_of_lt_of_le hi rows.2.1) i a
    have run := one (D := D) hw h p head (h.rows fr rows) hi (h.readCount fr count)
    rw [line.1,line.2] at run
    refine run.bind ?_
    rintro z ⟨next,delta⟩
    unfold successor at next
    split at next
    · rename_i more
      refine (ih (p.after h delta) next (fr.trans delta.outside) more (by omega)).weaken ?_
      exact fun _ last => ⟨last.pc,last.sp,delta.trans last.delta⟩
    · have last : k = 0 := by omega
      rw [last,rowsCost,finalTable]
      exact .done ⟨next.1,next.2,delta⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
