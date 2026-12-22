import Kernel.Proofs.FsRunRefs

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def number (m : Ram) (i : Fin 16) (fd : Fin 32) : Nat :=
  (ramReadU16 m (fdAddr lm i fd)).toNat

def fileKind (m : Ram) (n : Nat) : Nat :=
  (ramReadU32 m (openFileAddr lm (n-1) + 4)).toNat

def object (m : Ram) (n : Nat) : Nat :=
  (ramReadU32 m (openFileAddr lm (n-1) + 8)).toNat

def marked (word : UInt32) : Prop := word &&& 0x20000 = 0x20000

def KeepsPipe (s : TraceStates) (k l p : Nat) : Prop :=
  ∀ t, k < t → t ≤ l → ramReadU32 (s t).cpu.external (pipeAddr lm p) = 1

def SkipsExec (s : TraceStates) (k l : Nat) (i : Fin 16) : Prop :=
  ∀ t, k ≤ t → t < l → (s t).cpu.CPL = 0 → (s t).cpu.RIP = lm.execCloexecPc →
    regRdi (s t).cpu ≠ proc lm i

variable {s : TraceStates} {k l n kind p : Nat} {owner owner' : Owners}
variable {i child : Fin 16} {fd : Fin 32} {word out : UInt32}

theorem boot_before (user : (s k).cpu.CPL = 3) (le : k ≤ l)
    (h : bootPipe lm s l p) : bootPipe lm s k p := by
  obtain ⟨small,start,_,first,continuous⟩ := h
  have prior : start ≤ k := Nat.le_of_not_lt fun lt => first.2 k lt user
  exact ⟨small,start,prior,first,fun t lo hi => continuous t lo (Nat.le_trans hi le)⟩

theorem boot_after (h : bootPipe lm s k p) (le : k ≤ l)
    (keep : KeepsPipe s k l p) : bootPipe lm s l p := by
  obtain ⟨small,start,prior,first,continuous⟩ := h
  refine ⟨small,start,Nat.le_trans prior le,first,?_⟩
  intro t lo hi
  by_cases prev : t ≤ k
  · exact continuous t lo prev
  · exact keep t (by omega) hi

theorem exec_after (h : notReplaced lm s k i)
    (skip : SkipsExec s k l i) : notReplaced lm s l i := by
  intro t hi
  by_cases prev : t < k
  · exact h t prev
  · exact skip t (by omega) hi

theorem fresh_pipe (user : (s k).cpu.CPL = 3) (le : k ≤ l)
    (free : ramReadU32 (s k).cpu.external (pipeAddr lm p) = 0) :
    ¬ bootPipe lm s l p := by
  intro h
  obtain ⟨_,_,lo,_,used⟩ := boot_before user le h
  have busy := used k lo (Nat.le_refl _)
  rw [free] at busy
  contradiction

theorem PipeRight.fork (h : PipeRight s k owner i word n kind p)
    (user : (s k).cpu.CPL = 3) (le : k ≤ l) (parent : i ≠ 0) (next : child ≠ 0)
    (copied : ¬ marked word) : PipeRight s l owner child out n kind p := by
  rcases h with ⟨_,_,_,bit,_⟩ | ⟨later,own⟩
  · exact False.elim (copied bit)
  · refine .inr ⟨fun now => later (boot_before user le now),?_⟩
    rw [own,decide_eq_false parent,decide_eq_false next]

def allocate (owner : Owners) (p : Nat) (i : Fin 16) : Owners :=
  fun q => if q = p then decide (i = 0) else owner q

theorem created (user : (s k).cpu.CPL = 3) (le : k ≤ l)
    (free : ramReadU32 (s k).cpu.external (pipeAddr lm p) = 0) :
    PipeRight s l (allocate owner p i) i out n kind p :=
  .inr ⟨fresh_pipe user le free,ite_eq_left rfl⟩

theorem Channels.right (h : Channels s k owner) (alive : live lm (s k) i)
    (slot : number (s k).cpu.external i fd = n) (nz : n ≠ 0)
    (tag : fileKind (s k).cpu.external n = kind)
    (obj : object (s k).cpu.external n = p) (pipe : kind = 3 ∨ kind = 4) :
    PipeRight s k owner i (ramReadU32 (s k).cpu.external (fdAddr lm i fd)) n kind p := by
  subst n kind p
  exact (h i fd alive nz).2.2 pipe

theorem channels_of_rights (balance : Balanced (s k).cpu.external)
    (slots : ∀ i fd, number (s k).cpu.external i fd ≤ 128)
    (rights : ∀ i fd, live lm (s k) i →
      let m := (s k).cpu.external
      let n := number m i fd
      n ≠ 0 → (fileKind m n = 3 ∨ fileKind m n = 4) →
      PipeRight s k owner i (ramReadU32 m (fdAddr lm i fd)) n (fileKind m n) (object m n)) :
    Channels s k owner := by
  intro i fd alive
  unfold Descriptor
  dsimp only
  intro nz
  let n := number (s k).cpu.external i fd
  change n ≠ 0 at nz
  have bound : n ≤ 128 := slots i fd
  refine ⟨bound,?_,rights i fd alive nz⟩
  exact balance.holds i fd ⟨n-1, by omega⟩ (by change n = n-1+1; omega)

end Kernel.Proofs.Direct.FsRun
