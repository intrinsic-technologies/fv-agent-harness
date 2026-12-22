import Kernel.Proofs.FsRunResolveSlashes

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def letter (b : BitVec 8) : Prop := b ≠ 0 ∧ b ≠ 0x2f

structure Component (m : Ram) (a : Addr) (k n : Nat) : Prop where
  small : k+n < 256
  bytes : ∀ t, t < n → letter (memLoad m (a+bump (k+t)) 8)
  endByte : memLoad m (a+bump (k+n)) 8 = 0 ∨ memLoad m (a+bump (k+n)) 8 = 0x2f

variable {m m' : Ram} {a b : Addr} {j k n : Nat}

theorem Terminated.component (h : Terminated m a j) (le : k ≤ j) :
    ∃ n, k+n ≤ j ∧ Component m a k n := by
  have small := h.small
  suffices ∀ fuel, j ≤ k+fuel → ∃ n, k+n ≤ j ∧ Component m a k n from this j (by omega)
  intro fuel
  induction fuel generalizing k with
  | zero =>
    intro bound
    exact ⟨0,le,by omega,by intros; omega,.inl ((h.test le).mpr (by omega))⟩
  | succ fuel ih =>
    intro bound
    by_cases stop : k = j
    · exact ⟨0,le,by omega,by intros; omega,.inl ((h.test le).mpr stop)⟩
    by_cases slash : memLoad m (a+bump k) 8 = 0x2f
    · exact ⟨0,le,by omega,by intros; omega,.inr slash⟩
    obtain ⟨n,fit,tail⟩ := ih (k := k+1) (by omega) (by omega)
    refine ⟨n+1,by omega,by omega,?_,?_⟩
    · rintro (_|t) lt
      · exact ⟨mt (h.test le).mp stop,slash⟩
      · rw [show k+(t+1) = k+1+t by omega]
        exact tail.bytes t (by omega)
    · rw [show k+(n+1) = k+1+n by omega]
      exact tail.endByte

theorem Component.nonempty (c : Component m a k n) (nz : memLoad m (a+bump k) 8 ≠ 0)
    (ne : memLoad m (a+bump k) 8 ≠ 0x2f) : 0 < n := by
  by_cases h : n = 0
  · subst n
    exact (c.endByte.elim nz ne).elim
  · omega

theorem path_load (buf : Buffer a) (fr : Frame (Window a.toNat 256) m m') (hk : k < 256) :
    memLoad m' (a+bump k) 8 = memLoad m (a+bump k) 8 := by
  have hi := buf.2
  have lo := buf.1
  apply fr.load
  exact Inside.plus (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩

theorem Component.frame (c : Component m a k n) (buf : Buffer a)
    (fr : Frame (Window a.toNat 256) m m') : Component m' a k n := by
  have lim := c.small
  refine ⟨lim,?_,?_⟩
  · intro t ht
    rw [path_load buf fr (by omega)]
    exact c.bytes t ht
  · rw [path_load buf fr lim]
    exact c.endByte

def assemble (m : Ram) (a b : Addr) (k : Nat) : Nat → Ram
  | 0 => m
  | t+1 => memStore (assemble m a b k t) (b+bump t) (memLoad m (a+bump (k+t)) 8)

def terminate (m : Ram) (a b : Addr) (k n : Nat) : Ram :=
  memStore (assemble m a b k n) (b+bump n) 0#8

theorem assemble_frame (m : Ram) (a : Addr) (k : Nat) (name : NameBuf b) (fit : n ≤ 60) :
    Frame (fun p => ¬ Window b.toNat 61 p) m (assemble m a b k n) := by
  have hi := name.2
  induction n with
  | zero => exact Frame.refl _
  | succ n ih =>
    rw [assemble]
    have addr : (b+bump n).toNat = b.toNat+n := addr_sum b n (by omega)
    refine Frame.afterWrite _ _ _ (ih (by omega)) (by omega) ?_
    intro p hp start stop
    exact hp ⟨by omega,by omega⟩

theorem terminate_frame (m : Ram) (a : Addr) (k : Nat) (name : NameBuf b) (fit : n ≤ 60) :
    Frame (fun p => ¬ Window b.toNat 61 p) m (terminate m a b k n) := by
  have hi := name.2
  have addr : (b+bump n).toNat = b.toNat+n := addr_sum b n (by omega)
  refine Frame.afterWrite _ _ _ (assemble_frame m a k name fit) (by omega) ?_
  intro p hp start stop
  exact hp ⟨by omega,by omega⟩

theorem assemble_byte (m : Ram) (a : Addr) (k : Nat) (name : NameBuf b) (fit : n ≤ 60)
    {t : Nat} (lt : t < n) :
    memLoad (assemble m a b k n) (b+bump t) 8 = memLoad m (a+bump (k+t)) 8 := by
  have hi := name.2
  induction n with
  | zero => omega
  | succ n ih =>
    rw [assemble]
    by_cases eq : t = n
    · subst t
      exact read_back _ _ _ (by decide) (by decide)
    have sep : Separate (b+bump n) 1 (b+bump t) 1 := by
      unfold Separate bump
      rw [addr_sum _ _ (by omega),addr_sum _ _ (by omega)]
      omega
    rw [read_past _ _ _ _ _ sep]
    exact ih (by omega) (by omega)

theorem terminate_byte (m : Ram) (a : Addr) (k : Nat) (name : NameBuf b) (fit : n ≤ 60)
    {t : Nat} (lt : t < n) :
    memLoad (terminate m a b k n) (b+bump t) 8 = memLoad m (a+bump (k+t)) 8 := by
  have hi := name.2
  have sep : Separate (b+bump n) 1 (b+bump t) 1 := by
    unfold Separate bump
    rw [addr_sum _ _ (by omega),addr_sum _ _ (by omega)]
    omega
  rw [terminate,read_past _ _ _ _ _ sep]
  exact assemble_byte m a k name fit lt

theorem terminate_zero (m : Ram) (a b : Addr) (k n : Nat) :
    memLoad (terminate m a b k n) (b+bump n) 8 = 0 :=
  read_back _ _ _ (by decide) (by decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
