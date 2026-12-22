import Kernel.Proofs.PrepCopyPipeArea

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def untouched (dst : Nat → Addr) (k : Nat) (q : Addr) := ∀ i, i < k → q ≠ dst i

structure Transfer (m : Ram) (dst src : Nat → Addr) (k : Nat) (y : Ram) : Prop where
  copied : ∀ i, i < k → peek y (dst i) = some ((peek m (src i)).getD 0)
  frame : Frame (untouched dst k) m y
  present : ∀ q, (peek m q).isSome → (peek y q).isSome

variable {m y : Ram} {k : Nat} {dst src : Nat → Addr}

theorem Transfer.start : Transfer m dst src 0 m :=
  ⟨fun _ hi => False.elim (by omega),Frame.refl _,fun _ => id⟩

theorem Transfer.step (h : Transfer m dst src k y)
    (distinct : ∀ i, i < k → (dst i).toNat ≠ (dst k).toNat)
    (apart : untouched dst k (src k)) :
    Transfer m dst src (k+1) (memStore y (dst k) (memLoad y (src k) 8)) := by
  refine ⟨?_,?_,fun q hq => memStore_isSome _ _ _ _ (h.present q hq)⟩
  · intro i hi
    by_cases eq : i = k
    · subst i
      rw [stored,h.frame _ apart]
    · rw [kept _ _ _ _ (distinct i (by omega)),h.copied i (by omega)]
  · intro q hq
    have ne := mt addr_eq.mpr (hq k (by omega))
    rw [kept _ _ _ _ ne]
    exact h.frame q fun i hi => hq i (by omega)

def scratch (i : Nat) := buf + bump i

def ReadBytes (p : Fin 16) (m : Ram) :=
  Transfer m scratch (ring p (head m p))

def WriteBytes (p : Fin 16) (m : Ram) :=
  Transfer m (ring p (head m p + count m p)) scratch

variable {p : Fin 16}

theorem separate (p : Fin 16) (v : BitVec 32) (i : Nat) {j : Nat} (hi : j < 4096) :
    ring p v i ≠ scratch j := by
  rw [Ne,addr_eq,ring_nat,data_nat,scratch,buf_nat hi]
  omega

theorem ReadBytes.step (h : ReadBytes p m k y) (hi : k < 4096) :
    ReadBytes p m (k+1)
      (memStore y (scratch k) (memLoad y (ring p (head m p) k) 8)) := by
  apply Transfer.step h
  · intro i lt
    rw [scratch,scratch,buf_nat hi,buf_nat (by omega : i < 4096)]
    omega
  · exact fun i lt => separate _ _ _ (by omega)

theorem WriteBytes.step (h : WriteBytes p m k y) (hi : k < 4096) :
    WriteBytes p m (k+1)
      (memStore y (ring p (head m p + count m p) k) (memLoad y (scratch k) 8)) :=
  Transfer.step h (fun _ lt => ring_ne _ _ lt hi)
    (fun _ _ => Ne.symm (separate _ _ _ hi))

theorem ReadBytes.frame (h : ReadBytes p m k y) (hk : k ≤ 4096) :
    Frame (fun q => ¬ Window 0x629980 k q) m y := by
  refine (Transfer.frame h).mono ?_
  rintro _ outside i hi rfl
  apply outside
  unfold Window scratch
  rw [buf_nat (by omega : i < 4096)]
  omega

def outsideWrite (p : Fin 16) (q : Addr) :=
  ¬ Window (dataAddr p).toNat 4096 q ∧ ¬ Window (countAddr p).toNat 4 q

def writeRam (p : Fin 16) (n : Nat) (m y : Ram) :=
  memStore y (countAddr p) (count m p + BitVec.ofNat 32 n)

theorem WriteBytes.preserve (h : WriteBytes p m k y) :
    Frame (fun q => untouched (ring p (head m p + count m p)) k q ∧
      ¬ Window (countAddr p).toNat 4 q) m (writeRam p k m y) := by
  refine Frame.afterWrite _ _ _ ((Transfer.frame h).mono fun _ a => a.1) ?_ ?_
  · rw [count_nat]; omega
  · exact fun _ a lo hi => a.2 ⟨lo,hi⟩

theorem WriteBytes.frame (h : WriteBytes p m k y) :
    Frame (outsideWrite p) m (writeRam p k m y) := by
  refine h.preserve.mono fun q a => ⟨?_,a.2⟩
  rintro i _ rfl
  apply a.1
  unfold Window
  rw [ring_nat]
  omega

theorem WriteBytes.copied (h : WriteBytes p m k y) (i : Nat) (hi : i < k) :
    peek (writeRam p k m y) (ring p (head m p + count m p) i) =
      some ((peek m (scratch i)).getD 0) := by
  refine Eq.trans ?_ (Transfer.copied h i hi)
  apply memStore_getElem?_of_ne
  intro j hj eq
  change j < 4 at hj
  have e := congrArg BitVec.toNat eq
  have c := count_nat p
  rw [ring_nat,data_nat,addr_sum _ j (by omega)] at e
  omega

def newHead (p : Fin 16) (n : Nat) (m : Ram) := (head m p + BitVec.ofNat 32 n) &&& 0xfff

def consumeRam (p : Fin 16) (n : Nat) (m : Ram) :=
  memStore (memStore m (headAddr p) (newHead p n m)) (countAddr p)
    (count m p - BitVec.ofNat 32 n)

theorem headerSep (p : Fin 16) : Separate (headAddr p) 4 (countAddr p) 4 := by
  unfold Separate
  rw [head_nat,count_nat]
  omega

theorem consume_frame (p : Fin 16) (n : Nat) (m : Ram) :
    Frame (fun q => ¬ Window (headAddr p).toNat 8 q) m (consumeRam p n m) := by
  have a := count_nat p
  have b := head_nat p
  refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q hq lo hi
    apply hq
    unfold Window
    omega
  · intro q hq lo hi
    apply hq
    unfold Window
    omega

end Kernel.Proofs.Direct.PrepCopy.Pipe
