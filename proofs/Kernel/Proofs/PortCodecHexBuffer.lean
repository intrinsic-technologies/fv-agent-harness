import Kernel.Proofs.ConsoleRunTx

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Output (i : Nat) (bs : List UInt8) (m r : Ram) : Prop where
  frame : Frame (fun p => ¬ Window (0x123fd40+i) bs.length p) m r
  buffer : Tx.Buffer i bs r

structure Post (target : Addr) (offset : Nat) (bytes : List UInt8)
    (cursor remaining : Addr) (clobbers : List Nat) (x y : View) : Prop where
  pc : y.pc = target
  ptr : y.regs[14] = cursor
  count : y.regs[15] = remaining
  keep : KeepsRegs clobbers x.regs y.regs
  frame : Frame (fun p => ¬ Window (0x123fd40+offset) bytes.length p) x.ram y.ram
  buffer : Tx.Buffer offset bytes y.ram

variable {i : Nat} {bs cs : List UInt8} {m r t : Ram}

theorem atNat (hi : i ≤ 280) : (Tx.atByte i).toNat = 0x123fd40+i :=
  addr_sum 0x123fd40 i (by change 0x123fd40+i < 2^64; omega)

theorem writable (hi : i < 280) : Inside Workspace (Tx.atByte i) 1 :=
  (show Inside Workspace 0x123fd40 280 by direct_guard []).sub i 1 hi

theorem journal (hi : i < 280) (v : BitVec 8) :
    SafeJournal (Write.store (Tx.atByte i) v).journal := by
  have := atNat (Nat.le_of_lt hi)
  apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

theorem Output.nil (hi : i ≤ 280) (m : Ram) : Output i [] m m :=
  ⟨Frame.refl _,hi,fun _ h => by cases h⟩

theorem Output.single (hi : i < 280) (ch : UInt8) (m : Ram) :
    Output i [ch] m (memStore m (Tx.atByte i) ch.toBitVec) := by
  have addr := atNat (Nat.le_of_lt hi)
  refine ⟨Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_,hi,?_⟩
  · intro p hp lo up
    apply hp
    change 0x123fd40+i ≤ p.toNat ∧ p.toNat < 0x123fd40+i+1
    omega
  · intro j hj
    have : j = 0 := by simpa using hj
    subst j
    exact memLoad_memStore_of_le m (Tx.atByte i) rfl (by decide) ch.toBitVec

theorem Output.append (a : Output i bs m r) (b : Output (i+bs.length) cs r t) :
    Output i (bs ++ cs) m t := by
  have size := b.buffer.1
  refine ⟨?_,?_,?_⟩
  · refine Frame.trans (a.frame.mono ?_) (b.frame.mono ?_)
    all_goals
      intro p hp
      unfold Window at *
      rw [List.length_append] at hp
      omega
  · rw [List.length_append]; omega
  · intro j hj
    rw [List.length_append] at hj
    by_cases lt : j < bs.length
    · rw [List.getElem_append_left lt]
      refine (b.frame.load (a := Tx.atByte (i+j)) (n := 8) ?_).trans (a.buffer.2 j lt)
      rw [Inside,atNat (by omega)]
      refine ⟨by omega,by omega,?_⟩
      intro p lo up
      unfold Window
      omega
    · rw [List.getElem_append_right (by omega : bs.length ≤ j),
        show i+j = i+bs.length+(j-bs.length) by omega]
      exact b.buffer.2 _ (by omega)

end Kernel.Proofs.Direct.Console.Hex
