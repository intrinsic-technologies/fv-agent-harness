import Kernel.Proofs.RandomRunByte

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def extracting (x : View) (n start i : Nat) := ByteAt x n (start+i) i 0x206c50

def nextBlock (n j : Nat) : Addr := if j < n then 0x206c35 else 0x206c7b

def extractCost (last : Nat) := 3 + (14*last + (if last = 63 then 10 else 15)) + 2

variable {x y : View} {n j last i : Nat}

theorem writeByte (hi : i < 64) (hj : j+i < n) (hn : n ≤ 4096)
    (bp : x.regs[5] = 0x123ff10) (h : extracting x n j i y) :
    Cert 10 y (ByteAt x n (j+i+1) i (byteBranch i)) :=
  (selectByte hi bp h).bind fun _ step => storeByte hi hj hn step

theorem continueByte (hi : i < last) (bound : last ≤ 63) (hj : j+last < n)
    (hn : n ≤ 4096) (bp : x.regs[5] = 0x123ff10) (size : x.regs[3] = bump n)
    (h : extracting x n j i y) : Cert 14 y (extracting x n j (i+1)) := by
  refine (writeByte (by omega) (by omega) hn bp h).bind (m := 4) fun z hz => ?_
  rw [byteBranch,ite_eq_right (by omega)] at hz
  have step := testByte (by omega) hn size hz
  rw [byteNext,ite_eq_left (by omega),Nat.add_assoc] at step
  exact step

theorem stopByte (h : ByteAt x n j i 0x206c79 y) :
    Cert 1 y (Cursor x n j 0x206c30) := by
  apply Cert.atPc h.ip
  random_extract_stop []
  apply Cert.done
  exact ⟨rfl,h.pos,h.keep,h.frame⟩

theorem lastByte (bound : last ≤ 63) (hj : j+last < n)
    (stop : last = 63 ∨ j+last+1 = n)
    (hn : n ≤ 4096) (bp : x.regs[5] = 0x123ff10) (size : x.regs[3] = bump n)
    (h : extracting x n j last y) :
    Cert (if last = 63 then 10 else 15) y (Cursor x n (j+last+1) 0x206c30) := by
  have wr := writeByte (by omega) hj hn bp h
  by_cases eq : last = 63
  · rw [ite_eq_left eq]
    rw [byteBranch,ite_eq_left eq] at wr
    exact wr.weaken fun _ ht => ht.toCursor
  · rw [ite_eq_right eq]
    rw [byteBranch,ite_eq_right eq] at wr
    refine wr.bind (m := 5) fun t ht => ?_
    have step := testByte (by omega) hn size ht
    rw [byteNext,ite_eq_right (by omega)] at step
    exact step.bind fun _ g => stopByte g

theorem nextBlock_eq (hj : j ≤ n) (hn : n ≤ 4096) :
    (if condHolds 3#4 (cmpSpec (bump j) (bump n)) then 0x206c7b#64 else 0x206c35#64) =
      nextBlock n j := by
  change (if !decide ((bump j).toNat < (bump n).toNat) then 0x206c7b#64 else 0x206c35#64) = _
  rw [bump,bump,addr_nat (by omega),addr_nat (by omega)]
  by_cases lt : j < n <;> simp [nextBlock,lt]

theorem blockTest (hj : j ≤ n) (hn : n ≤ 4096) (size : x.regs[3] = bump n)
    (h : Cursor x n j 0x206c30 y) : Cert 2 y (Cursor x n j (nextBlock n j)) := by
  have bx := (h.keep 3 (by decide) (by decide)).trans size
  apply Cert.atPc h.ip
  random_block_test [h.pos,bx]
  apply Cert.done
  exact ⟨nextBlock_eq hj hn,h.pos,h.keep,h.frame⟩

theorem extractBlock (pc : x.pc = 0x206c4a) (pos : x.regs[13] = bump j)
    (bound : last ≤ 63) (hj : j+last < n) (stop : last = 63 ∨ j+last+1 = n)
    (hn : n ≤ 4096) (bp : x.regs[5] = 0x123ff10) (size : x.regs[3] = bump n) :
    Cert (extractCost last) x (Cursor x n (j+last+1) (nextBlock n (j+last+1))) := by
  have first : Cert 3 x (extracting x n j 0) := byteStart pc pos
  refine Cert.bind (n := 3+(14*last+(if last = 63 then 10 else 15))) (m := 2)
    (Q := Cursor x n (j+last+1) 0x206c30) ?_ (fun _ h => blockTest (by omega) hn size h)
  refine first.bind (m := 14*last+(if last = 63 then 10 else 15)) fun t ht => ?_
  exact (Cert.iterate (cost := 14) (limit := last) (extracting x n j)
    (fun hi h => continueByte hi bound hj hn bp size h) last (Nat.zero_add _) ht).bind
    fun _ h => lastByte bound hj stop hn bp size h

end Kernel.Proofs.Direct.RandomRun
