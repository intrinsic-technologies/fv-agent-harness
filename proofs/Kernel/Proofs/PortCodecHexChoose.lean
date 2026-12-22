import Kernel.Proofs.PortCodecHexExtract

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {pc : Addr} {disp : BitVec 8} {x y : View} {d : Nat}
  {digit letter number : Fin 32}

private def extend (v : Addr) : Addr := ((v.setWidth 8).setWidth 32).setWidth 64

private def choose (d a b : Addr) : Addr :=
  let f := cmpSpec (d.setWidth 32) 10
  (cmovSpec (condHolds 2 f) ((extend a).setWidth 32) ((extend b).setWidth 32)).setWidth 64

private theorem ascii_eq (n : Nat) (hn : n < 16) :
    (choose (bump n) (((bump n+87).setWidth 32).setWidth 64)
      (((bump n+48).setWidth 32).setWidth 64)).setWidth 8 = (ascii n).toBitVec := by
  have table : ∀ j : Fin 16, (choose (bump j.val) (((bump j.val+87).setWidth 32).setWidth 64)
      (((bump j.val+48).setWidth 32).setWidth 64)).setWidth 8 = (ascii j.val).toBitVec :=
    by decide +kernel
  exact table ⟨n,hn⟩

private def selectRegs (digit letter number : Fin 32) (x : View) : Regs :=
  let r := Vector.set x.regs letter.val (((x.regs[digit.val]+87).setWidth 32).setWidth 64)
  let r := r.set number.val (((r[digit.val]+48).setWidth 32).setWidth 64)
  let f := (cmpSpec (r[digit.val].setWidth 32) 10).store x.flags
  let r := r.set digit.val (extend r[number.val])
  let r := r.set letter.val (extend r[letter.val])
  r.set letter.val ((cmovSpec (condHolds 2 (StatusFlags.ofRFLAGS f))
    (r[letter.val].setWidth 32) (r[digit.val].setWidth 32)).setWidth 64)

structure Selected (next : Addr) (digit letter number : Fin 32) (d : Nat) (x y : View) : Prop where
  ip : y.pc = next
  byte : y.regs[letter.val].setWidth 8 = (ascii d).toBitVec
  keep : KeepsRegs [digit.val,letter.val,number.val] x.regs y.regs
  ram : y.ram = x.ram

private theorem selectResult (s : Extract pc digit d x y) (hd : d < 16)
    (next out : Addr) (ip : out = next) (letter number : Fin 32)
    (ne : digit.val ≠ letter.val ∧ digit.val ≠ number.val ∧ letter.val ≠ number.val)
    (flags : Addr) :
    Selected next digit letter number d x
      ⟨out,selectRegs digit letter number y,flags,y.ram⟩ := by
  refine ⟨ip,?_,?_,s.ram⟩
  · simp (disch := omega) only [selectRegs,Vector.getElem_set_self,Vector.getElem_set_ne,
      StatusFlags.ofRFLAGS_store,s.value]
    exact ascii_eq d hd
  · intro j hj keep
    simp at keep
    simp (disch := omega) only [selectRegs,Vector.getElem_set_ne]
    exact s.keep j hj (by simp; omega)

theorem MacSites.chooseByte (code : MacSites pc) (s : Extract pc 7 d x y) (hd : d < 16) :
    GuardCert 6 y (Selected (pc+30) 7 8 9 d x) := by
  apply GuardCert.atPc s.ip
  hex_issue code.letter
  hex_issue code.number
  hex_issue code.cmp
  hex_issue code.decimal
  hex_issue code.alpha
  hex_issue code.choose
  exact .done (selectResult s hd (pc+30) (pc+7+4+4+3+4+4+4)
    (by simp only [BitVec.add_assoc]; rfl) 8 9 (by decide) _)

theorem WordSites.chooseByte (code : WordSites pc disp) (s : Extract pc 2 d x y) (hd : d < 16) :
    GuardCert 6 y (Selected (pc+27) 2 6 7 d x) := by
  apply GuardCert.atPc s.ip
  hex_issue code.letter
  hex_issue code.number
  hex_issue code.cmp
  hex_issue code.decimal
  hex_issue code.alpha
  hex_issue code.choose
  exact .done (selectResult s hd (pc+27) (pc+7+3+3+3+4+4+3)
    (by simp only [BitVec.add_assoc]; rfl) 6 7 (by decide) _)

end Kernel.Proofs.Direct.Console.Hex
