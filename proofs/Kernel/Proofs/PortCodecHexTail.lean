import Kernel.Proofs.PortCodecHexControl
import Kernel.Proofs.PortCodecHexExtract

namespace Kernel.Proofs.Direct.Console.Hex
open X86.Machine X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {pc mid entry exit : Addr} {x : View} {dec : Bool} {d : BitVec 8} {k : Nat}

def pointerSteps (dec : Bool) := if dec then 2 else 1

structure Advanced (next : Addr) (dec : Bool) (x y : View) : Prop where
  ip : y.pc = next
  ptr : y.regs[14] = x.regs[14]+1
  count : y.regs[15] = if dec then x.regs[15]-1 else x.regs[15]
  keep : KeepsRegs [14,15] x.regs y.regs
  ram : y.ram = x.ram

theorem Pointers.run (code : Pointers pc mid dec) (ip : x.pc = pc) :
    GuardCert (pointerSteps dec) x (Advanced mid dec x) := by
  apply GuardCert.atPc ip
  cases code with
  | inc a =>
    hex_issue a
    change GuardCert 0 ⟨pc+3,Vector.set x.regs 14 (x.regs[14]+1),_,x.ram⟩ _
    refine .done ⟨rfl,by simp,by simp,?_,rfl⟩
    intro j hj keep
    simp at keep
    simp (disch := omega) only [Vector.getElem_set_ne]
  | decInc a b =>
    hex_issue a
    hex_issue b
    let r := Vector.set x.regs 15 (x.regs[15]-1)
    change GuardCert 0 ⟨pc+3+3,r.set 14 (r[14]+1),_,x.ram⟩ _
    refine .done ⟨rfl,by simp [r],by simp [r],?_,rfl⟩
    intro j hj keep
    simp at keep
    simp (disch := omega) only [r,Vector.getElem_set_ne]
  | incDec a b =>
    hex_issue a
    hex_issue b
    let r := Vector.set x.regs 14 (x.regs[14]+1)
    change GuardCert 0 ⟨pc+3+3,r.set 15 (r[15]-1),_,x.ram⟩ _
    refine .done ⟨rfl,by simp [r],by simp [r],?_,rfl⟩
    intro j hj keep
    simp at keep
    simp (disch := omega) only [r,Vector.getElem_set_ne]

structure Tested (entry exit : Addr) (k : Nat) (x y : View) : Prop where
  ip : y.pc = if k = 0 then exit else entry
  cx : 0 < k → y.regs[1] = bump (4*(k-1))
  keep : KeepsRegs [1] x.regs y.regs
  ram : y.ram = x.ram

private def subtract (a : Addr) : Addr := (a.setWidth 32 + 0xfffffffc).setWidth 64

private theorem tested (entry exit : Addr) (hk : k < 8) (cx : x.regs[1] = bump (4*k))
    (before flags : Addr) :
    let r := Vector.set x.regs 1 (subtract x.regs[1])
    let f := cmpSpec (r[1].setWidth 32) 0xfffffffc
    Tested entry exit k x
      ⟨if condHolds 5 (StatusFlags.ofRFLAGS (f.store before)) then entry else exit,r,flags,x.ram⟩ := by
  dsimp only
  have facts : ∀ i : Fin 8,
      condHolds 5 (cmpSpec ((subtract (bump (4*i.val))).setWidth 32) 0xfffffffc) =
        decide (i.val ≠ 0) ∧
      (0 < i.val → subtract (bump (4*i.val)) = bump (4*(i.val-1))) := by decide +kernel
  obtain ⟨branch,next⟩ := facts ⟨k,hk⟩
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [Vector.getElem_set_self,StatusFlags.ofRFLAGS_store,cx,branch,decide_eq_true_eq]
    by_cases he : k = 0 <;> simp [he]
  · simpa only [Vector.getElem_set_self,cx] using next
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set_ne _ _ (Ne.symm keep)]

theorem Back.run (code : Back pc entry exit d) (ip : x.pc = pc)
    (hk : k < 8) (cx : x.regs[1] = bump (4*k)) :
    GuardCert 3 x (Tested entry exit k x) := by
  apply GuardCert.atPc ip
  hex_issue code.sub
  hex_issue code.cmp
  refine GuardCert.jcc code.jcc entry exit code.loop code.done code.low rfl (.done ?_)
  exact tested entry exit hk cx _ _

structure TailResult (entry exit : Addr) (dec : Bool) (k : Nat) (x y : View) : Prop where
  ip : y.pc = if k = 0 then exit else entry
  cx : 0 < k → y.regs[1] = bump (4*(k-1))
  ptr : y.regs[14] = x.regs[14]+1
  count : y.regs[15] = if dec then x.regs[15]-1 else x.regs[15]
  keep : KeepsRegs [1,14,15] x.regs y.regs
  ram : y.ram = x.ram

theorem Tail.run (code : Tail pc entry exit dec) (ip : x.pc = pc)
    (hk : k < 8) (cx : x.regs[1] = bump (4*k)) :
    GuardCert (pointerSteps dec + 3) x (TailResult entry exit dec k x) := by
  obtain ⟨_,_,a,b⟩ := code
  refine (a.run ip).bind fun y hy =>
    (b.run hy.ip hk ((hy.keep 1 (by decide) (by decide)).trans cx)).weaken fun z hz =>
      ⟨hz.ip,hz.cx,(hz.keep 14 (by decide) (by decide)).trans hy.ptr,
        (hz.keep 15 (by decide) (by decide)).trans hy.count,?_,hz.ram.trans hy.ram⟩
  exact (hy.keep.mono (fun _ hm => .tail _ hm)).trans (hz.keep.mono (by simp))

end Kernel.Proofs.Direct.Console.Hex
