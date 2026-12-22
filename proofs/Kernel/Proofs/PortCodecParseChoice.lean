import Kernel.Proofs.PortCodecParseState
import Kernel.Proofs.PrepParamsSeedSites
import Kernel.Proofs.PrepCert

namespace Kernel.Proofs.Direct.PrepParams.HexLoop
open X86 X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

macro "hex_step " site:term:max " to " addr:term:max : tactic => `(tactic|
  (refine PrepCert.Cert.issue $site rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
   · change inText $addr
     unfold inText
     decide))

structure Shifted (c : UInt8) (x y : View) : Prop where
  pc : y.pc = 0x20b043
  byte : y.regs[8].setWidth 32 = c.toBitVec.setWidth 32
  si : y.regs[6] = x.regs[6]
  dx : y.regs[2].setWidth 32 = x.regs[2].setWidth 32 <<< 4
  same : Preserved x y

structure Adjusted (pc : Addr) (add : BitVec 32) (x y : View) : Prop where
  ip : y.pc = pc
  byte : y.regs[8] = x.regs[8]
  adj : y.regs[9].setWidth 32 = add
  si : y.regs[6] = x.regs[6]
  dx : y.regs[2] = x.regs[2]
  same : Preserved x y

variable {w : InitialWorld} {l : Loader} {x y z : View} {c : UInt8}

private theorem shiftResult (x : View) (c : UInt8) (f : Addr) :
    let r := Vector.set x.regs 8 (c.toBitVec.setWidth 64)
    Shifted c x ⟨0x20b043,r.set 2 (((r[2].setWidth 32) <<< 4).setWidth 64),f,x.ram⟩ := by
  dsimp only
  refine ⟨rfl,by simp,by simp,by simp,rfl,?_⟩
  intro i hi keep
  simp at keep
  simp (disch := omega) only [Vector.getElem_set_ne]

theorem readShift (ip : x.pc = 0x20b03b)
    (rd : PrepCert.Read x.ram (x.regs[14] + x.regs[6]) 1)
    (val : memLoad x.ram (x.regs[14] + x.regs[6]) 8 = c.toBitVec) :
    PrepCert.Cert w l 2 x (Shifted c x) := by
  have ea : x.ea (.sib 14 (some 6) 0 .none) 5 = x.regs[14] + x.regs[6] := by
    change x.regs[14] + (x.regs[6] <<< 0) + 0 = _
    simp
  refine PrepCert.Cert.issue ip20b03b ip ?_ (fun _ => ?_)
  · change PrepCert.Read x.ram (x.ea (.sib 14 (some 6) 0 .none) 5) 1
    rw [ea]; exact rd
  · change inText (x.pc+5) ∧ PrepCert.Permit w l .none ∧ PrepCert.Cert w l 1
      ⟨x.pc+5,Vector.set x.regs 8
        ((memLoad x.ram (x.ea (.sib 14 (some 6) 0 .none) 5) 8).setWidth 64),
        x.flags,x.ram⟩ (Shifted c x)
    rw [ip,ea,val]
    refine ⟨by unfold inText; decide,trivial,?_⟩
    hex_step ip20b040 to 0x20b043
    exact .done (shiftResult x c _)

private def digitRegs (r : Regs) (disp : BitVec 8) (add : BitVec 32) : Regs :=
  let r := r.set 10 (((r[8] + disp.signExtend 64).setWidth 32).setWidth 64)
  r.set 9 (add.setWidth 64)

private theorem digitRegs_result (x : View) (disp : BitVec 8) (add : BitVec 32)
    (cc : BitVec 4) (limit : BitVec 8) (fall flags : Addr) :
    let r := digitRegs x.regs disp add
    let f := cmpSpec (r[10].setWidth 8) limit
    let cmp := cmpSpec ((x.regs[8].setWidth 32 +
      (disp.signExtend 64).setWidth 32).setWidth 8) limit
    Adjusted (if condHolds cc cmp then 0x20b020 else fall) add x
      ⟨if condHolds cc (StatusFlags.ofRFLAGS (f.store x.flags)) then 0x20b020 else fall,
        r,flags,x.ram⟩ := by
  dsimp only
  refine ⟨?_,by simp [digitRegs],by simp [digitRegs],by simp [digitRegs],by simp [digitRegs],rfl,?_⟩
  · rw [StatusFlags.ofRFLAGS_store]
    rw [← BitVec.setWidth_add _ _ (by decide : 32 ≤ 64)]
    simp [digitRegs]
  · intro i hi keep
    simp at keep
    simp (disch := omega) only [digitRegs,Vector.getElem_set_ne]

def number (c : UInt8) : Bool :=
  condHolds 2 (cmpSpec ((c.toBitVec.setWidth 32 + 0xffffffd0).setWidth 8) 10)

theorem decimalTest (ip : y.pc = 0x20b043) (val : y.regs[8].setWidth 32 = c.toBitVec.setWidth 32) :
    PrepCert.Cert w l 4 y (Adjusted (if number c then 0x20b020 else 0x20b053) 0xffffffd0 y) := by
  apply PrepCert.Cert.atPc ip
  hex_step ip20b043 to 0x20b047
  hex_step ip20b047 to 0x20b04d
  hex_step ip20b04d to 0x20b051
  refine PrepCert.Cert.jcc ip20b051 0x20b020 0x20b053 (by decide +kernel) rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ?_)
  unfold number
  rw [← val]
  exact digitRegs_result y 0xd0 0xffffffd0 2 10 0x20b053 _

theorem letterTest (ip : z.pc = 0x20b053)
    (ok : condHolds 6 (cmpSpec ((z.regs[8].setWidth 32 + 0xffffff9f).setWidth 8) 5) = true) :
    PrepCert.Cert w l 4 z (Adjusted 0x20b020 0xffffffa9 z) := by
  apply PrepCert.Cert.atPc ip
  hex_step ip20b053 to 0x20b057
  hex_step ip20b057 to 0x20b05d
  hex_step ip20b05d to 0x20b061
  refine PrepCert.Cert.jcc ip20b061 0x20b020 0x20b063 (by decide +kernel) rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ?_)
  have result := digitRegs_result z 0x9f 0xffffffa9 6 5 0x20b063
  dsimp only at result
  rw [show ((0x9f : BitVec 8).signExtend 64).setWidth 32 = 0xffffff9f by decide +kernel] at result
  simp only [ok, ↓reduceIte] at result
  exact result _

structure Selected (d : Nat) (x y : View) : Prop where
  pc : y.pc = 0x20b020
  sum : y.regs[9].setWidth 32 + y.regs[8].setWidth 32 = BitVec.ofNat 32 d
  si : y.regs[6] = x.regs[6]
  dx : y.regs[2].setWidth 32 = x.regs[2].setWidth 32 <<< 4
  same : Preserved x y

def selectCost (c : UInt8) := 2 + (4 + if number c then 0 else 4)

theorem selectDigit {d : Nat} (ip : x.pc = 0x20b03b)
    (rd : PrepCert.Read x.ram (x.regs[14] + x.regs[6]) 1)
    (val : memLoad x.ram (x.regs[14] + x.regs[6]) 8 = c.toBitVec)
    (valid : HexCase c d) :
    PrepCert.Cert w l (selectCost c) x (Selected d x) := by
  refine (readShift ip rd val).bind (k := 4 + if number c then 0 else 4) fun y hy => ?_
  refine (decimalTest hy.pc hy.byte).bind (k := if number c then 0 else 4) fun z hz => ?_
  rcases valid with ⟨test,sum⟩ | ⟨test,ok,sum⟩
  · change number c = true at test
    simp only [test,↓reduceIte] at hz ⊢
    refine .done ⟨hz.ip,?_,hz.si.trans hy.si,?_,hy.same.trans hz.same⟩
    · rw [hz.adj,hz.byte,hy.byte]; exact sum
    · rw [hz.dx,hy.dx]
  · change number c = false at test
    simp only [test,Bool.false_eq_true,↓reduceIte] at hz ⊢
    refine (letterTest hz.ip ?_).weaken fun t ht => ?_
    · rw [hz.byte,hy.byte]; exact ok
    · refine ⟨ht.ip,?_,ht.si.trans (hz.si.trans hy.si),?_,hy.same.trans (hz.same.trans ht.same)⟩
      · rw [ht.adj,ht.byte,hz.byte,hy.byte]; exact sum
      · rw [ht.dx,hz.dx,hy.dx]

end Kernel.Proofs.Direct.PrepParams.HexLoop
