import Kernel.Proofs.PortCodecParseChoice

namespace Kernel.Proofs.Direct.PrepParams.HexLoop
open X86 X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x y z : View} {d : Nat} {last : Bool}

structure Combined (d : Nat) (x z : View) : Prop where
  pc : z.pc = 0x20b02e
  si : z.regs[6] = x.regs[6]
  dx : z.regs[2].setWidth 32 = (x.regs[2].setWidth 32 <<< 4) ||| BitVec.ofNat 32 d
  same : Preserved x z

private def combineRegs (r : Regs) : Regs :=
  let r := r.set 9 ((r[9].setWidth 32 + r[8].setWidth 32).setWidth 64)
  let r := r.set 2 ((r[2].setWidth 32 ||| r[9].setWidth 32).setWidth 64)
  r.set 8 (mergeGPR 8 1 r[8])

private theorem combinedResult (s : Selected d x y) (af : Bool) (before flags : Addr) :
    let r := combineRegs y.regs
    let f := testSpec af (r[8].setWidth 8) (r[8].setWidth 8)
    Combined d x ⟨if condHolds 4 (StatusFlags.ofRFLAGS (f.store before))
      then 0x20b070 else 0x20b02e, r,flags,y.ram⟩ := by
  dsimp only
  refine ⟨?_,?_,?_,s.same.trans ⟨rfl,?_⟩⟩
  · rw [StatusFlags.ofRFLAGS_store,test_je]
    simp [combineRegs,low_byte]
  · simpa [combineRegs] using s.si
  · simp [combineRegs,s.sum,s.dx]
  · intro i hi keep
    simp at keep
    simp (disch := omega) only [combineRegs,Vector.getElem_set_ne]

theorem combine (s : Selected d x y) :
    PrepCert.Cert w l 5 y (Combined d x) := by
  apply PrepCert.Cert.atPc s.pc
  hex_step ip20b020 to 0x20b023
  hex_step ip20b023 to 0x20b026
  hex_step ip20b026 to 0x20b029
  hex_step ip20b029 to 0x20b02c
  refine PrepCert.Cert.jcc ip20b02c 0x20b070 0x20b02e (by decide +kernel) rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ?_)
  exact combinedResult s _ _ _

structure Parsed (last : Bool) (d : Nat) (x z : View) : Prop where
  pc : z.pc = if last then 0x20b070 else 0x20b03b
  si : z.regs[6] = x.regs[6] + 1
  dx : z.regs[2].setWidth 32 = (x.regs[2].setWidth 32 <<< 4) ||| BitVec.ofNat 32 d
  di : z.regs[7].setWidth 8 = setccSpec last
  same : Preserved x z

private theorem parsedResult (s : Combined d x y) (si : x.regs[6] = if last then 1 else 0)
    (before flags : Addr) :
    let r := Vector.set y.regs 6 (y.regs[6] + 1)
    let f := cmpSpec r[6] 1
    let test := condHolds 5 (StatusFlags.ofRFLAGS (f.store before))
    Parsed last d x ⟨if test then 0x20b070 else 0x20b03b,
      r.set 7 (mergeGPR 8 (setccSpec test) r[7]),flags,y.ram⟩ := by
  dsimp only
  have branch : condHolds 5 (cmpSpec (y.regs[6]+1) 1) = last := by
    rw [s.si,si]; cases last <;> rfl
  simp only [Vector.getElem_set_self,StatusFlags.ofRFLAGS_store,branch]
  refine ⟨rfl,?_,?_,?_,s.same.trans ⟨rfl,?_⟩⟩
  · simp [s.si]
  · simpa using s.dx
  · simp [low_byte]
  · intro i hi keep
    simp at keep
    simp (disch := omega) only [Vector.getElem_set_ne]

theorem advance (s : Combined d x y) (si : x.regs[6] = if last then 1 else 0) :
    PrepCert.Cert w l 4 y (Parsed last d x) := by
  apply PrepCert.Cert.atPc s.pc
  hex_step ip20b02e to 0x20b031
  hex_step ip20b031 to 0x20b035
  hex_step ip20b035 to 0x20b039
  refine PrepCert.Cert.jcc ip20b039 0x20b070 0x20b03b (by decide +kernel) rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ?_)
  exact parsedResult s si _ _

theorem parseDigit {c : UInt8} (ip : x.pc = 0x20b03b)
    (rd : PrepCert.Read x.ram (x.regs[14] + x.regs[6]) 1)
    (val : memLoad x.ram (x.regs[14] + x.regs[6]) 8 = c.toBitVec)
    (valid : HexCase c d) (si : x.regs[6] = if last then 1 else 0) :
    PrepCert.Cert w l (selectCost c + 9) x (Parsed last d x) :=
  (selectDigit ip rd val valid).bind (k := 9) fun _ s =>
    (combine s).bind (k := 4) fun _ t => advance t si

end Kernel.Proofs.Direct.PrepParams.HexLoop
