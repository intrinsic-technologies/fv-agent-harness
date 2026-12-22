import Kernel.Proofs.PortCodecBars
import Kernel.Proofs.PrepMapCompareLift

namespace Kernel.Proofs.Direct.PortCodec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev cmp32 (rex : UInt8) (r : BitVec 3) (am : AddrMode) : Form :=
  (regMem32 rex r am).form

theorem cmpReset : PrepCert.Site 0x20b442 (cmp32 0x42 0 (.abs (some 14) 2 0x20c524)) :=
  resetChecked.site

theorem cmpMask : PrepCert.Site 0x20b4d0 (cmp32 0x42 0 (.abs (some 14) 2 0x20c544)) :=
  maskChecked.site

theorem cmpRestored : PrepCert.Site 0x20b56d (cmp32 0x42 0 (.abs (some 12) 2 0x20c524)) :=
  restoredChecked.site

theorem cmpPlaced : PrepCert.Site 0x20b60d (cmp32 0x42 0 (.abs (some 14) 2 0x20c564)) :=
  placedChecked.site

theorem cmpRelocate : PrepCert.Site 0x20ab35
    (cmp32 0x42 7 (.sib 5 (some 9) 3 (.d32 0xffffff44))) :=
  relocateChecked.site

variable {w : InitialWorld} {l : Loader} {n i : Nat} {x : View} {Q : View → Prop}

variable [Kernel.Proofs.NetworkConfig]

private theorem readable {a : Addr} {m : Ram} (code : Immutable m) (h : Inside inRO a 4) :
    PrepCert.Read m a 4 := by
  have lo := h.2.1
  refine ⟨h.1,⟨by omega, .inr lo⟩,?_,h.apart ?_⟩
  · intro j hj
    rw [code _ (.inr (h.byte j hj))]
    rfl
  · intro p hs hr
    unfold PrepCert.Scratch at hs
    unfold inRO at hr
    omega

private theorem indexedCert {pc : Addr} {am : AddrMode} {v : UInt32}
    (site : PrepCert.Site pc (cmp32 0x42 0 am)) (length : (cmpBytes 0x42 0 am).length = 8)
    (next : Addr) (succ : pc + 8 = next) (text : inText next) (ip : x.pc = pc)
    (code : Immutable x.ram) (rd : Indexed x am v)
    (cont : PrepCert.Cert w l n {x with pc := next, flags :=
      (cmpSpec (x.regs[0].setWidth 32) v.toBitVec).store x.flags} Q) :
    PrepCert.Cert w l (n+1) x Q := by
  refine PrepCert.Cert.issue site ip ?_ (fun _ => ?_)
  · simp only [cmp32,PrepMap.Compare.form,regMem32,length]
    rw [show 32 / 8 = 4 from rfl]
    exact readable code rd.inside
  · change inText (x.pc + BitVec.ofNat 64 (cmpBytes 0x42 0 am).length) ∧
      PrepCert.Permit w l .none ∧ PrepCert.Cert w l n
        ⟨x.pc + BitVec.ofNat 64 (cmpBytes 0x42 0 am).length,x.regs,
          (cmpSpec (x.regs[0].setWidth 32)
            (memLoad x.ram (x.ea am (cmpBytes 0x42 0 am).length) 32)).store x.flags,x.ram⟩ Q
    rw [length,rd.load,ip,show BitVec.ofNat 64 8 = 8 from rfl,succ]
    exact ⟨text,trivial,cont⟩

theorem resetCert (pc : x.pc = 0x20b442) (code : Immutable x.ram) (hi : i < 5)
    (idx : x.regs[14] = bump i)
    (cont : PrepCert.Cert w l n {x with pc := 0x20b44a, flags :=
      (cmpSpec (x.regs[0].setWidth 32) (resetBars.getD (i+1) 0).toBitVec).store x.flags} Q) :
    PrepCert.Cert w l (n+1) x Q :=
  indexedCert cmpReset rfl 0x20b44a rfl (by unfold inText; decide) pc code
    (resetIndexed code hi idx) cont

theorem maskCert (pc : x.pc = 0x20b4d0) (code : Immutable x.ram) (hi : i < 5)
    (idx : x.regs[14] = bump i)
    (cont : PrepCert.Cert w l n {x with pc := 0x20b4d8, flags :=
      (cmpSpec (x.regs[0].setWidth 32) (masks.getD (i+1) 0).toBitVec).store x.flags} Q) :
    PrepCert.Cert w l (n+1) x Q :=
  indexedCert cmpMask rfl 0x20b4d8 rfl (by unfold inText; decide) pc code
    (maskIndexed code hi idx) cont

theorem restoredCert (pc : x.pc = 0x20b56d) (code : Immutable x.ram) (hi : i < 5)
    (idx : x.regs[12] = bump i)
    (cont : PrepCert.Cert w l n {x with pc := 0x20b575, flags :=
      (cmpSpec (x.regs[0].setWidth 32) (resetBars.getD (i+1) 0).toBitVec).store x.flags} Q) :
    PrepCert.Cert w l (n+1) x Q :=
  indexedCert cmpRestored rfl 0x20b575 rfl (by unfold inText; decide) pc code
    (restoredIndexed code hi idx) cont

theorem placedCert (pc : x.pc = 0x20b60d) (code : Immutable x.ram) (hi : i < 5)
    (idx : x.regs[14] = bump i)
    (cont : PrepCert.Cert w l n {x with pc := 0x20b615, flags :=
      (cmpSpec (x.regs[0].setWidth 32) (placed.getD (i+1) 0).toBitVec).store x.flags} Q) :
    PrepCert.Cert w l (n+1) x Q :=
  indexedCert cmpPlaced rfl 0x20b615 rfl (by unfold inText; decide) pc code
    (placedIndexed code hi idx) cont

end Kernel.Proofs.Direct.PortCodec
