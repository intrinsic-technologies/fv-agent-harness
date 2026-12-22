import Kernel.Proofs.EgressRunCqRing
import Kernel.Proofs.NetRunTestLive
import Kernel.Proofs.SysCallTxCompleteFront
import Kernel.Proofs.SysCallTxCompletePoll

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.SlotModel.NetRun.TxComplete
open Direct.EgressRun (cqPtr cqEntry)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {p k : Nat} {o : StepObs} {z : View} {m : Ram}

def Head (p : Nat) (m : Ram) : Prop := memLoad m 0x62a9e4#64 16 = BitVec.ofNat 16 p

theorem Head.index (h : Head p m) : memLoad m 0x62a9e4#64 8 = BitVec.ofNat 8 p := by
  have eq := X86Proofs.Refine.extractLsb'_memLoad m 0x62a9e4#64 (n := 16) 0 8
    (by decide) (by decide) (by decide)
  rw [← show (0x62a9e4#64 + BitVec.ofNat 64 (0 / 8)) = 0x62a9e4#64 by rfl,← eq]
  unfold Head at h
  rw [h,← BitVec.setWidth_eq_extractLsb' (by decide),BitVec.setWidth_ofNat_of_le (by decide)]

theorem Head.phase (h : Head p m) :
    memLoad m 0x62a9e5#64 8 &&& 1 = BitVec.ofNat 8 (p / 256 % 2) := by
  have eq := X86Proofs.Refine.extractLsb'_memLoad m 0x62a9e4#64 (n := 16) 8 8
    (by decide) (by decide) (by decide)
  have bit (x : BitVec 16) : x.extractLsb' 8 8 &&& 1 = (x.extractLsb' 8 1).setWidth 8 :=
    by bv_kernel
  unfold Head at h
  rw [← show (0x62a9e4#64 + BitVec.ofNat 64 (8 / 8)) = 0x62a9e5#64 by rfl,← eq,h,bit]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem address (inv : At w e z 0x209610 b) (head : Head p z.ram) :
    (view b).ea phaseAm 6 = cqPtr p + 3 := by
  change (view b).regs[15] + ((view b).regs[12] <<< 3) + 3 = _
  rw [inv.r15,inv.r12,head.index]
  apply BitVec.eq_of_toNat_eq
  rw [ea_value]
  unfold cqPtr cqEntry bump
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (3 : Addr).toNat = 3 from rfl]
  omega

theorem highByte (inv : At w e z 0x209610 b) (head : Head p z.ram)
    (fr : Frame Direct.Inputs b.cpu.external c.cpu.external) :
    memLoad c.cpu.external 0x62a9e5#64 8 &&& 1 = BitVec.ofNat 8 (p / 256 % 2) := by
  have savedByte : memLoad b.cpu.external 0x62a9e5#64 8 = memLoad (saved z) 0x62a9e5#64 8 :=
    inv.frame.load ⟨by decide,by decide,fun q lo hi => ⟨hiInside.2.2 q lo hi,by
      unfold Window; simp at lo hi; omega⟩⟩
  have eq : memLoad (saved z) 0x62a9e5#64 8 = memLoad z.ram 0x62a9e5#64 8 :=
    (saved_frame z).load ⟨by decide,by decide,fun q lo hi win => by
      unfold Window at win; simp at lo hi; omega⟩
  rw [fr.load (n := 8) hiInside,savedByte,eq,head.phase]

theorem hit (inv : At w e z 0x209610 b) (head : Head p z.ram)
    (fr : Frame Direct.Inputs b.cpu.external c.cpu.external)
    (s : NetRun.Sampled w e sig 0x209610
      (NetRun.test8X ((view b).ea phaseAm 6) 0x43 phaseAm 1) k a c o)
    (ne : condHolds 4 (StatusFlags.ofRFLAGS (view c).flags) ≠
      (memLoad c.cpu.external 0x62a9e5#64 8 &&& 1 == 0)) :
    memLoad a.cpu.external (cqPtr p + 3) 8 &&& 1 ≠ BitVec.ofNat 8 (p / 256 % 2) := by
  intro same
  apply ne
  rw [s.result.flags,highByte inv head fr]
  let op := NetRun.test8X ((view b).ea phaseAm 6) 0x43 phaseAm 1
  let q := reading e sig op k a
  change condHolds 4 (StatusFlags.ofRFLAGS ((testSpec (oracleBit (oracleSkip q.oracle 464))
    (memLoad a.cpu.external ((view b).ea phaseAm 6) 8) (1#8)).store (view a).flags)) = _
  rw [StatusFlags.ofRFLAGS_store,address inv head]
  change (memLoad a.cpu.external (cqPtr p + 3) 8 &&& 1 == 0) = _
  rw [same]

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase
