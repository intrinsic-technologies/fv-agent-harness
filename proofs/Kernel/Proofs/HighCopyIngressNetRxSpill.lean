import Kernel.Proofs.HighCopyIngressNetRxValidate
import Kernel.Proofs.DwordCompareOnline
import Kernel.Proofs.NetRunRxPoll

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.SlotModel.DwordCompare (RxSaved rxArea)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {P : Addr → Prop} {S : Addr → Form → Prop} {x y : View} {h : Nat}

def spillRam (x : View) : Ram :=
  memStore (memStore (memStore x.ram 0x123fee0 x.regs[2]) 0x123fed8 x.regs[7])
    0x123fed0 x.regs[6]

theorem spillFrame (x : View) :
    Frame (fun p => ¬ Window 0x123fed0 24 p) x.ram (spillRam x) := by
  unfold spillRam
  refine rxArea.store _ (rxArea.store _ (rxArea.store _ (Frame.refl _) ?_ ?_ ?_)
    ?_ ?_ ?_) ?_ ?_ ?_ <;> decide

structure Spilled (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209789
  rax : y.regs[0] = index h
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = spillRam x

theorem Spilled.words (s : Spilled h x y) :
    memLoad y.ram 0x123fed0 64 = x.regs[6] ∧
    memLoad y.ram 0x123fed8 64 = x.regs[7] ∧
    memLoad y.ram 0x123fee0 64 = x.regs[2] := by
  rw [s.ram]
  direct_readback [spillRam]

theorem spillAvoid {a : Addr} {v : Addr}
    (free : ∀ p, Window 0x123fed0 24 p → ¬ P p)
    (lo : 0x123fed0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fee8) :
    Avoids P (Write.store a v).journal := by
  refine Avoids.store (.store ?_ ?_) ?_ ?_
  · unfold Separate
    simp
    omega
  · unfold Separate
    simp
    omega
  · intro p hp
    apply free
    unfold Window at *
    omega
  · omega

theorem spill (stamp : RxStamp S) (free : ∀ p, Window 0x123fed0 24 p → ¬ P p)
    (ip : x.pc = 0x20977a) (bp : x.regs[5] = 0x123ff10)
    (rax : x.regs[0] = (BitVec.ofNat 8 h).setWidth 64) :
    AvoidCert P S 4 x (Spilled h x) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (stamp _ _ ip20977a rfl (fun _ => rfl) rfl) with [bp]
  · exact rxArea.inside.sub 16 8 (by decide)
  · exact spillAvoid free (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip20977e rfl (fun _ => rfl) rfl) with [bp]
  · exact rxArea.inside.sub 8 8 (by decide)
  · exact spillAvoid free (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip209782 rfl (fun _ => rfl) rfl) with [bp]
  · exact rxArea.inside.sub 0 8 (by decide)
  · exact spillAvoid free (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip209786 rfl (fun _ => rfl) rfl) with [Direct.PrepPci.shl32,rax]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp only [Vector.getElem_set,↓reduceIte]
    rfl
  · intro j hj away
    simp at away
    simp [Ne.symm away]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx
