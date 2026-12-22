import Kernel.Proofs.SysTransitionReadPipeTame
import Kernel.Proofs.SysTransitionReadStores
import Kernel.Proofs.PrepQuietReadCommit

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Spec.Layout
open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr headAddr consumeRam)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep)
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

variable {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {s ret v len ptr : Addr} {x y z : View} {i p : Fin 16} {j : Fin 128} {n : Nat}
  {file : Bool}

theorem Buffered.advanceTame (b : Buffered true i s ret (openFileAddr lm j.val) len x y)
    (h : Caller s ret x) (st : Stack s) (c : CopyPost true x.ram i s x.regs[2] len y z)
    (ok : copyValue x.ram i x.regs[2] len = 0) :
    HighCert.ATrackT C ParkKeep D J 11 z (Advanced i j s ret len x) := by
  have pc : z.pc = 0x2026f6 := c.pc.trans (ite_eq_left ok)
  refine (SysTransition.advance_tame (j := j) h st pc c.sp (b.words_after h st c)
    (c.r12.trans b.ptrReg)).weaken ?_
  rintro u ⟨back,mem⟩
  have addr := Direct.FsRecovery.reference_nat j.isLt
  have field : (openFileAddr lm j.val+16).toNat =
      (openFileAddr lm j.val).toNat+16 := addr_sum _ 16 (by omega)
  have frame := b.outside st c
  have old : memLoad z.ram (openFileAddr lm j.val+16) 64 = offset x.ram j :=
    frame.load (a := openFileAddr lm j.val+16) (n := 64) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  rw [c.bx,b.bx] at back mem
  refine ⟨back,?_,?_⟩
  · rw [mem]
    refine Frame.afterWrite _ _ _ (frame.mono fun _ ha => ha.1) (by omega) ?_
    intro a ha lo hi
    exact ha.2 ⟨lo,hi⟩
  · rw [offset,mem,read_back _ _ _ (by decide) (by decide),old]

theorem Buffered.consumeTame (b : Buffered false i s ret (countAddr p) (bump n) x y)
    (h : Caller s ret x) (st : Stack s) (c : CopyPost false x.ram i s x.regs[2] (bump n) y z)
    (ok : copyValue x.ram i x.regs[2] (bump n) = 0) :
    HighCert.ATrackT C (SysTransition.ParkKeepExcept p.val) D J 16 z (Piped i p s ret n x) := by
  have pc : z.pc = 0x20264f := c.pc.trans (ite_eq_left ok)
  refine (consume_ringTame (p := p) (n := n) h st pc c.sp (b.words_after h st c)
    (c.r12.trans b.ptrReg) (c.bx.trans b.bx)).weaken ?_
  rintro u ⟨back,mem,fr⟩
  have frame := b.outside st c
  have headAddrEq := PrepCopy.Pipe.head_nat p
  have countAddrEq := PrepCopy.Pipe.count_nat p
  have head : PrepCopy.Pipe.head z.ram p = PrepCopy.Pipe.head x.ram p :=
    frame.load (a := headAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  have cnt : PrepCopy.Pipe.count z.ram p = PrepCopy.Pipe.count x.ram p :=
    frame.load (a := countAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  refine ⟨back,(frame.mono fun _ ha => ha.1).trans (fr.mono fun _ ha => ha.2),?_,?_⟩
  · rw [PrepCopy.Pipe.head,mem,consumeRam,read_past _ _ _ _ _ (by unfold Separate; omega),
      read_back _ _ _ (by decide) (by decide),PrepCopy.Pipe.newHead,head]
    rfl
  · rw [PrepCopy.Pipe.count,mem,consumeRam,read_back _ _ _ (by decide) (by decide),cnt]

end Kernel.Proofs.Direct.SlotModel.SysRead
