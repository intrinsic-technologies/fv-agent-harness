import Kernel.Proofs.NicBarEventSplit
import Kernel.Proofs.NicBarEventRing
import Kernel.Proofs.ServiceTailRegisters
import Kernel.Proofs.DmaRunEvent

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {p h : Nat} {ev : ByteArray} {d z : Ena.Device}
  {up : Bool}

theorem EventRing.transport (ring : EventRing d m h up)
    (produced : z.ctrl.produced = d.ctrl.produced) (credits : z.ctrl.credits = d.ctrl.credits)
    (pending : z.ctrl.pendingEvents = d.ctrl.pendingEvents) (link : z.ctrl.link = d.ctrl.link)
    (fr : Frame EventPage m n) : EventRing z n h up := by
  apply ring.carry produced link _ _ _ fr
  · rw [credits,pending]
    exact ring.reserved
  · rw [credits]
    exact ring.room
  · rw [pending]
    exact ring.pending

def eventImage (m : Ram) (p : Nat) (ev : ByteArray) : Ram :=
  let a := eventBase p
  let r := put m a 4 (fun i => (ev.extract 0 4)[i]!)
  let t := put r (a+5) 59 (fun i => (ev.extract 5 64)[i]!)
  put t (a+4) 1 (Service.Shadow.octets (field ev 4 1 / 2 * 2 + eventPhase p))

theorem eventImage.frame (m : Ram) (p : Nat) (ev : ByteArray) :
    Frame (fun a => ¬ eventSlot p a) m (eventImage m p ev) := by
  have := eventBounds p
  dsimp only [eventImage]
  refine Frame.trans ?_ (Frame.block _ _ _ _ (by omega) ?_)
  · refine Frame.trans (Frame.block _ _ _ _ (by omega) ?_) (Frame.block _ _ _ _ (by omega) ?_)
    all_goals
      intro a ha
      unfold eventSlot Window at ha
      omega
  all_goals
    intro a ha
    unfold eventSlot Window at ha
    omega

private theorem readExtract (ev : ByteArray) (lo hi i : Nat)
    (fit : i < (ev.extract lo hi).size) :
    (ev.extract lo hi)[i]! = ev[lo+i]! := by
  rw [getElem!_pos _ i fit,ByteArray.getElem_extract,
    getElem!_pos ev (lo+i) (ByteArray.getElem_extract_aux fit)]

theorem eventImage.bytes (m : Ram) (p : Nat) (sz : ev.size = 64) :
    EventAt (eventImage m p ev) p ev := by
  have := eventBounds p
  refine ⟨sz,?_,?_⟩
  · dsimp only [eventImage,eventAddr]
    rw [peek_put _ _ _ _ _ (by omega),addr_nat (by omega),ite_eq_left (by omega),
      Nat.sub_self]
    rfl
  · intro i hi ne
    dsimp only [eventImage,eventAddr]
    rw [peek_put _ _ _ _ _ (by omega),addr_nat (by omega),ite_eq_right (by omega),
      peek_put _ _ _ _ _ (by omega),addr_nat (by omega)]
    by_cases lt : i < 4
    · rw [ite_eq_right (by omega),peek_put _ _ _ _ _ (by omega),addr_nat (by omega),
        ite_eq_left (by omega),Nat.add_sub_cancel_left,readExtract, Nat.zero_add]
      rw [ByteArray.size_extract,sz]
      exact lt
    · rw [ite_eq_left (by omega),show eventBase p+i-(eventBase p+5) = i-5 by omega,readExtract,
        show 5 + (i-5) = i by omega]
      rw [ByteArray.size_extract,sz]
      change i-5 < 59
      omega

private theorem blockRam (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (a len : Nat) (f : Nat → UInt8) (cause : DmaCause)
    (lo : 0x1607000 ≤ a) (hi : a + len ≤ 0x1607400) :
    ((List.range len).foldl (fun t j => putByte t (a+j) (f j) cause) s).ram =
      put s.ram a len f := by
  induction len with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,put_succ]
    unfold putByte
    rw [dite_eq_left (DmaRun.target (a := a+j) dma (.inr (.inr (by omega)))).2]
    exact congrArg (fun r : Ram => r.insert (BitVec.ofNat 64 (a+j)) (f j)) (ih (by omega))

theorem eventBlock.ram (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (sz : ev.size = 64) :
    (eventBlock s ev).ram = eventImage s.ram s.nic.ctrl.produced ev := by
  let p := s.nic.ctrl.produced
  have addr : ringEntry (cfg.dmaBase + 0x7000) 16 64 p = eventBase p := by
    rw [Ena.Config.dmaBase,dma]
    rfl
  have bounds := eventBounds p
  have left : (ev.extract 0 4).size = 4 := by rw [ByteArray.size_extract,sz]; decide
  have right : (ev.extract 5 64).size = 59 := by rw [ByteArray.size_extract,sz]; decide
  dsimp only [eventBlock]
  rw [addr]
  unfold putField putBytes
  rw [blockRam dma _ _ _ _ _ (by omega) (by omega),
    blockRam dma _ _ _ _ _ (by omega) (by omega),
    blockRam dma _ _ _ _ _ (by omega) (by omega),left,right]
  rfl

end Kernel.Proofs.Direct.NicBar
