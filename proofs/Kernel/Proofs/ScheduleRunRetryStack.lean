import Kernel.Proofs.ScheduleRunRetryTest
import Kernel.Proofs.ScheduleRunRoundEntry
import Kernel.Proofs.SysTransitionRetryPlan

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum RetryStack RetrySaves Retry)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000

variable {x y z : View} {idle flag : Bool} {first n : Nat} {ret p : Addr} {v : Fin 16} {m t : Ram}

def retrySp (idle : Bool) : Addr := if idle then 0x123fea8 else 0x123fec8
def spill (idle : Bool) : Addr := scanTop idle + 8

theorem retrySp.choice (idle : Bool) : retrySp idle = 0x123fec8 ∨ retrySp idle = 0x123fea8 := by
  cases idle <;> decide

theorem retrySp.top (idle : Bool) : scanTop idle = retrySp idle + 8 := by
  cases idle <;> rfl

theorem retrySp.sub (idle : Bool) : scanTop idle - 8 = retrySp idle := by
  cases idle <;> rfl

theorem spill.addr (idle : Bool) : scanBP idle + 0xffffffffffffffc8#64 = spill idle := by
  cases idle <;> rfl

theorem retry_word (idle : Bool) (a : Addr) (lo : (scanTop idle).toNat ≤ a.toNat)
    (hi : a.toNat + 8 ≤ 0x1240000) : Inside (RetryStack (retrySp idle)) a 8 := by
  have eq : (retrySp idle).toNat + 8 = (scanTop idle).toNat := by cases idle <;> rfl
  have gt : 0x100000 ≤ (scanTop idle).toNat := by cases idle <;> decide
  refine ⟨by omega,by omega,fun _ l r => ⟨by omega,by omega⟩⟩

theorem ScanWords.afterRetry (s : ScanWords idle first ret m)
    (fr : Frame (RetryStack (retrySp idle)) m t) : ScanWords idle first ret t := by
  refine ⟨(fr.load (n := 64) ?_).trans s.outer,(fr.load (n := 64) ?_).trans s.seed,
    (fr.load (n := 64) ?_).trans s.tf,(fr.load (n := 64) ?_).trans s.back,?_⟩
  · apply retry_word <;> cases idle <;> decide
  · apply retry_word <;> cases idle <;> decide
  · apply retry_word <;> cases idle <;> decide
  · apply retry_word <;> cases idle <;> decide
  intro h
  exact ⟨(fr.load (n := 64) (retry_word _ _ (by cases idle <;> decide) (by decide))).trans (s.head h).1,
    (fr.load (n := 64) (retry_word _ _ (by cases idle <;> decide) (by decide))).trans (s.head h).2⟩

theorem ScanWords.spill (s : ScanWords idle first ret m) (value : Addr) :
    ScanWords idle first ret (memStore m (Schedule.spill idle) value) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [read_past _ _ _ _ _ (by cases idle <;> decide),s.outer]
  · rw [read_past _ _ _ _ _ (by cases idle <;> decide),s.seed]
  · rw [read_past _ _ _ _ _ (by cases idle <;> decide),s.tf]
  · rw [read_past _ _ _ _ _ (by cases idle <;> decide),s.back]
  intro h
  rw [read_past _ _ _ _ _ (by cases idle <;> decide),
    read_past _ _ _ _ _ (by cases idle <;> decide)]
  exact s.head h

def RetryOutside (idle : Bool) (p : Addr) : Prop :=
  Inputs p ∧ ¬ Window (retrySp idle).toNat 24 p

theorem RetryOutside.current (idle : Bool) : Inside (RetryOutside idle) 0x20d1f0 4 := by
  refine ⟨currentSlot.1,currentSlot.2.1,fun p lo hi => ⟨(currentSlot.2.2 p lo hi).input,?_⟩⟩
  simp only [BitVec.reduceToNat] at hi
  cases idle <;> simp [Window,retrySp] <;> omega

theorem RetryOutside.root (idle : Bool) : Inside (RetryOutside idle) (fieldAddr 0 728) 8 := by
  have r := Direct.ProcessRun.field_workspace 0 (off := 728) (n := 8) (by decide)
  refine ⟨r.1,r.2.1,fun p lo hi => ⟨.inl (r.2.2 p lo hi),?_⟩⟩
  change p.toNat < 0x20d4e8 + 8 at hi
  cases idle <;> simp [Window,retrySp] <;> omega

theorem retry_spill_frame (idle : Bool) (m : Ram) (value : Addr) :
    Frame (RetryOutside idle) m (memStore m (spill idle) value) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by cases idle <;> decide) ?_
  rintro p ⟨_,out⟩ lo hi
  cases idle <;> simp [Window,spill,scanTop,retrySp] at * <;> omega

theorem retry_spill (h : RetryAt first n (scanBP idle) x) :
    Registry.PC.Journal.Cert 1 x (fun y => y.pc = 0x208558 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (spill idle) (fieldAddr (roundSlot first n) 688)) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (mark _ _ ip208554 rfl unchanged) with [h.bpAt,h.state,spill.addr]
  · cases idle <;> slot_guard [scanBP,spill,scanTop]
  · apply Registry.PC.Journal.above <;> cases idle <;> decide
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
