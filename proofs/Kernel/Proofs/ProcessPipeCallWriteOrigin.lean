import Kernel.Proofs.ProcessPipeCallWriteMeasured
import Kernel.Proofs.ProcessPipeCallWriteSplit
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.PrepCopy hiding Copied
open Kernel.Proofs.Direct.SlotModel.SysTransition (WriteEffect)
open Kernel.Proofs.Direct.SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {k d j l t : Nat} {p : Rings.Pipe} {i q : Fin 16}
  {x : View} {sp ret : Addr} {o : StepObs} {wr : Bool} {xs : List UInt8}

def WriteInProgress (x : View) (i q : Fin 16) (sp ret : Addr) : Check := fun t a c o =>
  Write.PipePath i (sp+80) ret x q ∧ ∃ y,
    Write.Staged x i sp ret (FsRun.Create.delta q.val) true y ∧
    (Pipe.count y.ram q).toNat + Write.count x.regs[1] ≤ 4096 ∧
    WriteEffect q (Write.count x.regs[1]) y.ram t a c o

theorem WriteInProgress.selected
    (h : WriteInProgress x i q sp ret t (s t) (s (t+1)) o)
    (change : Rings.count s (t+1) p ≠ Rings.count s t p) :
    row p = q := by
  obtain ⟨_,_,_,room,eff⟩ := h
  rcases eff.rows room s rfl rfl p with quiet | store
  · exact (change quiet.1.cnt).elim
  exact store.1

theorem WriteInProgress.once (src : Write.Input i sp ret x)
    (path : ∀ t, j ≤ t → t < l → Rings.count s (t+1) p ≠ Rings.count s t p →
      ∃ q o, WriteInProgress x i q sp ret t (s t) (s (t+1)) o) :
    OneChange s p (Pipe.count x.ram (row p)).toNat
      ((Pipe.count x.ram (row p)).toNat + Write.count x.regs[1]) j l := by
  intro u lo hi ne
  obtain ⟨q,_,step⟩ := path u lo hi ne
  have eq := step.selected ne
  subst q
  obtain ⟨_,_,stage,room,eff⟩ := step
  obtain ⟨_,cnt,after,_⟩ := measuredWrite eff room ne
  rw [← (stage.header src.area (row p)).2]
  exact ⟨cnt,after⟩

variable [Kernel.Proofs.NetworkConfig]

theorem WriteInProgress.origin
    (h : WriteInProgress x i q sp ret (k+d) (s (k+d)) (s (k+d+1)) o)
    (src : Write.Input i sp ret x)
    (len : x.regs[1] = (s j).cpu.GPR[2]) (va : x.regs[2] = (s j).cpu.GPR[6])
    (tree : UserState.Tree (s j).cpu.external i) (back : UserRun.SlotBacked (s j).cpu.external i)
    (prior : Frame (UserState.Reads i) (s j).cpu.external x.ram)
    (tick : ProcessRings.Tick s k d p) (inv : ProcessRings.Inv s k d p)
    (step : Rings.Step s k d) (hit : Commit s k (k+d) p wr xs)
    (start : k ≤ j) (before : j < k+d)
    (call : Call pin s i j) (ep : Endpoint s i j p true) (number : nr s j = scalar true)
    (gap : Away s i j (k+d+1)) (id : pid s (k+d) i = pid s j i) :
    q = row p ∧ wr = true ∧ xs = pushed s k d p (Write.count x.regs[1]) ∧
    Issuer pin s k (k+d) p wr xs i j := by
  have eq := h.selected (commitChanged hit)
  subst q
  obtain ⟨_,_,stage,room,eff⟩ := h
  have ch := changed hit.2
  rw [Nat.add_sub_cancel_left] at ch
  obtain ⟨event,bytes⟩ := writeAtStore stage src eff room ch.1 (commitChanged hit)
    tick inv len va tree back (prior.mono fun _ hp => .inr (.inl (UserState.PageReads.slot hp)))
    (prior.mono fun _ hp => .inl hp)
  have atTick : Rings.Step s k (k+d-k) := by rw [Nat.add_sub_cancel_left]; exact step
  obtain ⟨_,rfl,rfl⟩ := commitUnique atTick hit event
  exact ⟨rfl,rfl,rfl,⟨start,before⟩,call,ep,gap,id,.inl ⟨number,bytes⟩⟩

end Kernel.Proofs.Direct.ProcessPipeCall
