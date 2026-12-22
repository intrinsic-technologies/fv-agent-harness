import Kernel.Proofs.ProcessPipeCallAttempt
import Kernel.Proofs.ProcessPipeCallJournalRows
import Kernel.Proofs.ProcessPipeCallWriteOrigin
import Kernel.Proofs.ProcessPipeCallResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel.DwordCompare
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {s : TraceStates} {k j u r l n : Nat}
  {p : Rings.Pipe} {i : Fin 16} {sp ret : Addr}

theorem writeSuccess
    (obs : Observed s k n) (live : Rings.live s k p (r-k))
    (start : k ≤ j) (before : j < u) (ran : u ≤ r) (done : r ≤ l) (limit : l ≤ k+n)
    (call : Call pin s i j) (ep : Endpoint s i j p true) (number : nr s j = scalar true)
    (role : i = owner p true) (next : Next s i j l)
    (id : ∀ t, u ≤ t → t < r → pid s t i = pid s j i)
    (src : Write.Input i sp ret (view (s u))) (args : Arguments s j (view (s u)))
    (tree : UserState.Tree (s j).cpu.external i) (back : UserRun.SlotBacked (s j).cpu.external i)
    (pre : Frame (UserState.Reads i) (s j).cpu.external (s u).cpu.external)
    (path : ∀ t, u ≤ t → t < r → Rings.count s (t+1) p ≠ Rings.count s t p →
      ∃ q o, WriteInProgress (view (s u)) i q sp ret t (s t) (s (t+1)) o)
    (sent : Write.Sent w (view (s u)) i (row p) sp ret (view (s r)))
    (pos : 0 < Write.count (view (s u)).regs[1])
    (retained : (s l).cpu.GPR[0] = (s r).cpu.GPR[0]) (same : Unchanged i (s j) (s l)) :
    PipeResult (who s k) pin s k i j l p true := by
  have ne : Rings.count s r p ≠ Rings.count s u p := by
    rw [countEq,countEq]
    have h := sent.progress
    change (PrepCopy.Pipe.count (s r).cpu.external (row p)).toNat =
      (PrepCopy.Pipe.count (s u).cpu.external (row p)).toNat + _ at h
    omega
  obtain ⟨t,lo,hi,_,_,change⟩ := (WriteInProgress.once src path).locate ran ne
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ t by omega)
  obtain ⟨q,_,step⟩ := path _ lo hi change
  have selected := step.selected change
  subst q
  obtain ⟨_,_,stage,room,effect⟩ := step
  have allocated := ProcessRings.live_mono (show d+1 ≤ r-k by omega) live
  obtain ⟨event,data⟩ := writeAtStore stage src effect room allocated change
    ((obs.ticks d (by omega)).tick p allocated) (obs.inv d (by omega) p)
    args.len args.ptr tree back (readsTables pre) (pre.mono fun _ hp => .inl hp)
  refine positiveResult start (by omega) (by omega) call ep number next (id _ lo hi)
    (obs.journal _ (by omega)) role event data ?_ ?_ (fun bad => Bool.noConfusion bad)
  · rw [retained]
    change (view (s r)).regs[0].toNat = _
    rw [sent.out.ax,Write.size,Write.countNat,pushed,List.length_ofFn]
  exact ⟨same.tables,same.mappings,fun a ha _ => same.bytes a ha (fun h => h)⟩

end Kernel.Proofs.Direct.ProcessPipeCall
