import Kernel.Proofs.ProcessPipeCallWriteExit
import Kernel.Proofs.ProcessPipeCallAttempt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {n j k t u l r old new : Nat} {i : Fin 16} {p : Rings.Pipe}
  {sp ret : Addr} {x y : View} {w : InitialWorld} {e : PlatformEnv} {wr : Bool}

def NotPositive (v : Addr) : Prop := v.toNat = 0 ∨ 4096 < v.toNat

omit [Kernel.Proofs.NetworkConfig] in
theorem noPositive (h : (s l).cpu.GPR[0] = kBlock ∨ NoTransfer s i j l p wr) :
    NotPositive (s l).cpu.GPR[0] := by
  rcases h with blocked | ⟨zero,_⟩ | ⟨fault,_⟩ | ⟨_,broken,_⟩
  · rw [blocked]; exact .inr (by decide)
  · rw [zero]; exact .inl rfl
  · rw [fault]; exact .inr (by decide)
  rw [broken]
  exact .inr (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem NotPositive.reject (h : NotPositive (bump n))
    (pos : 0 < n) (bound : n ≤ 4096) : False := by
  unfold NotPositive at h
  rw [bump,addr_nat (by omega)] at h
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem noWriteRecords (area : Write.CopyArea sp)
    (low : Write.LowReturn x i sp ret y) (small : NotPositive y.regs[0]) :
    Frame FsRun.Records x.ram y.ram := by
  have lo := area.lo
  have hi := area.hi
  cases low with
  | stop _ _ out =>
    refine out.frame.mono fun _ hp => ?_
    have := hp.2
    unfold Window
    have a80 : (sp+80).toNat = sp.toNat + 80 := addr_sum sp 80 (by omega)
    omega
  | fail _ out =>
    refine out.frame.mono fun _ hp => ?_
    have := hp.2
    have := area.lower
    unfold Write.spill Window
    omega
  | pipe _ _ _ pos _ _ done =>
    rw [done.out.ax] at small
    exact (small.reject pos (Write.countBound _)).elim

theorem noWriteCount (src : Write.Input i sp ret (view (s u)))
    (res : HighCert.TrapResult (fun _ => False) w e (s u) (fun y =>
      Write.LowReturn (view (s u)) i sp ret y ∧ WriteResponse (view (s u)) i (row p) sp ret y) (s r))
    (small : NotPositive (s r).cpu.GPR[0]) : Rings.count s r p = Rings.count s u p := by
  obtain ⟨_,_,_,_,_,_,y,⟨low,_⟩,mt,_⟩ := res
  change NotPositive (view (s r)).regs[0] at small
  rw [mt.regs] at small
  have frame := (noWriteRecords src.area low small).trans (Write.recordsMatch mt)
  change Frame FsRun.Records (s u).cpu.external (s r).cpu.external at frame
  rw [countEq,countEq,countKeep frame]

omit [Kernel.Proofs.NetworkConfig] in
theorem OneChange.noCommit (h : OneChange s p old new u r)
    (same : Rings.count s r p = Rings.count s u p) (lo : u ≤ t) (hi : t < r)
    {xs : List UInt8} (event : Commit s k t p wr xs) : False :=
  commitChanged event (h.unchanged same lo hi)

end Kernel.Proofs.Direct.ProcessPipeCall
