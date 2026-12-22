import Kernel.Proofs.ProcessFilePoolStores

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Tracked
variable {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {x : View}
    {pc : Addr} {Q : View → Prop}

theorem atPc (ip : x.pc = pc) (h : Tracked P S n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Tracked P S n x Q := by
  rw [← ip] at h
  exact h

theorem jcc {c : BitVec 4} {d : BitVec 8}
    (site : S pc (Direct.Form.jcc c d)) (dest fall : Addr)
    (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : Tracked P S n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then dest else fall} Q) : Tracked P S (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) (fun _ => .refl _) fun _ => ?_
  · change _ → (x.pc+2+d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change Tracked P S n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then (x.pc + 2 + d.signExtend 64) else (x.pc + 2)} Q
    rw [ip,hd,hf]
    exact cont

theorem one (h : AvoidCert P S 1 x Q)
    (effect : ∀ y, Q y → ReleaseStep x.ram y.ram) : Tracked P S 1 x Q := by
  cases h with
  | issue site atPc guard safe cont =>
    refine .issue site atPc guard safe ?_ ?_
    · intro q
      cases cont q with
      | done post => exact effect _ post
    intro q
    cases cont q with
    | done post => exact .done post

theorem journal {U : Fin 4 → Prop} (h : Registry.PC.ReapJournal.Cert n x Q) :
    Tracked (Reap.ReleaseP U) OtherSite n x Q :=
  (Tracked.files h (fun _ hp => .inl (.inr hp))).mono
    fun _ hp => hp.elim (fun f => .inl (ReleaseP.kept f)) Or.inr

end Tracked

macro "pool_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Tracked.issue $site ?_ ?_ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [noGuard,$facts,*]; done)
   all_goals try direct_regs [SlotModel.Form.store32,Direct.Form.move,
     Direct.Form.load32,Direct.Form.load64,$facts,*]
   all_goals try exact Avoids.nil
   all_goals try exact ReleaseStep.refl _))

variable {x y : View} {j : Fin 128}

theorem decrement (live : (openFile x.ram j).refs ≠ 0) (h : Found x j y) :
    Tracked Reap.ReleaseAll OtherSite 4 y (Dropped x j) := by
  apply Tracked.atPc h.pc
  pool_step (markOther _ _ ip2021f1 rfl unchanged rfl) with [h.row,refs_ea]
  pool_step (markOther _ _ ip2021f9 rfl unchanged rfl) with
    [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,h.count,zext32_low]
  pool_step (markOther _ _ ip2021fb rfl unchanged rfl) with [zext32_low]
  · exact file j (by decide)
  · exact Reap.avoid_fileField j (by decide) (by decide)
  · exact ReleaseStep.reference (j := j) (by rw [h.ram]; exact live) _
  refine Tracked.jcc (markOther _ _ ip2021fd rfl unchanged rfl) 0x202200 0x2021ff
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Tracked.done
  refine ⟨dec_branch _ _ _ _,?_,?_,?_⟩
  · simpa using h.row
  · apply (h.keep.mono (d := [0,1,2]) (by intro k hk; simp at hk ⊢; omega)).trans
    intro k hk free
    simp at free
    simp (disch := omega)
  · rw [h.ram]
    rfl

theorem dropRef (pc : x.pc = 0x2021e0) (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 j.val)
    (live : (openFile x.ram j).refs ≠ 0) :
    Tracked Reap.ReleaseAll OtherSite 9 x (Dropped x j) :=
  (Tracked.journal (U := fun _ => True)
    (Registry.PC.ReapJournal.Checked.SlotModel.FsRecovery.Close.find pc arg live)).bind
    (k := 4) fun _ h => decrement live h

end Kernel.Proofs.Direct.ProcessFilePool
