import Kernel.Proofs.NicExecCommandStart
import Kernel.Proofs.RunGuardHostWatch
import Kernel.Proofs.NicBarLinkHistory
import Kernel.Proofs.NicBarEventLink

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {sp ptr dst ret p : Addr} {m n : Ram}

def CallerByte (w : InitialWorld) (p : Addr) :=
  NicAdmin.Protected w p ∧ ¬ Window 0x123fcf8 0x2b0 p ∧ ¬ Window 0x62a9e0 2 p

theorem Returned.frame (out : Returned w e sig sp ptr dst ret h i x j y)
    (base : Slot sp) (cmd : 0x123fd60 ≤ ptr.toNat ∧ ptr.toNat + 64 ≤ 0x123ffa8)
    (reply : 0x123fd60 ≤ dst.toNat ∧ dst.toNat + 64 ≤ 0x123ffa8) :
    Frame (CallerByte w) x.cpu.external y.cpu.external := by
  apply out.call.frame.mono
  rintro a ⟨safe,off,tail⟩
  have low : 0x123fcf8 ≤ (sp-96).toNat ∧ (sp-96).toNat + 96 ≤ 0x123ffa8 := by
    rcases base with rfl | rfl | rfl <;> decide
  have at3 : (ptr+3).toNat = ptr.toNat+3 := addr_sum ptr 3 (by omega)
  unfold Window at off
  refine ⟨safe,?_,⟨?_,?_⟩,?_,tail⟩
  · unfold Window; omega
  · unfold Window; omega
  · intro eq
    rw [eq,at3] at off
    omega
  · unfold Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed (fr : Frame (CallerByte w) m n) : Frame (nicFixed w) m n := by
  apply fr.mono
  rintro a ⟨stable,out,stack,words⟩
  refine ⟨⟨stable,out⟩,?_⟩
  unfold Window at stack words ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem outer (fr : Frame (CallerByte w) m n) (hw : valid w)
    (saved : NicExec.Saved regs m) (counters : Counters m) (off : memLoad m 0x62a9d8 32 = 0) :
    NicExec.Saved regs n ∧ Counters n ∧ memLoad n 0x62a9d8 32 = 0 := by
  have low : Frame (Window 0x62a9d8 4) m n := by
    apply fr.mono
    intro a hp
    unfold Window at hp
    refine ⟨protectedOfWorkspace hw (.inl (by omega)),?_⟩
    unfold Window
    omega
  have area : Inside (Window 0x62a9d8 4) 0x62a9d8 4 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨saved.frame (fr.mono ?_),counters.frame (fr.mono ?_),
    (low.load (a := 0x62a9d8) (n := 32) area).trans off⟩
  · intro a hp
    refine ⟨protectedOfWorkspace hw (BootPair.ResetWords.workspace (.inl hp)),?_⟩
    unfold Window at hp ⊢
    omega
  · intro a hp
    refine ⟨counterProtected hw hp,?_⟩
    unfold Window at hp ⊢
    omega

theorem Returned.quietTx (out : Returned w e sig sp ptr dst ret h i x j y) :
    Span e sig EgressRun.QuietTx i x j y := by
  obtain ⟨_,_,issued,poll⟩ := out.cut
  obtain ⟨_,_,_,path,_,_,_,signal⟩ := issued.signal.atBell
  obtain ⟨_,_,_,rfl,f⟩ := signal.last
  have before := path.map (Q := EgressRun.QuietTx) fun _ _ _ _ _ u => by
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    simp only [u.1.live.quiet.2.2,List.filter_nil]
  have pauses := f.pauses.map (Q := EgressRun.QuietTx) fun _ _ _ _ _ g => g.1.noTx
  refine ((before.trans pauses).snoc f.issued.edge ?_).trans (poll.map ?_)
  · unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [f.event]
    rfl
  · intro _ _ _ _ _ u
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    simp only [u.1.pre.live.quiet.2.2,List.filter_nil]

theorem Returned.ingress (out : Returned w e sig sp ptr dst ret h i x j y)
    (rx : BeforePost e sig b i x) (cq : RunService.ClearCq x.cpu.external) :
    BeforePost e sig b j y ∧ RunService.ClearCq y.cpu.external := by
  obtain ⟨_,_,issued,poll⟩ := out.cut
  obtain ⟨mid,left⟩ := issued.signal.beforePost out.watch.hi rx
  obtain ⟨after,right⟩ := mid.preserved poll fun dma u => RunGuardCold.pollPreserves dma u.1
  exact ⟨after,cq.frame (left.trans right)⟩

end Kernel.Proofs.Direct.NicExec.Admin
