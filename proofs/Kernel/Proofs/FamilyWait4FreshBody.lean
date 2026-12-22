import Kernel.Proofs.RunGuardFreshFinish
import Kernel.Proofs.FamilyWait4Final
import Kernel.Proofs.FamilyWait4FreshEntry

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {i : Fin 16} {j n k l : Nat} {ip : Addr} {x y : View}

theorem bodyKeep_away {q : Addr} (hq : BodyKeep q) :
    ¬ Direct.FamilyWait4.Below 0x123ff18 q ∧ q.toNat < 2^32 := by
  unfold Direct.FamilyWait4.Below
  simp only [BitVec.reduceToNat]
  rcases hq with h1 | h1 | h1 | h1
  all_goals (try unfold BootPT.area at h1)
  all_goals omega

theorem records_away {q : Addr} (hq : FsRun.Records q) :
    ¬ Direct.FamilyWait4.Below 0x123ff18 q ∧ q.toNat < 2^32 := by
  unfold Direct.FamilyWait4.Below
  unfold FsRun.Records at hq
  simp only [BitVec.reduceToNat]
  omega

theorem waitStrictDone (hw : valid w) {z : View} {rv : Addr} {m : Ram}
    (word : memLoad (Direct.HighCert.mask w (view h)).ram 0x123ff18 64 = 0x200cae)
    (r : Direct.FamilyWait4.Returned 0x123ff18 (Direct.HighCert.mask w (view h)) rv m z)
    (fm : Frame (fun p => ¬ Direct.FamilyWait4.Below 0x123ff18 p)
      (Direct.HighCert.mask w (view h)).ram m)
    (sh : Direct.HighCert.Shadow w z y) : BodyDone w (view h) y := by
  have low (p : Addr) (hp : p.toNat < 2^32) : ¬ w.inPayload 3 p := fun key => by
    rw [payload_iff hw] at key
    omega
  have fz : Frame (fun p => ¬ Direct.FamilyWait4.Below 0x123ff18 p)
      (Direct.HighCert.mask w (view h)).ram z.ram := by
    rw [r.ram]
    exact fm
  have frP : Frame (fun p => ¬ Direct.FamilyWait4.Below 0x123ff18 p ∧ p.toNat < 2^32)
      (view h).ram y.ram := fun p hp =>
    (sh.mem p (low p hp.2)).trans ((fz p hp.1).trans
      ((Direct.HighCert.Shadow.masked w (view h)).mem p (low p hp.2)).symm)
  refine ⟨sh.pc.trans (r.pc.trans word),?_,?_,?_,frP.mono fun _ hq => bodyKeep_away hq,
    fun rt => rt.frame (frP.mono fun _ hq => records_away hq),
    FsRun.TableBytes.channels (frP.mono fun _ hq => records_away (FsRun.TableBytes.records hq))⟩
  · rw [sh.regs,r.sp]
    decide
  · rw [sh.regs]
    exact r.bx
  · rw [sh.regs]
    exact r.r15

end Kernel.Proofs.Direct.RunGuardCold.Fresh
