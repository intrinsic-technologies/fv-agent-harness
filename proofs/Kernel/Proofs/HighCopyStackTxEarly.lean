import Kernel.Proofs.DwordCompareOffline
import Kernel.Proofs.HighCopyStackTxEntry
import Kernel.Proofs.RunServiceRunning

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena Kernel.Spec.Elf
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits Exit)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall txStack eio)
open Kernel.Proofs.Direct.ProcessRun (lm)
open Direct.RunService (Active)
open Direct.HighCert (Backing)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

highcopy_stack_rule DwordCompare.txOfflineExit
highcopy_stack_rule DwordCompare.txOffline

namespace HighCert
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {art : KernelArtifact}
variable {j k h u nr : Nat} {b c base : PlatformState} {live : List RxCompletion} {x : View}

def offline (x : View) : Prop := memLoad x.ram 0x62a9d8 32 = 0
instance (x : View) : Decidable (offline x) := inferInstanceAs (Decidable (memLoad x.ram 0x62a9d8 32 = 0))

def Early (x : View) := offline x ∨ ¬ Fits x.regs[2]

def EarlyExit (x t : View) :=
  Exit x (if offline x then eio else 0xffffffffffffffea) t ∧ t.ram = txStack x 0x123ff00

theorem txEarly (ip : x.pc = 0x2094b0) (call : NetCall x) (stop : Early x) :
    Cert (if offline x then 13 else 17) x (EarlyExit x) := by
  by_cases down : offline x
  · rw [ite_eq_left down]
    apply (DwordCompare.txOffline ip call down).weaken
    intro t out
    unfold EarlyExit
    rw [ite_eq_left down]
    exact ⟨⟨out.pc,out.sp,out.keep 3 (by decide) (by decide),out.keep 5 (by decide) (by decide),
      out.keep 15 (by decide) (by decide),out.value⟩,out.memory⟩
  · rw [ite_eq_right down]
    apply (NetRun.Send.invalidLength ip call down (Or.resolve_left stop down)).weaken
    intro t out
    unfold EarlyExit
    rw [ite_eq_right down]
    exact out

end HighCert
end Kernel.Proofs.Direct.SlotModel.StackOnly
